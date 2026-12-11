/-
Decoding configuration bits into X-Ray features, as definitions the Lean
kernel evaluates.

The input is a `Witness`: the set configuration bits of a bitstream, the
bit layout of every tile that owns a set bit (with that tile's bits as one
mask per frame), and the full `segbits` table of each tile type involved.
The witness is produced at build time by `Bitstream.lean`, which parses the
file and copies the database entries verbatim; that copying, and the parse,
are trusted. Everything here is the algorithm, checked by the kernel when a
theorem such as `decode w = some fs` is proved by evaluation:

- every set bit is owned by a tile of the witness;
- each tile's frame masks are exactly its set bits (recomputed and
  compared, so the masks are not trusted);
- no feature of the involved tables uses the ECC bits (word 50, bits 12..0);
- in each tile, a feature is present iff it has a positive bit, all its
  positive bits are set and all its negative bits clear, and all its bits
  lie in the tile's word range (prjxray `tile_segbits.py`, `match_bitdata`,
  with the alias `match_filter`);
- every set bit is a positive bit of a feature present in some tile that
  owns the bit (prjxray's rule: tiles can share bits, e.g. an interconnect
  tile and a clock spine tile in the same frames);
- single-site tiles rename the alias site in feature names back to their
  own (prjxray `tile_segbits_alias.py`);
- one-bit entries `NAME[i]` are reassembled into multi-bit features, with
  every index the table knows, 0 where unset.

Written for the kernel: structural recursion over lists, `Nat` arithmetic
(which the kernel computes natively with big integers, including shifts and
bitwise and/or), string append and equality. Bit sets are `Nat` masks so
that testing a bit is one shift and one `and`.
-/
import VeryFPGA.XRay

namespace VeryFPGA.BitCheck

/-- One `segbits` entry, its name split at build time: `first` is the first
component after the tile type (usually the site, e.g. `SLICEL_X0`), `rest`
the remaining components without an index (e.g. `ALUT.INIT`, or `""`),
`index` the `[i]` suffix if any. `bits` are `(frame offset, bit, value)`. -/
structure SegEntry where
  first : String
  rest : String
  /-- `first` and `rest` as interned ids (same numbering as the routing
  excerpt, `RouteCheck.lean`). -/
  firstId : Nat
  restId : Nat
  /-- `rest` split at its dots (`[]` when `rest` is `""`). -/
  restParts : List String
  index : Option Nat
  bits : List (Nat × Nat × Bool)
  deriving Repr, Inhabited, Lean.ToExpr

/-- Bit layout of one tile (`tilegrid.json`, CLB_IO_CLK block). `segType` is
the tile type whose segbits apply (the alias type for single-site tiles);
`siteRename` maps alias site names back to the tile's own. `frameMasks`
has one entry per frame of the tile: bit `b` of entry `f` is set iff the
tile's segbits position `(f, b)` is set. `explained` has the same shape:
the positive bits of the features present in the tile. Both are recomputed
by the kernel and compared, so they are not trusted; they exist so that the
per-bit checks read a literal instead of recomputing per bit. -/
structure TileLayout where
  tile : String
  tileType : String
  /-- `tile` and `tileType` as interned ids. -/
  tileId : Nat
  typeId : Nat
  segType : String
  base : Nat
  frames : Nat
  offset : Nat
  words : Nat
  startOffset : Nat
  siteRename : List (String × String)
  frameMasks : List Nat
  explained : List Nat
  deriving Repr, Inhabited, Lean.ToExpr

/-- What the kernel checks: set bits as `(frame address, bit within the
frame)` with bit = word * 32 + bit in word, tile layouts, segbits tables. -/
structure Witness where
  setBits : List (Nat × Nat)
  tiles : List TileLayout
  segbits : List (String × List SegEntry)
  deriving Repr, Inhabited, Lean.ToExpr

def eccWord : Nat := 50

def owns (t : TileLayout) (a bit : Nat) : Bool :=
  t.base ≤ a && a < t.base + t.frames && t.offset ≤ bit / 32 && bit / 32 < t.offset + t.words

/-- Position, in the tile's segbits coordinates, of bit `bit` of a frame
word the tile owns. The segbits word `w` is frame word
`offset + w - startOffset`; written so that no `Nat` subtraction can
truncate (`offset < startOffset` occurs, e.g. `LIOB33_SING_X0Y0`: offset 0,
start offset 2), given `offset * 32 ≤ bit`, which `owns` ensures. -/
def segBit (t : TileLayout) (bit : Nat) : Nat := bit - t.offset * 32 + t.startOffset * 32

def table (w : Witness) (t : TileLayout) : List SegEntry :=
  (w.segbits.lookup t.segType).getD []

/-- Bit `b` of a mask. -/
def bitOf (m b : Nat) : Bool := (m >>> b) &&& 1 == 1

/-- Set bit `b` of element `f` of a list of masks (out of range: unchanged). -/
def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | m :: ms, 0, b => (m ||| (1 <<< b)) :: ms
  | m :: ms, f + 1, b => m :: setAt ms f b

/-- The tile's frame masks, recomputed from the set bits in one pass. -/
def masksOf (w : Witness) (t : TileLayout) : List Nat :=
  w.setBits.foldl (fun ms (a, bit) =>
    if owns t a bit then setAt ms (a - t.base) (segBit t bit) else ms)
    (List.replicate t.frames 0)

def isSet (t : TileLayout) (f b : Nat) : Bool := bitOf (t.frameMasks.getD f 0) b

/-- prjxray's exact-match rule. -/
def present (t : TileLayout) (e : SegEntry) : Bool :=
  e.bits.any (·.2.2) &&
  e.bits.all (fun (_, b, _) => t.startOffset ≤ b / 32 && b / 32 - t.startOffset < t.words) &&
  e.bits.all (fun (f, b, v) => isSet t f b == v)

/-- Does an entry use an ECC bit of this tile? -/
def usesEcc (t : TileLayout) (e : SegEntry) : Bool :=
  e.bits.any fun (_, b, _) => t.offset + b / 32 == eccWord + t.startOffset && b % 32 < 13

/-- Per frame, the positive bits of the features present in the tile, in
one pass over the table. -/
def explainedMasks (w : Witness) (t : TileLayout) : List Nat :=
  (table w t).foldl (fun ms e =>
    if present t e then
      e.bits.foldl (fun ms (f, b, v) => if v then setAt ms f b else ms) ms
    else ms) (List.replicate t.frames 0)

/-- Is set bit `(a, bit)` a positive bit of a feature present in some tile
owning it? Reads the tiles' `explained` literals. -/
def explainedBit (w : Witness) (a bit : Nat) : Bool :=
  w.tiles.any fun t =>
    owns t a bit && bitOf (t.explained.getD (a - t.base) 0) (segBit t bit)

def fullName (t : TileLayout) (e : SegEntry) : String :=
  let first := (t.siteRename.lookup e.first).getD e.first
  if e.rest == "" then first else first ++ "." ++ e.rest

/-- Features present in one tile. -/
def tileFeatures (w : Witness) (t : TileLayout) : List XRay.Feature :=
  let tab := table w t
  let here := tab.filter (present t)
  let single := (here.filter (·.index.isNone)).map fun e =>
    ({ tile := t.tile, tileType := t.tileType, feature := fullName t e, kind := .bits,
       bits := [] } : XRay.Feature)
  -- multi-bit features: each (first, rest) with some index present
  let keys := ((here.filter (·.index.isSome)).map fun e => (e.first, e.rest)).eraseDups
  let multi := keys.map fun (fst, rst) =>
    let entries := tab.filter fun e => e.first == fst && e.rest == rst && e.index.isSome
    let hi := entries.foldl (fun m e => max m (e.index.getD 0)) 0
    let ones := (here.filter fun e => e.first == fst && e.rest == rst).filterMap (·.index)
    let e0 : SegEntry := { first := fst, rest := rst, firstId := 0, restId := 0, restParts := [],
                           index := none, bits := [] }
    ({ tile := t.tile, tileType := t.tileType, feature := fullName t e0, kind := .bits,
       bits := (List.range (hi + 1)).reverse.map fun i => (i, ones.contains i) } : XRay.Feature)
  single ++ multi

def decode (w : Witness) : Option (List XRay.Feature) := do
  -- every set bit belongs to a tile
  guard (w.setBits.all fun (a, bit) => w.tiles.any (owns · a bit))
  -- each tile's masks are exactly its set bits
  guard (w.tiles.all fun t => t.frameMasks.length == t.frames && t.frameMasks == masksOf w t)
  -- no feature uses the ECC bits
  guard (w.tiles.all fun t => !(table w t).any (usesEcc t))
  -- each tile's explained masks are what its present features give
  guard (w.tiles.all fun t => t.explained == explainedMasks w t)
  -- every set bit is a positive bit of a feature present in a tile owning it
  guard (w.setBits.all fun (a, bit) => explainedBit w a bit)
  return w.tiles.flatMap (tileFeatures w)

/-- A decoded feature with its name in pieces, for the routing and site
grouping checks: tile and tile type (names and ids), the first name
component (alias site renamed back) and the remaining components, their
ids as in the segbits entry, and for a multi-bit feature its bits
(highest index first; `[]` for a plain feature). -/
structure SiteFeat where
  tile : String
  tileType : String
  tileId : Nat
  typeId : Nat
  firstId : Nat
  restId : Nat
  first : String
  rest : List String
  word : List (Nat × Bool)
  deriving Repr, Inhabited, Lean.ToExpr

def joinDot : List String → String
  | [] => ""
  | [a] => a
  | a :: rest => a ++ "." ++ joinDot rest

def SiteFeat.name (f : SiteFeat) : String := joinDot (f.first :: f.rest)

def SiteFeat.toFeature (f : SiteFeat) : XRay.Feature :=
  { tile := f.tile, tileType := f.tileType, feature := f.name, kind := .bits, bits := f.word }

/-- The features present in a tile, as `SiteFeat`s (one pass over the
table; multi-bit features reassembled as in `tileFeatures`). -/
def tileSiteFeats (w : Witness) (t : TileLayout) : List SiteFeat :=
  let tab := table w t
  let here := tab.filter (present t)
  let mk (e : SegEntry) (word : List (Nat × Bool)) : SiteFeat :=
    { tile := t.tile, tileType := t.tileType, tileId := t.tileId, typeId := t.typeId,
      firstId := e.firstId, restId := e.restId,
      first := (t.siteRename.lookup e.first).getD e.first, rest := e.restParts, word }
  let single := (here.filter (·.index.isNone)).map (mk · [])
  let keys := (here.filter (·.index.isSome)).map (fun e => (e.first, e.rest)) |>.eraseDups
  let multi := keys.filterMap fun (fst, rst) =>
    let entries := tab.filter fun e => e.first == fst && e.rest == rst && e.index.isSome
    let hi := entries.foldl (fun m e => max m (e.index.getD 0)) 0
    let ones := (here.filter fun e => e.first == fst && e.rest == rst).filterMap (·.index)
    entries.head?.map fun e =>
      mk e ((List.range (hi + 1)).reverse.map fun i => (i, ones.contains i))
  single ++ multi

/-- The checks of one tile (its masks are its set bits, no ECC bits, its
explained masks are what its features give) and its features. -/
def tileCheck (w : Witness) (t : TileLayout) : Option (Nat × List SiteFeat) := do
  guard (t.frameMasks.length == t.frames && t.frameMasks == masksOf w t)
  guard (!(table w t).any (usesEcc t))
  guard (t.explained == explainedMasks w t)
  return (t.tileId, tileSiteFeats w t)

/-- The checks over all set bits: each belongs to a tile and is a positive
bit of a feature present in a tile owning it. -/
def bitsOk (w : Witness) : Bool :=
  (w.setBits.all fun (a, bit) => w.tiles.any (owns · a bit)) &&
    w.setBits.all fun (a, bit) => explainedBit w a bit

/-- The result from the per-tile results: the features (also as
`SiteFeat`s) and the tiles that have any feature. -/
def assemble (perTile : List (Nat × List SiteFeat)) :
    List XRay.Feature × List SiteFeat × List Nat :=
  let sfs := perTile.flatMap (·.2)
  (sfs.map SiteFeat.toFeature, sfs, (perTile.filter (!·.2.isEmpty)).map (·.1))

/-- What `decode` checks, returning the features (also as `SiteFeat`s) and
the tiles that have any feature. Written as a check over all bits and one
check per tile so that the kernel can check the parts as separate theorems
(`decodeAll_eq`; one theorem for the whole decode runs out of memory). -/
def decodeAll (w : Witness) : Option (List XRay.Feature × List SiteFeat × List Nat) := do
  guard (bitsOk w)
  let perTile ← w.tiles.mapM (tileCheck w)
  return assemble perTile

/-- `mapM` from its results on the head and on the tail. Used to assemble a
`mapM` over a long list from one theorem per element. -/
theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {b : β}
    {bs : List β} (ha : f a = some b) (hl : l.mapM f = some bs) :
    (a :: l).mapM f = some (b :: bs) := by
  rw [List.mapM_cons, ha, hl]
  rfl

/-- `decodeAll` from its parts. -/
theorem decodeAll_eq (w : Witness) (perTile : List (Nat × List SiteFeat))
    (hb : bitsOk w = true) (hm : w.tiles.mapM (tileCheck w) = some perTile) :
    decodeAll w = some (assemble perTile) := by
  simp only [decodeAll, hb, hm]
  rfl

end VeryFPGA.BitCheck
