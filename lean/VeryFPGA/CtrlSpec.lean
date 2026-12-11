/-
Specification of the second design, ctrlblink: a blinking LED whose speed is
set by a slide switch and whose position is moved by a push button. No
hardware detail beyond what the behaviour needs.

Inputs, one value per clock cycle: `sw n` and `btn n` are the levels of the
switch SW3 and the button BTN3 at the clock edge that ends cycle `n` (the
levels the circuit samples). SW3 down reads 1, BTN3 pressed reads 1
(`board/FACTS.md`).

Behaviour (Kirill, 2026-11-11):
- one of the four LEDs blinks, the other three are off;
- switch 1 (down): period 2^27 cycles (1.34 s at 100 MHz); switch 0 (up):
  period 2^26 cycles (0.67 s); 50 % duty in both cases; the blink keeps its
  phase when the LED changes or the speed changes;
- each debounced press of the button moves the blinking to the next LED,
  0 -> 1 -> 2 -> 3 -> 0; holding the button counts as one press;
- debounce time 20 ms (2,000,000 cycles);
- both inputs pass through two synchronizer flip-flops.

The machine below is the reference; the theorems after it say what it does
in terms of the inputs:
- `cnt_run`, `swS_run`, `btnS_run`: the counter counts cycles, the
  synchronized inputs are the inputs two cycles late;
- `db_follows`, `db_change_stable`: the debounced button takes a new value
  once the synchronized button has held it for 20 ms, and never otherwise;
- `led_run`: LED `i` is lit exactly when the number of debounced presses so
  far is `i` modulo 4 and the blink, at the selected speed, is in its on
  half.

Polarity: the LEDs are active high (`board/FACTS.md`), so `led i s = true`
means the pin is driven high and the LED is lit.
-/
namespace VeryFPGA.CtrlSpec

/-- Debounce time in clock cycles: 20 ms at 100 MHz. -/
def dbCycles : Nat := 2000000

/-- The state. `cnt` counts cycles (the blink). `swM`, `swS` and `btnM`,
`btnS` are the two synchronizer stages of each input (`S` the second, used
by the logic). `db` is the debounced button, `dbc` the number of cycles the
synchronized button has differed from `db`, `sel` the blinking LED.

`structure` declares a record type with named fields; `s.cnt` reads one. -/
structure State where
  cnt : BitVec 27
  swM : Bool
  swS : Bool
  btnM : Bool
  btnS : Bool
  db : Bool
  dbc : BitVec 21
  sel : BitVec 2

/-- Power-up: everything 0. -/
def init : State :=
  { cnt := 0, swM := false, swS := false, btnM := false, btnS := false, db := false,
    dbc := 0, sel := 0 }

/-- The synchronized button has differed from `db` in this cycle and in the
`dbCycles - 1` before it, so `db` takes its value at the next edge.
`!=` is Boolean "not equal", `==` "equal", `&&` "and". -/
def settles (s : State) : Bool :=
  s.btnS != s.db && s.dbc == BitVec.ofNat 21 (dbCycles - 1)

/-- One clock edge with input levels `sw` and `btn`. `{ field := value, ... }`
builds a new record. A press is `db` changing from 0 to 1: `settles s` with
`s.btnS = 1`. -/
def step (sw btn : Bool) (s : State) : State :=
  { cnt := s.cnt + 1
    swM := sw
    swS := s.swM
    btnM := btn
    btnS := s.btnM
    db := if settles s then s.btnS else s.db
    dbc := if s.btnS == s.db || settles s then 0 else s.dbc + 1
    sel := if settles s && s.btnS then s.sel + 1 else s.sel }

/-- The blink: counter bit 26 (period 2^27) when the synchronized switch is
1, bit 25 (period 2^26) when it is 0. `getLsbD s i` is bit `i` of `s`. -/
def blink (s : State) : Bool := if s.swS then s.cnt.getLsbD 26 else s.cnt.getLsbD 25

/-- LED `i` (0..3): lit when it is the selected one and the blink is on. -/
def led (i : Nat) (s : State) : Bool := s.sel == BitVec.ofNat 2 i && blink s

/-- The state after `n` cycles with inputs `sw`, `btn`. -/
def run (sw btn : Nat → Bool) : Nat → State
  | 0 => init
  | n + 1 => step (sw n) (btn n) (run sw btn n)

/-! ### Counter and synchronizers -/

/-- The counter holds the cycle number modulo 2^27. Same proof as
`Spec.run_eq_ofNat`. -/
theorem cnt_run (sw btn : Nat → Bool) (n : Nat) :
    (run sw btn n).cnt = BitVec.ofNat 27 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (run sw btn n).cnt + 1 = BitVec.ofNat 27 (n + 1)
    rw [ih, BitVec.ofNat_add]
    rfl

/-- `f` delayed by two cycles, 0 for the first two. -/
def delay2 (f : Nat → Bool) (n : Nat) : Bool := if n < 2 then false else f (n - 2)

/-- The synchronized switch is the switch two cycles late.
`match n with` splits into the cases 0, 1 and `n + 2`; in each, both sides
compute to the same value (`rfl`). -/
theorem swS_run (sw btn : Nat → Bool) (n : Nat) : (run sw btn n).swS = delay2 sw n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => rfl

/-- The synchronized button is the button two cycles late. -/
theorem btnS_run (sw btn : Nat → Bool) (n : Nat) : (run sw btn n).btnS = delay2 btn n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => rfl

/-! ### Debouncing

Notation for this section: `b m` is the synchronized button in cycle `m`
(`btnS_run`: the button at cycle `m - 2`), `db m` the debounced button. -/

section Debounce

variable (sw btn : Nat → Bool)

/-- The synchronized button in cycle `m`. -/
abbrev b (m : Nat) : Bool := (run sw btn m).btnS

/-- The debounced button in cycle `m`. -/
abbrev db (m : Nat) : Bool := (run sw btn m).db

/-- What one step does to `db` and `dbc`, as plain cases. -/
theorem step_db (sw' btn' : Bool) (s : State) :
    (step sw' btn' s).db = (if settles s then s.btnS else s.db) := rfl

theorem step_dbc (sw' btn' : Bool) (s : State) :
    (step sw' btn' s).dbc = (if s.btnS == s.db || settles s then 0 else s.dbc + 1) := rfl

/-- `settles` in terms of numbers. -/
theorem settles_iff (s : State) :
    settles s = true ↔ s.btnS ≠ s.db ∧ s.dbc.toNat = dbCycles - 1 := by
  -- `simp` rewrites with the given lemmas and closes simple goals.
  -- `BitVec.toNat_eq`: two bit vectors are equal iff their values are.
  simp [settles, BitVec.toNat_eq, dbCycles]

/-- A count below `dbCycles` goes up by exactly one: `dbCycles < 2^21`, so
there is no wrap-around in 21 bits. -/
theorem toNat_succ (c : BitVec 21) (hlt : c.toNat < dbCycles) :
    (c + 1).toNat = c.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 21).toNat = 1 from rfl]
  simp only [dbCycles] at hlt
  omega

/-- **Invariant of the debouncer.** In every cycle `n`: the count is below
`dbCycles`, at most `n`, and the synchronized button differed from `db n`
in each of the last `dbc` cycles before `n`. -/
def Inv (n : Nat) : Prop :=
  (run sw btn n).dbc.toNat < dbCycles ∧ (run sw btn n).dbc.toNat ≤ n ∧
    ∀ k, k < (run sw btn n).dbc.toNat → b sw btn (n - 1 - k) ≠ db sw btn n

/-- The invariant holds in every cycle, by induction on `n`. -/
theorem inv (n : Nat) : Inv sw btn n := by
  induction n with
  | zero =>
    -- `dbc` is 0 at power-up, and the universal statement is vacuous (no
    -- `k < 0`). `refine ⟨a, b, c⟩` proves a conjunction part by part.
    refine ⟨by simp [run, init, dbCycles], by simp [run, init], fun k hk => ?_⟩
    exact absurd hk (by simp [run, init])
  | succ n ih =>
    obtain ⟨hlt, hle, hdiff⟩ := ih
    simp only [b, db] at hdiff
    -- name the state of cycle `n`; cycle `n + 1` is one step of it
    generalize hs : run sw btn n = s at hlt hle hdiff
    have hrun : run sw btn (n + 1) = step (sw n) (btn n) s := by
      rw [← hs]; rfl
    unfold Inv
    simp only [b, db]
    rw [hrun, step_dbc, step_db]
    -- three cases: the button agrees with `db`; it settles; it keeps
    -- differing (the count goes up by one)
    by_cases heq : s.btnS = s.db
    · -- the count restarts at 0: nothing more to show
      have : (s.btnS == s.db || settles s) = true := by simp [heq]
      rw [ite_eq_left this]
      exact ⟨by decide, by simp, fun k hk => absurd hk (by simp)⟩
    · by_cases hset : settles s = true
      · have : (s.btnS == s.db || settles s) = true := by simp [hset]
        rw [ite_eq_left this]
        exact ⟨by decide, by simp, fun k hk => absurd hk (by simp)⟩
      · have hne : (s.btnS == s.db || settles s) = false := by simp [heq, hset]
        rw [ite_eq_right (by simp [hne]), ite_eq_right hset]
        -- the count is not `dbCycles - 1`, so it grows by exactly one
        have hnot : s.dbc.toNat ≠ dbCycles - 1 := fun h => hset ((settles_iff s).2 ⟨heq, h⟩)
        have hsucc : (s.dbc + 1).toNat = s.dbc.toNat + 1 := toNat_succ s.dbc hlt
        rw [hsucc]
        refine ⟨by omega, by omega, fun k hk => ?_⟩
        -- `k = 0` is cycle `n` itself; `k + 1` is cycle `n - 1 - k`
        match k with
        | 0 =>
          -- `run sw btn (n + 1 - 1 - 0)` is `run sw btn n`, which is `s`
          rw [show n + 1 - 1 - 0 = n from rfl, hs]
          exact heq
        | k + 1 =>
          rw [show n + 1 - 1 - (k + 1) = n - 1 - k by omega]
          exact hdiff k (by omega)

/-- **The debounced button follows a stable input.** If the synchronized
button holds the value `v` in each of the `dbCycles` cycles from `n` on,
then the debounced button is `v` afterwards. -/
theorem db_follows (n : Nat) (v : Bool)
    (hstable : ∀ m, n ≤ m → m < n + dbCycles → b sw btn m = v) :
    db sw btn (n + dbCycles) = v := by
  -- After `j` of those cycles, either `db` is already `v`, or it is not
  -- and the count is at least `j`.
  have key : ∀ j, j ≤ dbCycles →
      db sw btn (n + j) = v ∨ (db sw btn (n + j) ≠ v ∧ j ≤ (run sw btn (n + j)).dbc.toNat) := by
    intro j
    induction j with
    | zero => intro _; by_cases h : db sw btn n = v <;> simp [h]
    | succ j ih =>
      intro hj
      have hb : b sw btn (n + j) = v := hstable (n + j) (by omega) (by omega)
      have hlt := (inv sw btn (n + j)).1
      simp only [b, db] at hb ih ⊢
      generalize hs : run sw btn (n + j) = s at hb ih hlt
      have hrun : run sw btn (n + (j + 1)) = step (sw (n + j)) (btn (n + j)) s := by
        rw [show n + (j + 1) = n + j + 1 by omega, ← hs]; rfl
      rw [hrun, step_db, step_dbc]
      rcases ih (by omega) with hdb | ⟨hdb, hcount⟩
      · -- already `v`: the button agrees with `db`, nothing settles
        left
        have : settles s = false := by
          cases h : settles s
          · rfl
          · exact absurd (hb.trans hdb.symm) ((settles_iff s).1 h).1
        rw [this]
        simpa using hdb
      · -- not yet `v`: either it settles now (to `b = v`), or it counts on
        by_cases hset : settles s = true
        · left; rw [ite_eq_left hset]; exact hb
        · right
          have hne : s.btnS ≠ s.db := by rw [hb]; exact fun h => hdb h.symm
          have hcond : (s.btnS == s.db || settles s) = false := by simp [hne, hset]
          rw [ite_eq_right hset, hcond]
          refine ⟨hdb, ?_⟩
          rw [ite_eq_right (by simp), toNat_succ s.dbc hlt]
          omega
  rcases key dbCycles (Nat.le_refl _) with h | ⟨_, hcount⟩
  · exact h
  · -- the count is always below `dbCycles`: impossible
    exact absurd (inv sw btn (n + dbCycles)).1 (by omega)

/-- **The debounced button changes only after a stable input.** If it
changes at the edge that ends cycle `n`, then the synchronized button had
its new value in each of the `dbCycles` cycles up to and including `n`
(so short pulses and bounces are ignored). -/
theorem db_change_stable (n : Nat) (hchange : db sw btn (n + 1) ≠ db sw btn n) :
    dbCycles ≤ n + 1 ∧ ∀ m, n + 1 - dbCycles ≤ m → m ≤ n → b sw btn m = db sw btn (n + 1) := by
  obtain ⟨_, hle, hdiff⟩ := inv sw btn n
  simp only [b, db] at hchange hdiff ⊢
  generalize hs : run sw btn n = s at hchange hle hdiff
  have hrun : run sw btn (n + 1) = step (sw n) (btn n) s := by rw [← hs]; rfl
  rw [hrun, step_db] at hchange ⊢
  -- a change means it settled: the count was `dbCycles - 1`
  have hset : settles s = true := by
    cases h : settles s
    · rw [h] at hchange; exact absurd rfl hchange
    · rfl
  obtain ⟨hne, hcount⟩ := (settles_iff s).1 hset
  rw [ite_eq_left hset]
  refine ⟨by simp only [dbCycles] at hcount ⊢; omega, fun m hm1 hm2 => ?_⟩
  by_cases hm : m = n
  · rw [hm, hs]
  · -- an earlier cycle: it differed from the old `db`, so it equals the
    -- new one (`s.btnS`, which also differs from the old `db`)
    have h := hdiff (n - 1 - m) (by simp only [dbCycles] at hcount hm1 ⊢; omega)
    rw [show n - 1 - (n - 1 - m) = m by omega] at h
    -- two Booleans that both differ from `s.db` are equal
    revert h hne
    cases (run sw btn m).btnS <;> cases s.btnS <;> cases s.db <;> simp

end Debounce

/-! ### Presses and LEDs -/

/-- A debounced press ends cycle `m`: `db` goes from 0 to 1. -/
def pressAt (sw btn : Nat → Bool) (m : Nat) : Bool :=
  !(run sw btn m).db && (run sw btn (m + 1)).db

/-- The number of debounced presses in the first `n` cycles. -/
def presses (sw btn : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => presses sw btn n + if pressAt sw btn n then 1 else 0

/-- The selected LED is the number of presses so far, modulo 4. -/
theorem sel_run (sw btn : Nat → Bool) (n : Nat) :
    (run sw btn n).sel = BitVec.ofNat 2 (presses sw btn n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    generalize hs : run sw btn n = s at ih
    have hrun : run sw btn (n + 1) = step (sw n) (btn n) s := by rw [← hs]; rfl
    have hpress : pressAt sw btn n = (settles s && s.btnS) := by
      rw [pressAt, hrun, hs, step_db]
      -- if it settles, `btnS ≠ db`, so `!db && btnS` is `btnS`; if not,
      -- `!db && db` is false
      cases h : settles s
      · simp
      · have hne := ((settles_iff s).1 h).1
        revert hne
        cases s.btnS <;> cases s.db <;> simp
    rw [hrun]
    show (if settles s && s.btnS then s.sel + 1 else s.sel) = _
    simp only [presses, hpress, ih]
    cases settles s && s.btnS
    · simp
    · simp [BitVec.ofNat_add]

/-- Bit `i` of the counter value `n` is set iff `n mod 2^(i+1) ≥ 2^i`, for
the two bits used. `omega` decides linear arithmetic with division and
remainder by literals; `2^25` etc. are literals here. -/
theorem bit25 (n : Nat) : (BitVec.ofNat 27 n).getLsbD 25 = decide (n % 2 ^ 26 ≥ 2 ^ 25) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
    show decide (25 < 27) = true from rfl, Bool.true_and, decide_eq_decide]
  omega

theorem bit26 (n : Nat) : (BitVec.ofNat 27 n).getLsbD 26 = decide (n % 2 ^ 27 ≥ 2 ^ 26) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
    show decide (26 < 27) = true from rfl, Bool.true_and, decide_eq_decide]
  omega

/-- **The LED theorem.** At cycle `n`, LED `i` (0..3) is lit exactly when
the number of debounced presses so far is `i` modulo 4 and the blink is in
its on half: with the switch (as sampled two cycles earlier) at 1, the
second half of each period of 2^27 cycles; at 0, the second half of each
period of 2^26 cycles. -/
theorem led_run (sw btn : Nat → Bool) (n i : Nat) (hi : i < 4) :
    led i (run sw btn n) = true ↔
      presses sw btn n % 4 = i ∧
        (if delay2 sw n then n % 2 ^ 27 ≥ 2 ^ 26 else n % 2 ^ 26 ≥ 2 ^ 25) := by
  rw [led, blink, sel_run, cnt_run, swS_run, bit25, bit26]
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_ofNat]
  cases delay2 sw n <;> simp <;> omega

end VeryFPGA.CtrlSpec
