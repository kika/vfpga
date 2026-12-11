// Untrusted input design: only a convenient way to get a netlist.
// A 27-bit free-running counter blinks one of four LEDs.
// - sw  (SW3): 1 (down) = slow, period 2^27 cycles (1.34 s at 100 MHz);
//              0 (up)   = fast, period 2^26 cycles (0.67 s).
// - btn (BTN3, active high): each debounced press moves the blinking to the
//   next LED, 0 -> 1 -> 2 -> 3 -> 0. Holding counts as one press.
// Both inputs pass through two synchronizer flip-flops. The button is
// debounced: its stable value db follows the synchronized button only after
// that has differed from db for DB_CYCLES consecutive cycles (20 ms).
// Every register powers up at 0; there is no reset input.
module ctrlblink (
    input  wire clk,
    input  wire sw,
    input  wire btn,
    output wire led0,
    output wire led1,
    output wire led2,
    output wire led3
);
    localparam integer DB_CYCLES = 2000000;

    reg [26:0] cnt = 27'd0;
    reg sw_m = 1'b0, sw_s = 1'b0;
    reg btn_m = 1'b0, btn_s = 1'b0;
    reg db = 1'b0;
    reg [20:0] dbc = 21'd0;
    reg [1:0] sel = 2'd0;

    always @(posedge clk) begin
        cnt <= cnt + 27'd1;
        sw_m <= sw;
        sw_s <= sw_m;
        btn_m <= btn;
        btn_s <= btn_m;
        if (btn_s == db)
            dbc <= 21'd0;
        else if (dbc == DB_CYCLES - 1) begin
            dbc <= 21'd0;
            db <= btn_s;
            if (btn_s)
                sel <= sel + 2'd1;
        end else
            dbc <= dbc + 21'd1;
    end

    wire blink = sw_s ? cnt[26] : cnt[25];

    assign led0 = blink & (sel == 2'd0);
    assign led1 = blink & (sel == 2'd1);
    assign led2 = blink & (sel == 2'd2);
    assign led3 = blink & (sel == 2'd3);
endmodule
