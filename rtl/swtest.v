// Hardware test, not part of any proof: shows two slide switches and a
// push button on three LEDs, to settle which pin switch SW3 is on and which
// slide position reads as 1 (board/FACTS.md). LED3 blinks as a heartbeat.
module swtest (
    input  wire clk,
    input  wire sw2,    // B13: SW2 per the schematic, "switch 3" per the board file
    input  wire sw3,    // B14: SW3 per the schematic
    input  wire btn3,   // P5:  BTN3, active high
    output wire led0,
    output wire led1,
    output wire led2,
    output wire led3
);
    reg [26:0] cnt = 27'd0;
    always @(posedge clk)
        cnt <= cnt + 27'd1;

    assign led0 = sw2;
    assign led1 = sw3;
    assign led2 = btn3;
    assign led3 = cnt[26];
endmodule
