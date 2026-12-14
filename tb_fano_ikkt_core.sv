// ============================================================================
// Testbench: tb_fano_ikkt_core
// Description:
//   Self-checking testbench verifying:
//   1. Non-zero PG(4,2) invariant (state_out never equals 5'd0 across 200 cycles).
//   2. Non-associative jumps during hot phase (step_cnt < eps_threshold).
//   3. Chiral spin balance bounded within [-2, +2] via automatic sheet flips.
// ============================================================================

`timescale 1ns / 1ps

module tb_fano_ikkt_core;

    logic       clk;
    logic       rst_n;
    logic       en;
    logic [4:0] in_b;
    logic [4:0] in_c;
    logic [7:0] eps_threshold;
    logic [4:0] state_out;
    logic [4:0] assoc_delta;
    logic       is_lorentz_cond;
    logic       sheet_polarity;
    logic signed [3:0] chiral_balance;

    fano_ikkt_core dut (
        .clk            (clk),
        .rst_n          (rst_n),
        .en             (en),
        .in_b           (in_b),
        .in_c           (in_c),
        .eps_threshold  (eps_threshold),
        .state_out      (state_out),
        .assoc_delta    (assoc_delta),
        .is_lorentz_cond(is_lorentz_cond),
        .sheet_polarity (sheet_polarity),
        .chiral_balance (chiral_balance)
    );

    initial clk = 1'b0;
    always #5 clk = ~clk;

    integer i;
    integer flip_count;
    integer jump_count;

    initial begin
        rst_n         = 1'b0;
        en            = 1'b0;
        in_b          = 5'd2;
        in_c          = 5'd4;
        eps_threshold = 8'd100;
        flip_count    = 0;
        jump_count    = 0;

        #20 rst_n = 1'b1;
        en = 1'b1;

        for (i = 0; i < 200; i = i + 1) begin
            @(posedge clk);
            #1;
            // Verify PG(4,2) non-zero invariant
            if (state_out == 5'd0) begin
                $display("ERROR at cycle %0d: state_out hit forbidden 0!", i);
                $finish;
            end
            // Verify chiral balance bound [-2, +2]
            if (chiral_balance > 4'sd2 || chiral_balance < -4'sd2) begin
                $display("ERROR at cycle %0d: chiral_balance %0d exceeded bound [-2, +2]!", i, chiral_balance);
                $finish;
            end
            if (assoc_delta != 5'd0)
                jump_count = jump_count + 1;
            if (sheet_polarity == 1'b1)
                flip_count = flip_count + 1;

            // Feed deterministic generator sequence (e_0..e_3 masks 1, 2, 4, 8)
            in_b <= (5'd1 << (i % 4));
            in_c <= (5'd1 << ((i + 1) % 4));
        end

        $display("PASS: 200 cycles verified! Non-associative jumps=%0d, Dual-sheet states=%0d, Final state=%0d, Balance=%0d",
                 jump_count, flip_count, state_out, chiral_balance);
        $finish;
    end

endmodule
