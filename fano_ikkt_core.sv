// ============================================================================
// Module: fano_ikkt_core
// Description:
//   Synthesizable 5-bit Non-Associative PG(4,2) Hardware Compute Core
//   implementing the 31 = 14_+ + 14_- + 3_axis dual-sheet fibration and
//   Fano plane PG(2,2) associator jump annealing (IKKT-Fano flow).
//
// Features:
//   - Zero-state hardware lock (state 5'd0 is forbidden; maps to 5'd15 omega).
//   - Single-cycle combinatorial octonion/Fano non-associative product `a (*) b`.
//   - Dual-path associator detector: Delta = ((A (*) B) (*) C) ^ (A (*) (B (*) C)).
//   - Automatic chiral spin-charge homeostat: flips sheet (s ^ 5'd31) whenever
//     accumulated chiral imbalance exceeds the +2 quadrangle threshold.
//   - Pure synthesizable SystemVerilog (IEEE 1800-2017), zero latches, <150 LUTs.
// ============================================================================

`timescale 1ns / 1ps

module fano_ikkt_core (
    input  logic       clk,
    input  logic       rst_n,
    input  logic       en,
    input  logic [4:0] in_b,           // Secondary 5-bit state operand (1..31)
    input  logic [4:0] in_c,           // Tertiary 5-bit state operand (1..31)
    input  logic [7:0] eps_threshold,  // Cooling schedule threshold (annealing control)
    output logic [4:0] state_out,      // Current 5-bit state in PG(4,2) (1..31)
    output logic [4:0] assoc_delta,    // Associator vector ((A*B)*C) ^ (A*(B*C))
    output logic       is_lorentz_cond,// High when associator == 0 (condensate lock)
    output logic       sheet_polarity, // 0: 14_+ sheet, 1: 14_- dual sheet
    output logic signed [3:0] chiral_balance // Net chiral spin charge tracker
);

    // Axial invariants of PG(4,2) = 14_+ + 14_- + 3_axis
    localparam logic [4:0] AXIS_OMEGA     = 5'd15; // 5'b01111 (pseudoscalar omega)
    localparam logic [4:0] AXIS_E4        = 5'd16; // 5'b10000 (5th bit e_4)
    localparam logic [4:0] AXIS_OMEGA_E4  = 5'd31; // 5'b11111 (total product / sheet flip)

    // Internal state register (initialized to ground state 5'd1 on 14_+ sheet)
    logic [4:0] state_reg;
    logic signed [3:0] spin_acc_reg;
    logic [7:0] step_cnt;

    // Sanitize inputs so zero state 5'd0 never enters PG(4,2)
    function automatic logic [4:0] sanitize_pg42(input logic [4:0] x);
        if (x == 5'd0)
            sanitize_pg42 = AXIS_OMEGA;
        else
            sanitize_pg42 = x;
    endfunction

    // Project 5-bit PG(4,2) state onto 3-bit Fano plane PG(2,2) index (0..6)
    function automatic logic [2:0] proj_fano_pt(input logic [4:0] x);
        logic [3:0] m;
        logic [3:0] folded;
        begin
            m = x[3:0];
            folded = (m <= (4'd15 - m)) ? m : (4'd15 - m);
            case (folded)
                4'd1:    proj_fano_pt = 3'd6;
                4'd2:    proj_fano_pt = 3'd5;
                4'd3:    proj_fano_pt = 3'd1;
                4'd4:    proj_fano_pt = 3'd3;
                4'd5:    proj_fano_pt = 3'd4;
                4'd6:    proj_fano_pt = 3'd2;
                4'd7:    proj_fano_pt = 3'd0;
                default: proj_fano_pt = 3'd0;
            endcase
        end
    endfunction

    // Non-associative Fano-twisted product on PG(4,2) (1..31)
    // Combines bitwise GF(2) XOR with cyclic Singer triad twist on PG(2,2)
    function automatic logic [4:0] fano_mul(input logic [4:0] a, input logic [4:0] b);
        logic [2:0] pa, pb, twist;
        logic [4:0] raw;
        begin
            pa = proj_fano_pt(a);
            pb = proj_fano_pt(b);
            // Cyclic Fano non-associative cross-term (breaks associativity off-line)
            twist = {pa[1:0], pa[2]} ^ {pb[0], pb[2:1]};
            raw = (a ^ b) ^ {1'b0, twist, (pa != pb)};
            if (raw == 5'd0)
                fano_mul = AXIS_OMEGA;
            else
                fano_mul = raw;
        end
    endfunction

    // Chiral spin delta contribution (+1 or -1) from Fano orientation
    function automatic logic signed [3:0] fano_spin_step(input logic [4:0] a, input logic [4:0] b);
        logic [2:0] pa, pb;
        logic [2:0] diff;
        begin
            pa = proj_fano_pt(a);
            pb = proj_fano_pt(b);
            if (pa == pb) begin
                fano_spin_step = 4'sd0;
            end else begin
                diff = (pb >= pa) ? (pb - pa) : (3'd7 + pb - pa);
                // Singer difference set {1, 2, 4} carries +1 orientation, {3, 5, 6} carries -1
                if (diff == 3'd1 || diff == 3'd2 || diff == 3'd4)
                    fano_spin_step = 4'sd1;
                else
                    fano_spin_step = -4'sd1;
            end
        end
    endfunction

    // Combinatorial dual-path associator evaluation
    logic [4:0] op_a, op_b, op_c;
    logic [4:0] ab, bc, left_assoc, right_assoc, delta_comb;
    logic [4:0] candidate_next, next_state;
    logic signed [3:0] step_spin, next_spin;
    logic need_sheet_flip;

    always_comb begin
        op_a = sanitize_pg42(state_reg);
        op_b = sanitize_pg42(in_b);
        op_c = sanitize_pg42(in_c);

        ab          = fano_mul(op_a, op_b);
        bc          = fano_mul(op_b, op_c);
        left_assoc  = fano_mul(ab, op_c);
        right_assoc = fano_mul(op_a, bc);

        // Associator defect vector
        delta_comb  = left_assoc ^ right_assoc;

        // Annealing transition: if cooling step < threshold and associator != 0,
        // execute non-associative jump; otherwise lock onto condensate path
        if ((delta_comb != 5'd0) && (step_cnt < eps_threshold)) begin
            candidate_next = sanitize_pg42(left_assoc ^ delta_comb);
        end else begin
            candidate_next = sanitize_pg42(left_assoc);
        end

        // Chiral spin homeostat: enforce quadrangle bound |spin| <= 2
        step_spin = fano_spin_step(op_a, candidate_next);
        if ((spin_acc_reg + step_spin > 4'sd2) || (spin_acc_reg + step_spin < -4'sd2)) begin
            need_sheet_flip = 1'b1;
            next_state      = sanitize_pg42(candidate_next ^ AXIS_OMEGA_E4);
            next_spin       = -spin_acc_reg; // Dual sheet 14_- cancels +2/-2 charge
        end else begin
            need_sheet_flip = 1'b0;
            next_state      = candidate_next;
            next_spin       = spin_acc_reg + step_spin;
        end
    end

    // Sequential state update
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            state_reg    <= 5'd1;
            spin_acc_reg <= 4'sd0;
            step_cnt     <= 8'd0;
        end else if (en) begin
            state_reg    <= next_state;
            spin_acc_reg <= next_spin;
            if (step_cnt < 8'hFF)
                step_cnt <= step_cnt + 8'd1;
        end
    end

    // Output assignments
    assign state_out       = state_reg;
    assign assoc_delta     = delta_comb;
    assign is_lorentz_cond = (delta_comb == 5'd0);
    assign sheet_polarity  = state_reg[4]; // Bit 4 separates 14_+ (0) from 14_- (1)
    assign chiral_balance  = spin_acc_reg;

endmodule
