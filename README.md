# Expected Synchronization Time of Černý Automata C_n under Biased Bernoulli Inputs

Preprint and standalone Lean 4 formalization (`Init`-only, zero external dependencies, zero `sorry`) analyzing the expected reset time `E_p[T_sync(C_n)]` of the `n`-state Černý automaton `C_n` under independent biased Bernoulli letter inputs (`P(a) = p` in `(0, 1)`, `P(b) = 1 - p`).

## Main Results

* **Closed-Form Binomial Rational Family (`2 <= n <= 7` exact symbolic verification):**
  `R_n(p) = [ C(n-1, 1) p^2 + C(n-1, 2) p + C(n, 3) ] / [ p^2 (1 - p) ]`
* **Optimal Letter Bias & Asymptotic Scaling:**
  * The unique minimizer `p*(n) = 2/3 - 2/(9n) + O(n^-2)` converges monotonically to `p*(infinity) = 2/3`.
  * The leading cubic constant drops from `4/3` (at uniform inputs `p = 1/2`) to `9/8 = 1.125` (a `15.625%` asymptotic reduction), yielding the universal lower bound `R_n(p) > (9/8) n(n - 1)(n - 2)` for all `n >= 3`.
* **Standalone Lean 4 Verification (`CernyBiasedSync_Verified.lean`):**
  * `base_case_n2` & `telescoping_step`: Inductive telescoping recurrence across cardinality layers for arbitrary `n, u, v` in `Z`.
  * `uniform_half_poly` & `cubic_denom_identity`: Exact uniform-input cubic polynomial and denominator factorization proving `p*(n) -> 2/3`.
  * `top_layer_contraction_3_to_8`: Constructive bitmask transitions and top-layer cardinality reduction for `3 <= n <= 8`.
  * `bellman_C3_all_transient` & `bellman_C4_all_transient`: Explicit subset Lyapunov potentials `Phi(S)` and exact one-step Bellman equations for all transient subsets of `C_3` (4 states) and `C_4` (11 states) over arbitrary rationals `p = u/v`.

## Repository Contents

* `cerny_synchronization_final_clean.pdf` — Full preprint with exact symbolic evaluations (`2 <= n <= 13`), telescoping decomposition, asymptotic proofs, and Lean 4 summary.
* `CernyBiasedSync_Verified.lean` — Standalone Lean 4 formalization (`Init`-only, zero `sorry`).
