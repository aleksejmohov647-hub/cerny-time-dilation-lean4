#### Expected Synchronization Time of Černý Automata 

Cncap C sub n
𝐶𝑛
⁠ under Biased Bernoulli Inputs

Preprint and standalone Lean 4 formalization (Init-only, zero external dependencies, zero sorry) analyzing the expected reset time 
𝔼𝑝

[

𝑇sync

(

𝐶𝑛

)

]
⁠ of the 

nn
𝑛
⁠-state Černý automaton 

Cncap C sub n
𝐶𝑛
⁠ under independent biased Bernoulli letter inputs (
ℙ

(

𝑎

)

=𝑝

∈

(

0

,

1

)
⁠, 
ℙ

(

𝑏

)

=1

−𝑝
⁠). 

#### Main Results

* **Closed-Form Binomial Rational Family (
2

≤𝑛

≤7
⁠ exact symbolic verification):**

Rn(p)=(n−11)p2+(n−12)p+(n3)p2(1−p).cap R sub n open paren p close paren equals the fraction with numerator the 2 by 1 column matrix; Row 1: n minus 1, Row 2: 1 end-matrix; p squared plus the 2 by 1 column matrix; Row 1: n minus 1, Row 2: 2 end-matrix; p plus the 2 by 1 column matrix; n, 3 end-matrix; and denominator p squared open paren 1 minus p close paren end-fraction point
𝑅𝑛(𝑝)=𝑛−11𝑝2+𝑛−12𝑝+𝑛3𝑝2(1−𝑝).
* **Optimal Letter Bias & Asymptotic Scaling:** 

  * The unique minimizer 
𝑝*

(

𝑛

)

=23

−29𝑛

+𝑂

(

𝑛−2

)
⁠ converges monotonically to 
𝑝*

(

∞

)

=2

/3
⁠.
  * The leading cubic constant drops from 
4

/3
⁠ (at uniform inputs 
𝑝

=1

/2
⁠) to 
9

/8

=1.125
⁠ (a 
15.625

%
⁠ asymptotic reduction), yielding the universal lower bound 
𝑅𝑛

(

𝑝

)

>98𝑛

(

𝑛

−1

)

(

𝑛

−2

)
⁠ for all 
𝑛

≥3
⁠.
* **Standalone Lean 4 Verification (CernyBiasedSync_Verified.lean):** 

  * base_case_n2 & telescoping_step: Inductive telescoping recurrence across cardinality layers for arbitrary 
𝑛

,

𝑢

,

𝑣

∈ℤ
⁠.
  * uniform_half_poly & cubic_denom_identity: Exact uniform-input cubic polynomial and denominator factorization proving 
𝑝*

(

𝑛

)

→

2

/3
⁠.
  * top_layer_contraction_3_to_8: Constructive bitmask transitions and top-layer cardinality reduction for 
3

≤𝑛

≤8
⁠.
  * bellman_C3_all_transient & bellman_C4_all_transient: Explicit subset Lyapunov potentials 
Φ

(

𝑆

)
⁠ and exact one-step Bellman equations for all transient subsets of 

C3cap C sub 3
𝐶3
⁠ (4 states) and 

C4cap C sub 4
𝐶4
⁠ (11 states) over arbitrary rationals 
𝑝

=𝑢

/𝑣
⁠.

#### Repository Contents

* cerny_synchronization_final_clean.pdf — Full preprint with exact symbolic evaluations (
2

≤𝑛

≤13
⁠), telescoping decomposition, asymptotic proofs, and Lean 4 summary.
* CernyBiasedSync_Verified.lean — Standalone Lean 4 formalization (Init-only, zero sorry).
