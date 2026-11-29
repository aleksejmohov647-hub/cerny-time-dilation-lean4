# 7VL: Combinatorial Space-Time & Observer Inversion Duality (Verified Core v5.7)

**Author:** Alex Mokhov ([ORCID: 0009-0005-7759-1974](https://orcid.org))  
**Verification:** Standalone Lean 4 (`pure Init`, zero external dependencies, zero `sorry`)  
**Zenodo Archive:** [DOI: 10.5281/zenodo.24043887](https://doi.org)

---

## Overview

This repository contains the machine-verified formalization (`DiscreteTime7VL_UnifiedCore_Hardened.lean`) and accompanying technical summary (`7VL_UnifiedCore_v5.7_Revised.pdf`) of a pre-geometric combinatorial model of discrete space-time and observer logic.

Classical scalar counting (the forgetful cardinality functor $U : \mathbf{PreOrd} \to \mathbb{N}$) identifies $3 \times 4 = 4 \times 3 = 12$ and assumes a lossless unit increment independent of observer structure. When a finite observer is modeled as a syndrome projection $\Pi$ with a non-trivial kernel ($p_0 = \mu(\ker \Pi) > 0$), scalar counting splits into two topologically non-isomorphic preorders in $\mathbf{PreOrd}$:
* **Spatial fibration $Q_{4\times 3}$:** 4 base states $\times$ 3 fiber states.
* **Inverted temporal fibration $Q_{3\times 4}$:** 3 base states $\times$ 4 fiber states.

By the pigeonhole principle ($\lvert\mathrm{Fin}\,4\rvert > \lvert\mathrm{Fin}\,3\rvert$), no order-preserving and order-reflecting isomorphism exists between $Q_{4\times 3}$ and $Q_{3\times 4}$, inducing a base inversion deficit $\delta_{\mathrm{inv}} = 4 - 3 = 1$. Its canonical realization over the signed rook monoid $\tilde{I}_4$ (order 417, unit group order 48) and the Fano plane $\mathrm{PG}(2,2)$ locks the system at the unique saturation root $n = 3$ and yields the irreversible time-asymmetry factor:

$$\chi = \frac{48}{45} = \frac{16}{15}$$

In the lossless observer limit ($\varepsilon \to 0$, $p_0 \to 0$), $\chi \to 1$ and the seven-valued Singer calibration operator $\hat{K} = I_7 + \frac{1}{45}A$ collapses to the classical identity matrix $I_7$.

---

## Repository Contents

* **`DiscreteTime7VL_UnifiedCore_Hardened.lean`** — Complete, standalone Lean 4 proof artifact (23 verified theorems, `Init` only, zero `sorry`).
* **`7VL_UnifiedCore_v5.7_Revised.pdf`** — 4-page technical overview with architecture tables, $\mathbf{PreOrd}$ fibration diagrams, Markov cycle distribution plots, and the exact Lean 4 bridge snippet.

---

## Formalized Architecture (23 Theorems in Lean 4)

| Section | Mathematical Structure | Key Lean 4 Theorems |
| :--- | :--- | :--- |
| **1. Recurrences & Saturation** | Derangements $!n$, unique saturation jump root $\Delta_4 - \Delta_3 = 11$ at $n = 3$, unique prime subfactorial $!3 = 2$ | `uniqueness_saturation_root`, `uniqueness_prime_subfactorial` |
| **2. Fano Plane $\mathrm{PG}(2,2)$** | Incidence geometry (21 flags), $\mathrm{GL}(3,2)$ (order 168), $\mathrm{Stab}(\ell_0)$ (order 24), orbits $21 = 3 + 6 + 12$, regular $A_4$ action on $H_{12}$, non-isomorphism $Q_{4\times 3} \not\cong Q_{3\times 4}$ | `gl32_order`, `stab_l0_order`, `a4_order_and_regular_on_H12`, `no_order_iso_4x3_and_3x4` |
| **3. Singer Calibration** | Operator $\hat{K} = I_7 + \frac{1}{45}A$, $\det(45\hat{K}) = 23\,918\,402\,052\,096 > 0$, static Peano limit ($\varepsilon = 0 \implies \hat{K} = I_7$) | `singer_calibration_and_classical_limit_verified` |
| **4. Signed Rook Monoid $\tilde{I}_4$** | Flat 16-field `Mat4` realization of order $417$, associativity, closure under multiplication, unit group $\lvert U(\tilde{I}_4)\rvert = 48$ | `mat4_mul_assoc`, `constructive_I4_count`, `ITilde4_closed_under_mul`, `units_ITilde4_order` |
| **5. Markov Chain & $\mathbb{Z}^3$** | Absorbing chain $P_{240}$ on $S_3 \sqcup S_4$, stationary cycle $\pi = (16, 8, 15, 9)$, reflection positivity, Yaglom spectrum, $(55, 9)$ $\mathbb{Z}^3$ fourth-order isotropy | `markov_reflection_positivity_and_yaglom_verified`, `stencil_shells_and_isotropy` |
| **6. Space-Time Duality Bridge** | Coupling $\delta_{\mathrm{inv}} = 1$, cycle weight $48$, vacuum orbit $\lvert F_{\mathrm{vac}}\rvert = 3$, denominator $45$, and $\chi = 48/45 = 16/15$ | `spacetime_inversion_duality_bridge` |

---

## Local Verification

With Lean 4 installed, verify the entire development directly with zero external packages:

```bash
lean DiscreteTime7VL_UnifiedCore_Hardened.lean
```

A zero exit code confirms complete kernel verification with zero `sorry` and zero custom axioms.
## Repository Contents

* **[`DiscreteTime7VL_UnifiedCore_Hardened.lean`](./DiscreteTime7VL_UnifiedCore_Hardened.lean)** — Complete, standalone Lean 4 proof artifact (23 verified theorems, `Init` only, zero `sorry`).
* **[`7VL_UnifiedCore_v5.7_Revised (1).pdf`](./7VL_UnifiedCore_v5.7_Revised%20(1).pdf)** — 4-page technical overview with architecture tables, $\mathbf{PreOrd}$ fibration diagrams, Markov cycle distribution plots, and the exact Lean 4 bridge snippet.
