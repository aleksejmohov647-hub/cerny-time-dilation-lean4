# 7VL: Combinatorial Foundations of Discrete Time (Unified Verified Core v5.7)

**Author:** Alex Mokhov ([ORCID: 0009-0005-7759-1974](https://orcid.org))  
**Environment:** Standalone Lean 4 (`Init` only, zero external dependencies, zero `sorry`)

## Summary

`DiscreteTime7VL_UnifiedCore_Hardened.lean` is a self-contained, machine-verified formalization of a pre-geometric combinatorial model of discrete space-time and observer logic. Rather than assuming a smooth manifold $\mathbb{R}^{3,1}$, discrete spatial and temporal structures are derived constructively from finite permutations ($n!$), derangements ($!n$), the Fano plane $\mathrm{PG}(2,2)$, and the signed rook monoid $\tilde{I}_4$, locked at the unique saturation root $n = 3$.

## Verified Components

1. **Exact Recurrences & Saturation ($n = 3$):** Proves that $n = 3$ is the unique root of the saturation jump equation $\Delta_{n+1} - \Delta_n = n(n+1) - 1$ (`uniqueness_saturation_root`) and the unique index yielding a prime subfactorial $!3 = 2$ (`uniqueness_prime_subfactorial`).
2. **Fano Plane $\mathrm{PG}(2,2)$ & Dual Fibrations:** Formalizes incidence geometry, full collineation group $\mathrm{GL}(3,2)$ (order 168), line stabilizer $\mathrm{Stab}(\ell_0)$ (order 24), orbit decomposition $21 = 3 + 6 + 12$, regular action of $A_4$ on $\mathcal{H}_{12}$, and topological non-isomorphism of the dual fibered preorders $4 \times 3$ and $3 \times 4$ in $\mathbf{PreOrd}$ (`no_order_iso_4x3_and_3x4`).
3. **Seven-Valued Singer Calibration Operator:** Verifies $\hat{K} = I_7 + \frac{1}{45}A$, strict invertibility $\det(45\hat{K}) > 0$, and the static Peano unit limit $\hat{K} \to I_7$ at zero syndrome kernel (`singer_calibration_and_classical_limit_verified`).
4. **Signed Rook Monoid $\tilde{I}_4$:** Constructs a flat 16-field matrix realization `Mat4` of order 417 (`constructive_I4_count`, `ITilde4_closed_under_mul`), proves universal associativity (`mat4_mul_assoc`), and establishes unit group order $|U(\tilde{I}_4)| = 48$ (`units_ITilde4_order`).
5. **Absorbing Markov Chain & $\mathbb{Z}^3$ Isotropy:** Verifies the stationary cycle $\pi = (16, 8, 15, 9)$ of $P_{240}$ on $S_3 \sqcup S_4$, reflection positivity, Yaglom conditional spectrum (`markov_reflection_positivity_and_yaglom_verified`), and $(55, 9)$ fourth-order isotropy of 24+24 lattice shells in $\mathbb{Z}^3$ (`stencil_shells_and_isotropy`).
6. **Combinatorial Space-Time Inversion Duality Bridge:** Couples the base inversion deficit $\delta_{\mathrm{inv}} = 4 - 3 = 1$, full Markov cycle weight 48, vacuum flag orbit $|F_{\mathrm{vac}}| = 3$, calibration denominator $45 = 48 - 3$, and time-asymmetry factor $\chi = 48/45 = 16/15$ (`spacetime_inversion_duality_bridge`).

## Verification

```bash
lean DiscreteTime7VL_UnifiedCore_Hardened.lean
```

Requires only a standard Lean 4 toolchain (`Init` only; `Mathlib` is not used).
