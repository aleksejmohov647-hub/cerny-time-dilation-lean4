/-
  Exact Expected Synchronization Time of Černý Automata C_n under Biased Bernoulli Inputs
  Standalone Lean 4 Verification (Core `Init` only, zero external axioms, zero `sorry`)

  Contents:
  1. Exact polynomial numerators `cernyNum` and layer increments `layerDeltaNum`
  2. Inductive telescoping recurrence `telescoping_step` for arbitrary n >= 2
  3. Uniform-input polynomial identity (`uniform_half_poly`) and cubic lower bound
     denominator identity (`cubic_denom_identity`)
  4. Constructive bitmask transitions and top-layer contraction for C_n (3 = 0
    for 0 > (n - 1)
  low ||| high

/-- Contraction letter b: maps 0 -> 1 and fixes x >= 1 on bitmask S -/
def actB (mask : Nat) : Nat :=
  let without0 := mask &&& (~~~1)
  if (mask &&& 1) == 1 then without0 ||| 2 else without0

/-- Population count (subset cardinality |S|) -/
def popcount : Nat → Nat
  | 0 => 0
  | k + 1 => ((k + 1) &&& 1) + popcount ((k + 1) >>> 1)

/-- Top layer Q_n = 2^n - 1 is invariant under a and contracts by 1 under b for 3 <= n <= 8 -/
theorem top_layer_contraction_3_to_8 :
    (actA 3 7 == 7 ∧ popcount (actB 7) == 2) ∧
    (actA 4 15 == 15 ∧ popcount (actB 15) == 3) ∧
    (actA 5 31 == 31 ∧ popcount (actB 31) == 4) ∧
    (actA 6 63 == 63 ∧ popcount (actB 63) == 5) ∧
    (actA 7 127 == 127 ∧ popcount (actB 127) == 6) ∧
    (actA 8 255 == 255 ∧ popcount (actB 255) == 7) := by
  decide

-- ============================================================================
-- 4. Complete Exact Symbolic Bellman Verification for C_3 (4 Transient States)
-- ============================================================================

/-- Scaled potential 6 * u^2 * (v - u) * Phi(S) for all non-empty subsets of C_3.
    Transient masks: 3={0,1}, 5={0,2}, 6={1,2}, 7={0,1,2}. Singletons (1,2,4) -> 0. -/
def phiC3 (u v : Int) (mask : Nat) : Int :=
  let w := v - u
  match mask with
  | 3 => 6 * (3 * u * u * u + 4 * u * u * w + u * w * w)
  | 5 => 6 * (3 * u * u * u + 5 * u * u * w + 3 * u * w * w + w * w * w)
  | 6 => 6 * (3 * u * u * u + 6 * u * u * w + 4 * u * w * w + w * w * w)
  | 7 => 6 * (4 * u * u * u + 7 * u * u * w + 4 * u * w * w + w * w * w)
  | _ => 0

theorem phiC3_matches_cernyNum3 (u v : Int) :
    phiC3 u v 7 = v * cernyNum 3 u v := by
  dsimp [phiC3, cernyNum]
  grind

/-- Exact one-step Bellman equation for all 4 transient subsets of C_3
    over arbitrary rationals p = u / v:
    u * Phi(a(S)) + (v - u) * Phi(b(S)) = v * Phi(S) - 6 u^2 (v - u) v -/
theorem bellman_C3_all_transient (u v : Int) :
    (u * phiC3 u v (actA 3 3) + (v - u) * phiC3 u v (actB 3) = v * phiC3 u v 3 - 6 * u * u * (v - u) * v) ∧
    (u * phiC3 u v (actA 3 5) + (v - u) * phiC3 u v (actB 5) = v * phiC3 u v 5 - 6 * u * u * (v - u) * v) ∧
    (u * phiC3 u v (actA 3 6) + (v - u) * phiC3 u v (actB 6) = v * phiC3 u v 6 - 6 * u * u * (v - u) * v) ∧
    (u * phiC3 u v (actA 3 7) + (v - u) * phiC3 u v (actB 7) = v * phiC3 u v 7 - 6 * u * u * (v - u) * v) := by
  dsimp [phiC3, actA, actB]
  grind

-- ============================================================================
-- 5. Complete Exact Symbolic Bellman Verification for C_4 (11 Transient States)
-- ============================================================================

/-- Scaled potential 6 * u^2 * (v - u) * Phi(S) for all non-empty subsets of C_4.
    Transient masks (11 states):
      Size 2: 3={0,1}, 5={0,2}, 6={1,2}, 9={0,3}, 10={1,3}, 12={2,3}
      Size 3: 7={0,1,2}, 11={0,1,3}, 13={0,2,3}, 14={1,2,3}
      Size 4: 15={0,1,2,3}
    Singletons (1, 2, 4, 8) -> 0. -/
def phiC4 (u v : Int) (mask : Nat) : Int :=
  let w := v - u
  match mask with
  -- Cardinality 2 (adjacent pairs)
  | 9  => 6 * (3 * v * v * v + 3 * u * u * v)
  | 12 => 6 * (u * w * v + 3 * v * v * v + 3 * u * u * v)
  | 6  => 6 * (2 * u * w * v + 3 * v * v * v + 3 * u * u * v)
  | 3  => 6 * (u * u * w + 2 * u * u * w + 3 * u * v * v + 3 * u * u * u)
  -- Cardinality 2 (antipodal pairs)
  | 5  => 6 * (2 * u * v * v + 3 * v * v * v + 3 * u * u * v)
  | 10 => 6 * (u * w * v + 2 * u * v * v + 3 * v * v * v + 3 * u * u * v)
  -- Cardinality 3
  | 7  => 6 * (3 * v * (u * u + u * v + v * v))
  | 11 => 6 * (3 * v * (u * u + u * v + v * v))
  | 13 => 6 * (3 * u * u * v + 2 * u * v * v + 4 * v * v * v)
  | 14 => 6 * (2 * u * u * v + 3 * u * v * v + 4 * v * v * v)
  -- Cardinality 4 (full state Q_4)
  | 15 => 6 * (v * (3 * u * u + 3 * u * v + 4 * v * v))
  | _  => 0

theorem phiC4_matches_cernyNum4 (u v : Int) :
    phiC4 u v 15 = v * cernyNum 4 u v := by
  dsimp [phiC4, cernyNum]
  grind

/-- Exact one-step Bellman equation for all 11 transient subsets of C_4
    over arbitrary rationals p = u / v:
    u * Phi(a(S)) + (v - u) * Phi(b(S)) = v * Phi(S) - 6 u^2 (v - u) v -/
theorem bellman_C4_all_transient (u v : Int) :
    (u * phiC4 u v (actA 4 3)  + (v - u) * phiC4 u v (actB 3)  = v * phiC4 u v 3  - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 5)  + (v - u) * phiC4 u v (actB 5)  = v * phiC4 u v 5  - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 6)  + (v - u) * phiC4 u v (actB 6)  = v * phiC4 u v 6  - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 7)  + (v - u) * phiC4 u v (actB 7)  = v * phiC4 u v 7  - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 9)  + (v - u) * phiC4 u v (actB 9)  = v * phiC4 u v 9  - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 10) + (v - u) * phiC4 u v (actB 10) = v * phiC4 u v 10 - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 11) + (v - u) * phiC4 u v (actB 11) = v * phiC4 u v 11 - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 12) + (v - u) * phiC4 u v (actB 12) = v * phiC4 u v 12 - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 13) + (v - u) * phiC4 u v (actB 13) = v * phiC4 u v 13 - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 14) + (v - u) * phiC4 u v (actB 14) = v * phiC4 u v 14 - 6 * u * u * (v - u) * v) ∧
    (u * phiC4 u v (actA 4 15) + (v - u) * phiC4 u v (actB 15) = v * phiC4 u v 15 - 6 * u * u * (v - u) * v) := by
  dsimp [phiC4, actA, actB]
  grind

end CernyBiasedSync
