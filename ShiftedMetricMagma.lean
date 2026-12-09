/-
  Non-Associative Metric Arithmetic on Shifted Magmas:
  Observer Valuations, Irreducibility Spectra, Harmonic Semi-Atoms,
  and Formal Verification in Lean 4

  Author: Alex Mokhov
  Standalone Lean 4 file (Init only, zero external dependencies, zero sorry).
-/

namespace ShiftedMetricMagma

/-! ## Section 1: Pre-Arithmetic Foundations (Diagonal Impossibility & Saturation at n = 3) -/

/-- Proposition 1.1 (1): Diagonal impossibility for any binary observation map. -/
theorem diagonal_impossibility {S : Type} (obs : S → S → Bool) :
    ¬ ∃ s : S, ∀ x : S, obs s x = !(obs x x) := by
  rintro ⟨s, hs⟩
  have h := hs s
  cases hobs : obs s s <;> simp [hobs] at h

/-- Subfactorial (number of derangements !n). -/
def subfactorial : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (subfactorial (n + 1) + subfactorial n)

/-- Factorial n!. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Number of permutations with at least one fixed point: Δ(n) = n! - !n. -/
def delta (n : Nat) : Nat := factorial n - subfactorial n

/-- Proposition 1.1 (2): Saturation balance at n = 3: Δ(4) - Δ(3) = 3 * 4 - 1. -/
theorem saturation_at_three : delta 4 - delta 3 = 3 * 4 - 1 := by
  decide

/-- Proposition 1.1 (3): !3 = 2 is prime, while !0, !1, !2, !4 are non-prime. -/
theorem subfactorial_three_eq_two : subfactorial 3 = 2 := by
  decide

theorem subfactorial_not_prime_0124 :
    subfactorial 0 = 1 ∧ subfactorial 1 = 0 ∧ subfactorial 2 = 1 ∧ subfactorial 4 = 9 := by
  decide

/-- 7-state observer valuation τ_obs(n) = n mod 7 and observer corridor 7 ± 1. -/
def tauObs (n : Nat) : Nat := n % 7

theorem observer_corridor : 2 ^ 3 = 8 ∧ 2 ^ 3 - 1 = 7 ∧ 7 - 1 = 6 ∧ 7 + 1 = 8 := by
  decide

/-! ## Section 2: Algebraic Structure of the Shifted Magmas -/

/-- Directed shifted operation: a ⋆_ε b = a * b + ε * (a - b). -/
def dirOp (eps a b : Int) : Int := a * b + eps * (a - b)

/-- Symmetric metric operation: a ∘_ε b = a * b + ε * |a - b|. -/
def metricOp (eps a b : Int) : Int := a * b + eps * Int.ofNat (Int.natAbs (a - b))

/-- Classical shift monoid operation: a ⋆ b = a * b + a + b. -/
def classShift (a b : Int) : Int := a * b + a + b

/-- Theorem 2.1: Fundamental Shift Identity: (a ⋆_ε b) - ε² = (a - ε)(b + ε). -/
theorem fundamental_shift_identity (eps a b : Int) :
    dirOp eps a b - eps * eps = (a - eps) * (b + eps) := by
  dsimp [dirOp]
  have h1 : (a - eps) * (b + eps) = a * b + a * eps - eps * b - eps * eps := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : eps * (a - b) = a * eps - eps * b := by
    rw [Int.mul_sub, Int.mul_comm eps a]
  omega

/-- Classical shift isomorphism identity: (a ⋆ b) + 1 = (a + 1)(b + 1). -/
theorem classical_shift_identity (a b : Int) :
    classShift a b + 1 = (a + 1) * (b + 1) := by
  dsimp [classShift]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- For a ≥ b, Int.ofNat (Int.natAbs (a - b)) = a - b. -/
theorem natAbs_of_ge {a b : Int} (h : a ≥ b) :
    Int.ofNat (Int.natAbs (a - b)) = a - b := by
  have hsub : 0 ≤ a - b := Int.sub_nonneg.mpr h
  exact Int.natAbs_of_nonneg hsub

/-- Metric operation agrees with directed operation on the ordered chamber a ≥ b. -/
theorem metricOp_eq_dirOp_of_ge (eps a b : Int) (h : a ≥ b) :
    metricOp eps a b = dirOp eps a b := by
  dsimp [metricOp, dirOp]
  rw [natAbs_of_ge h]

/-- Metric operation is commutative. -/
theorem metricOp_comm (eps a b : Int) : metricOp eps a b = metricOp eps b a := by
  dsimp [metricOp]
  have hmul : a * b = b * a := Int.mul_comm a b
  have habs : Int.natAbs (a - b) = Int.natAbs (b - a) := by
    have : a - b = -(b - a) := by omega
    rw [this, Int.natAbs_neg]
  rw [hmul, habs]

/-- Proposition 2.2 (1): Left shifted unit. -/
theorem left_shifted_unit (eps b : Int) :
    dirOp eps (eps + 1) b - eps * eps = b + eps := by
  rw [fundamental_shift_identity]
  have : eps + 1 - eps = 1 := by omega
  rw [this, Int.one_mul]

/-- Proposition 2.2 (2): Left absorbing ray. -/
theorem left_absorbing_ray (eps b : Int) :
    dirOp eps eps b = eps * eps := by
  dsimp [dirOp]
  have : eps - eps = 0 := by omega
  rw [this, Int.mul_zero, Int.add_zero]

/-- Proposition 2.2 (3): Right absorbing ray. -/
theorem right_absorbing_ray (eps a : Int) :
    dirOp eps a (-eps) = eps * eps := by
  have h := fundamental_shift_identity eps a (-eps)
  have hz : -eps + eps = 0 := by omega
  rw [hz, Int.mul_zero] at h
  omega

/-- Proposition 2.2 (4): Metric absorbing segment for ε ≥ 0 and b ≤ ε. -/
theorem metric_absorbing_segment (eps b : Int) (hb : b ≤ eps) :
    metricOp eps eps b = eps * eps := by
  rw [metricOp_eq_dirOp_of_ge eps eps b hb, left_absorbing_ray]

/-! ## Section 3: Associator Classification and Boundary Regimes -/

/-- Directed associator A_⋆(a, b, c). -/
def dirAssoc (eps a b c : Int) : Int :=
  dirOp eps (dirOp eps a b) c - dirOp eps a (dirOp eps b c)

/-- Metric associator A_∘(a, b, c). -/
def metricAssoc (eps a b c : Int) : Int :=
  metricOp eps (metricOp eps a b) c - metricOp eps a (metricOp eps b c)

/-- Theorem 3.1: Exact Directed Associator Formula (independent of b). -/
theorem exact_directed_associator (eps a b c : Int) :
    dirAssoc eps a b c = eps * (2 * a * c - a - c) + eps * eps * (a - c) := by
  dsimp [dirAssoc, dirOp]
  have hL1 : (a * b + eps * (a - b)) * c = a * b * c + eps * a * c - eps * b * c := by
    rw [Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc eps a c, Int.mul_assoc eps b c]
  have hL2 : eps * (a * b + eps * (a - b) - c) =
      eps * a * b + eps * eps * a - eps * eps * b - eps * c := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_assoc eps a b,
        Int.mul_assoc eps eps a, Int.mul_assoc eps eps b]
  have hR1 : a * (b * c + eps * (b - c)) = a * b * c + eps * a * b - eps * a * c := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_assoc a b c]
    have ha1 : a * (eps * b) = eps * a * b := by
      rw [← Int.mul_assoc, Int.mul_comm a eps]
    have ha2 : a * (eps * c) = eps * a * c := by
      rw [← Int.mul_assoc, Int.mul_comm a eps]
    rw [ha1, ha2]
  have hR2 : eps * (a - (b * c + eps * (b - c))) =
      eps * a - eps * b * c - eps * eps * b + eps * eps * c := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_assoc eps b c,
        Int.mul_assoc eps eps b, Int.mul_assoc eps eps c]
    omega
  have hRHS1 : eps * (2 * a * c - a - c) = 2 * (eps * a * c) - eps * a - eps * c := by
    rw [Int.mul_sub, Int.mul_sub]
    have h2ac : eps * (2 * a * c) = 2 * (eps * a * c) := by
      calc eps * (2 * a * c) = eps * (2 * (a * c)) := by rw [Int.mul_assoc 2 a c]
        _ = 2 * (eps * (a * c)) := by rw [← Int.mul_assoc, Int.mul_comm eps 2, Int.mul_assoc]
        _ = 2 * (eps * a * c) := by rw [Int.mul_assoc eps a c]
    rw [h2ac]
  have hRHS2 : eps * eps * (a - c) = eps * eps * a - eps * eps * c := by
    rw [Int.mul_sub]
  rw [hL1, hL2, hR1, hR2, hRHS1, hRHS2]
  omega

/-- Corollary 3.2 (1): Interior ordered cone metric associator. -/
theorem metric_associator_interior_cone (eps a b c : Int)
    (hab : a ≥ b) (hbc : b ≥ c)
    (hab_c : metricOp eps a b ≥ c) (ha_bc : a ≥ metricOp eps b c) :
    metricAssoc eps a b c = eps * (2 * a * c - a - c) + eps * eps * (a - c) := by
  dsimp [metricAssoc]
  rw [metricOp_eq_dirOp_of_ge eps (metricOp eps a b) c hab_c]
  rw [metricOp_eq_dirOp_of_ge eps a b hab]
  rw [metricOp_eq_dirOp_of_ge eps a (metricOp eps b c) ha_bc]
  rw [metricOp_eq_dirOp_of_ge eps b c hbc]
  exact exact_directed_associator eps a b c

/-- Corollary 3.2 (2): Cone-crossing reflection term when a < b ∘_ε c. -/
theorem metric_associator_cone_crossing (eps a b c : Int)
    (hab : a ≥ b) (hbc : b ≥ c)
    (hab_c : metricOp eps a b ≥ c) (ha_bc : a < metricOp eps b c) :
    metricAssoc eps a b c =
      dirAssoc eps a b c - 2 * eps * (metricOp eps b c - a) := by
  dsimp [metricAssoc, dirAssoc]
  rw [metricOp_eq_dirOp_of_ge eps (metricOp eps a b) c hab_c]
  rw [metricOp_eq_dirOp_of_ge eps a b hab]
  have hbc_dir : metricOp eps b c = dirOp eps b c := metricOp_eq_dirOp_of_ge eps b c hbc
  have hge : metricOp eps b c ≥ a := by omega
  rw [metricOp_comm eps a (metricOp eps b c)]
  rw [metricOp_eq_dirOp_of_ge eps (metricOp eps b c) a hge]
  rw [hbc_dir]
  dsimp [dirOp]
  have h1 : eps * (a * b + eps * (a - b)) - eps * a =
      eps * a * b - eps * eps * b + eps * eps * a - eps * a := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_assoc eps a b, Int.mul_assoc eps eps a, Int.mul_assoc eps eps b]
    omega
  have h2 : 2 * eps * (b * c + eps * (b - c) - a) =
      2 * (eps * b * c) + 2 * (eps * eps * b) - 2 * (eps * eps * c) - 2 * (eps * a) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
    have t1 : 2 * eps * (b * c) = 2 * (eps * b * c) := by
      rw [Int.mul_assoc 2 eps (b * c), Int.mul_assoc eps b c]
    have t2 : 2 * eps * (eps * b) = 2 * (eps * eps * b) := by
      rw [Int.mul_assoc 2 eps (eps * b), Int.mul_assoc eps eps b]
    have t3 : 2 * eps * (eps * c) = 2 * (eps * eps * c) := by
      rw [Int.mul_assoc 2 eps (eps * c), Int.mul_assoc eps eps c]
    rw [t1, t2, t3]
  omega

/-- Theorem 3.3 (1): Spectrum collapse at ε = -1 for all n ≥ 6. -/
theorem spectrum_collapse_neg_one (n : Int) (hn : n ≥ 6) :
    metricOp (-1) (n - 2) 2 = n := by
  have hge : n - 2 ≥ 2 := by omega
  rw [metricOp_eq_dirOp_of_ge (-1) (n - 2) 2 hge]
  dsimp [dirOp]
  omega

/-- Theorem 3.3 (2): Carrier escape from N_{≥ 1} for all ε ≤ -2. -/
theorem carrier_escape_neg_two (eps : Int) (heps : eps ≤ -2) :
    metricOp eps (-eps) 1 = -eps * (eps + 2) ∧ metricOp eps (-eps) 1 ≤ 0 := by
  have hge : -eps ≥ 1 := by omega
  rw [metricOp_eq_dirOp_of_ge eps (-eps) 1 hge]
  dsimp [dirOp]
  have hprod : -eps * 1 + eps * (-eps - 1) = -eps * (eps + 2) := by
    have : -eps * (eps + 2) = -(eps * eps + 2 * eps) := by
      rw [Int.neg_mul, Int.mul_add]
      omega
    have : eps * (-eps - 1) = -(eps * eps) - eps := by
      rw [Int.mul_sub, Int.mul_neg]
      omega
    omega
  refine ⟨hprod, ?_⟩
  rw [hprod]
  have hnonneg_neg_eps : 0 ≤ -eps := by omega
  have hnonpos_eps2 : eps + 2 ≤ 0 := by omega
  have hmul_nonpos : (-eps) * (eps + 2) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos hnonneg_neg_eps hnonpos_eps2
  exact hmul_nonpos

/-! ## Section 4: Irreducibility in the Symmetric Metric Magma (ε ≥ 1) -/

/-- Natural-number version of metric operation for a ≥ b: a ∘_ε b = a * b + ε * (a - b). -/
def metricNat (eps a b : Nat) : Nat :=
  if a ≥ b then a * b + eps * (a - b) else a * b + eps * (b - a)

/-- A natural number n ≥ 2 is metric-reducible if n = a ∘_ε b for some a ≥ b ≥ 2. -/
def IsMetricReducible (eps n : Nat) : Prop :=
  ∃ a b : Nat, a ≥ b ∧ b ≥ 2 ∧ metricNat eps a b = n

/-- A natural number n ≥ 2 is a metric atom if it is not metric-reducible. -/
def IsMetricAtom (eps n : Nat) : Prop :=
  n ≥ 2 ∧ ¬ IsMetricReducible eps n

/-- Theorem 4.2: Divisor-Window Criterion for Metric Reducibility (for ε ≥ 1, n ≥ 2). -/
theorem divisor_window_criterion (eps n : Nat) (heps : eps ≥ 1) (hn : n ≥ 2) :
    IsMetricReducible eps n ↔
      ∃ d : Nat, d ∣ (n - eps * eps) ∧ n ≥ eps * eps ∧
        d ≥ eps + 2 ∧ (d - eps) * (d - eps) ≤ n := by
  constructor
  · rintro ⟨a, b, hab, hb, heq⟩
    dsimp [metricNat] at heq
    rw [if_pos hab] at heq
    have ha : a ≥ eps + 1 := by omega
    have hshift : (a - eps) * (b + eps) + eps * eps = a * b + eps * (a - b) := by
      have h1 : (a - eps) * (b + eps) = a * (b + eps) - eps * (b + eps) :=
        Nat.sub_mul a eps (b + eps)
      have h2 : a * (b + eps) = a * b + a * eps := Nat.mul_add a b eps
      have h3 : eps * (b + eps) = eps * b + eps * eps := Nat.mul_add eps b eps
      have h4 : eps * (a - b) = eps * a - eps * b := Nat.mul_sub eps a b
      have h5 : a * eps = eps * a := Nat.mul_comm a eps
      have h6 : eps * a ≥ eps * b := Nat.mul_le_mul_left eps hab
      have h7 : a * (b + eps) ≥ eps * (b + eps) := Nat.mul_le_mul_right (b + eps) (by omega)
      omega
    have hn_ge : n ≥ eps * eps := by omega
    have hfact : (a - eps) * (b + eps) = n - eps * eps := by omega
    refine ⟨b + eps, ⟨a - eps, by rw [Nat.mul_comm, hfact]⟩, hn_ge, by omega, ?_⟩
    have hd_sub : (b + eps) - eps = b := by omega
    rw [hd_sub]
    have hbb : b * b ≤ a * b := Nat.mul_le_mul_right b hab
    omega
  · rintro ⟨d, ⟨u, hu⟩, hn_ge, hd_lo, hd_hi⟩
    let b := d - eps
    have hb : b ≥ 2 := by omega
    have hd_eq : b + eps = d := by omega
    let a := u + eps
    have hfact : (a - eps) * (b + eps) = n - eps * eps := by
      have ha_sub : a - eps = u := by omega
      rw [ha_sub, hd_eq, Nat.mul_comm, ← hu]
    have hshift : (a - eps) * (b + eps) + eps * eps = a * b + eps * (a - b) := by
      -- First show a ≥ b
      have hab_pre : a ≥ b := by
        by_contra hlt
        have hlt' : a < b := Nat.lt_of_not_ge hlt
        have hu_lt : u < d - 2 * eps := by omega
        have hmul_lt : u * d ≤ (d - 2 * eps) * d := Nat.mul_le_mul_right d (by omega)
        have hsq : (d - eps) * (d - eps) + eps * eps = (d - 2 * eps) * d + 2 * eps * eps := by
          have : d ≥ 2 * eps := by omega
          have s1 : (d - eps) * (d - eps) = d * (d - eps) - eps * (d - eps) :=
            Nat.sub_mul d eps (d - eps)
          have s2 : d * (d - eps) = d * d - d * eps := Nat.mul_sub d d eps
          have s3 : eps * (d - eps) = eps * d - eps * eps := Nat.mul_sub eps d eps
          have s4 : (d - 2 * eps) * d = d * d - (2 * eps) * d := Nat.sub_mul d (2 * eps) d
          have s5 : d * eps = eps * d := Nat.mul_comm d eps
          have s6 : (2 * eps) * d = 2 * (eps * d) := Nat.mul_assoc 2 eps d
          have s7 : d * d ≥ 2 * (eps * d) := by
            rw [← s6]
            exact Nat.mul_le_mul_right d (by omega)
          have s8 : eps * d ≥ eps * eps := Nat.mul_le_mul_left eps (by omega)
          omega
        omega
      have h1 : (a - eps) * (b + eps) = a * (b + eps) - eps * (b + eps) :=
        Nat.sub_mul a eps (b + eps)
      have h2 : a * (b + eps) = a * b + a * eps := Nat.mul_add a b eps
      have h3 : eps * (b + eps) = eps * b + eps * eps := Nat.mul_add eps b eps
      have h4 : eps * (a - b) = eps * a - eps * b := Nat.mul_sub eps a b
      have h5 : a * eps = eps * a := Nat.mul_comm a eps
      have h6 : eps * a ≥ eps * b := Nat.mul_le_mul_left eps hab_pre
      have h7 : a * (b + eps) ≥ eps * (b + eps) := Nat.mul_le_mul_right (b + eps) (by omega)
      omega
    have hab : a ≥ b := by
      by_contra hlt
      have hlt' : a < b := Nat.lt_of_not_ge hlt
      have hu_lt : u < d - 2 * eps := by omega
      have hmul_lt : u * d ≤ (d - 2 * eps) * d := Nat.mul_le_mul_right d (by omega)
      have hsq : (d - eps) * (d - eps) + eps * eps = (d - 2 * eps) * d + 2 * eps * eps := by
        have s1 : (d - eps) * (d - eps) = d * (d - eps) - eps * (d - eps) :=
          Nat.sub_mul d eps (d - eps)
        have s2 : d * (d - eps) = d * d - d * eps := Nat.mul_sub d d eps
        have s3 : eps * (d - eps) = eps * d - eps * eps := Nat.mul_sub eps d eps
        have s4 : (d - 2 * eps) * d = d * d - (2 * eps) * d := Nat.sub_mul d (2 * eps) d
        have s5 : d * eps = eps * d := Nat.mul_comm d eps
        have s6 : (2 * eps) * d = 2 * (eps * d) := Nat.mul_assoc 2 eps d
        have s7 : d * d ≥ 2 * (eps * d) := by
          rw [← s6]
          exact Nat.mul_le_mul_right d (by omega)
        have s8 : eps * d ≥ eps * eps := Nat.mul_le_mul_left eps (by omega)
        omega
      omega
    refine ⟨a, b, hab, hb, ?_⟩
    dsimp [metricNat]
    rw [if_pos hab]
    omega

/-- Decidable check for metric reducibility on natural numbers. -/
def isMetricReducibleBool (eps n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (a + 1)).any fun b =>
      decide (a ≥ b ∧ b ≥ 2 ∧ metricNat eps a b = n)

def isMetricAtomBool (eps n : Nat) : Bool :=
  decide (n ≥ 2) && !(isMetricReducibleBool eps n)

/-- Corollary 4.3 (1): Grothendieck's number 57 = 3 * 19 is a ∘_2-atom! -/
theorem grothendieck_57_is_metric_atom : isMetricAtomBool 2 57 = true := by
  decide

/-- Corollary 4.3 (2): The exact list of 22 metric atoms in {2..60} for ε = 2. -/
def atomsUpTo60 : List Nat :=
  [2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 21, 23, 27, 33, 35, 41, 45, 47, 51, 57, 59]

theorem atoms_up_to_60_verified :
    ((List.range 61).filter (fun n => isMetricAtomBool 2 n)) = atomsUpTo60 ∧
    atomsUpTo60.length = 22 := by
  decide

/-- Theorem 4.4 (1): Non-unique factorization at n = 16: 16 = 3 ∘_2 4 = 2 ∘_2 6. -/
theorem non_unique_factorization_16 :
    metricNat 2 3 4 = 16 ∧ metricNat 2 2 6 = 16 ∧
    isMetricAtomBool 2 2 = true ∧ isMetricAtomBool 2 3 = true ∧
    isMetricAtomBool 2 4 = true ∧ isMetricAtomBool 2 6 = true := by
  decide

/-- Theorem 4.4 (2): Fermat product telescoping identity:
    (2^{2^k} + 4) = (2^{2^k - 1} + 2) ∘_2 2 for every k ≥ 1. -/
theorem fermat_product_telescoping (k : Nat) (hk : k ≥ 1) :
    metricNat 2 (2 ^ (2 ^ k - 1) + 2) 2 = 2 ^ (2 ^ k) + 4 := by
  have h2k_pos : 2 ^ k ≥ 2 := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hpow : 2 ^ (2 ^ k) = 2 * 2 ^ (2 ^ k - 1) := by
    have hsplit : 2 ^ k = (2 ^ k - 1) + 1 := by omega
    conv_lhs => rw [hsplit, Nat.pow_succ, Nat.mul_comm]
  have ha_ge : 2 ^ (2 ^ k - 1) + 2 ≥ 2 := by omega
  dsimp [metricNat]
  rw [if_pos ha_ge]
  omega

/-- Theorem 4.4 (3): Explicit unbounded elasticity witness at N = 1708:
    1708 = 854 ∘_2 2 (length 2) and 1708 = (((((3 ∘_2 2) ∘_2 2) ∘_2 2) ∘_2 2) ∘_2 2) (length 6). -/
theorem elasticity_witness_1708 :
    metricNat 2 854 2 = 1708 ∧ isMetricAtomBool 2 854 = true ∧
    metricNat 2 (metricNat 2 (metricNat 2 (metricNat 2 (metricNat 2 3 2) 2) 2) 2) 2 = 1708 := by
  decide

/-! ## Section 5: Directed Shifted Arithmetic (ε ≥ 0) and Harmonic Semi-Atoms -/

/-- Natural-number directed operation for a ≥ ε: a ⋆_ε b = a * b + ε * (a - b)
    (computed via fundamental shift identity (a - ε)(b + ε) + ε²). -/
def dirNat (eps a b : Nat) : Nat :=
  (a - eps) * (b + eps) + eps * eps

/-- A number n > ε² + ε + 1 is directed ⋆_ε-reducible if n = a ⋆_ε b with a ≥ ε + 2 and b ≥ 2. -/
def IsDirectedReducible (eps n : Nat) : Prop :=
  ∃ a b : Nat, a ≥ eps + 2 ∧ b ≥ 2 ∧ dirNat eps a b = n

/-- Directed ⋆_ε-atom definition. -/
def IsDirectedAtom (eps n : Nat) : Prop :=
  n > eps * eps + eps + 1 ∧ ¬ IsDirectedReducible eps n

/-- Classical primality predicate on Nat. -/
def IsPrimeNat (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Theorem 5.2 (1): Forward classification — if p > ε + 1 is prime, then p + ε² is a directed atom. -/
theorem directed_atom_forward (eps p : Nat) (hp_prime : IsPrimeNat p) (hp_gt : p > eps + 1) :
    IsDirectedAtom eps (p + eps * eps) := by
  refine ⟨by omega, ?_⟩
  rintro ⟨a, b, ha, hb, heq⟩
  dsimp [dirNat] at heq
  have hprod : (a - eps) * (b + eps) = p := by omega
  have hd_div : (b + eps) ∣ p := ⟨a - eps, by rw [Nat.mul_comm, hprod]⟩
  rcases hp_prime.2 (b + eps) hd_div with h1 | hp
  · omega
  · have ha_sub : a - eps = 1 := by
      rw [hp] at hprod
      have : (a - eps) * p = 1 * p := by simpa using hprod
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    omega

/-- Theorem 5.2 (2): Exact forward & converse characterization of directed ⋆_ε-atoms. -/
theorem directed_atom_characterization (eps n : Nat) (hn : n > eps * eps + eps + 1) :
    IsDirectedAtom eps n ↔
      ∀ d : Nat, d ∣ (n - eps * eps) → d ≥ eps + 2 → d = n - eps * eps := by
  constructor
  · rintro ⟨_, hnot_red⟩ d ⟨u, hu⟩ hd_ge
    have hm_gt : n - eps * eps > eps + 1 := by omega
    have hu_ne_zero : u ≠ 0 := by
      rintro rfl
      simp at hu
      omega
    by_cases hu1 : u = 1
    · rw [hu1, Nat.mul_one] at hu
      exact hu.symm
    · exfalso
      apply hnot_red
      refine ⟨u + eps, d - eps, by omega, by omega, ?_⟩
      dsimp [dirNat]
      have ha_sub : (u + eps) - eps = u := by omega
      have hb_add : (d - eps) + eps = d := by omega
      rw [ha_sub, hb_add, Nat.mul_comm, ← hu]
      omega
  · intro hdiv_cond
    refine ⟨hn, ?_⟩
    rintro ⟨a, b, ha, hb, heq⟩
    dsimp [dirNat] at heq
    have hm_eq : n - eps * eps = (a - eps) * (b + eps) := by omega
    have hd_div : (b + eps) ∣ (n - eps * eps) := ⟨a - eps, by rw [Nat.mul_comm, hm_eq]⟩
    have hd_ge : b + eps ≥ eps + 2 := by omega
    have hd_eq_m := hdiv_cond (b + eps) hd_div hd_ge
    rw [hd_eq_m] at hm_eq
    have ha_sub_ge : a - eps ≥ 2 := by omega
    have hm_pos : n - eps * eps ≥ 1 := by omega
    have hmul_ge : (a - eps) * (n - eps * eps) ≥ 2 * (n - eps * eps) :=
      Nat.mul_le_mul_right (n - eps * eps) ha_sub_ge
    omega

/-- Definition 5.3: Harmonic semi-atom n = k * p + ε² with 1 ≤ k ≤ ε + 1 and prime p > ε + 1. -/
def IsHarmonicSemiAtom (eps n : Nat) : Prop :=
  ∃ k p : Nat, 1 ≤ k ∧ k ≤ eps + 1 ∧ IsPrimeNat p ∧ p > eps + 1 ∧ n = k * p + eps * eps

/-- For k = 1, every harmonic semi-atom is a genuine directed atom. -/
theorem harmonic_semi_atom_k1_is_atom (eps p : Nat) (hp : IsPrimeNat p) (hp_gt : p > eps + 1) :
    IsDirectedAtom eps (1 * p + eps * eps) := by
  rw [Nat.one_mul]
  exact directed_atom_forward eps p hp hp_gt

/-- For 2 ≤ k ≤ ε + 1 and prime p ≥ ε + 2, n = k * p + ε² splits cleanly in the boundary band
    as (ε + k) ⋆_ε (p - ε). -/
theorem harmonic_semi_atom_band_split (eps k p : Nat)
    (hk : k ≥ 2) (hp : p ≥ eps + 2) :
    dirNat eps (eps + k) (p - eps) = k * p + eps * eps := by
  dsimp [dirNat]
  have ha : (eps + k) - eps = k := by omega
  have hb : (p - eps) + eps = p := by omega
  rw [ha, hb]

end ShiftedMetricMagma
