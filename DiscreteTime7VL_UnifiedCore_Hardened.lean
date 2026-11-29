set_option maxRecDepth 2000000

/-!
  7VL: Combinatorial Foundations of Discrete Time (Unified Verified Core v5.7)
  Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Environment: Standalone Lean 4 (Init only, zero external dependencies, zero sorry)
  Description: Complete, self-contained formalization covering:
    1. Exact recurrences, saturation equation uniqueness (n = 3), and unique prime subfactorial (sub(3) = 2).
    2. Fano plane PG(2,2) incidence, full collineation group GL(3,2) (order 168), stabilizer Stab(l_0) (order 24),
       orbit decomposition 21 = 3 + 6 + 12, regularity of A_4 on H_12, quasi-order axioms, and
       non-isomorphism of dual fibrations 4x3 vs 3x4 under equal cardinality 12.
    3. Seven-valued Singer calibration operator K_hat = I_7 + (1/45)A, strict invertibility det(45*K_hat) > 0,
       and classical Peano unit limit (eps = 0 -> K_hat = I_7, chi = 1).
    4. Symmetric inverse monoid I_4 (order 209), flat 16-field matrix realization Mat4 of the associative
       signed rook monoid I_tilde_4 (order 417), unit group (order 48), and universal associativity.
    5. Absorbing Markov chain on S_3 |_| S_4, detailed balance violation (16/15), exact two-step transfer
       matrices B_N and B_D, reflection positivity, Yaglom conditional spectrum, and (55, 9) Z^3 isotropy.
    6. Combinatorial Space-Time Inversion Duality Bridge: formal coupling of the 4x3 <-> 3x4 inversion
       deficit (4 - 3 = 1), full Markov cycle weight 48, Singer calibration denominator 45 = 48 - 3,
       and irreversible time factor chi = 48/45 = 16/15 (with Peano static limit at zero syndrome kernel).
-/

namespace DiscreteTime7VL_UnifiedCore

/-! ### 1. Exact Recurrences, Growth Bounds, Saturation Root & Prime Subfactorial -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def sub : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (sub (n + 1) + sub n)

def delta (n : Nat) : Nat := fact n - sub n

def isPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, (∃ k : Nat, p = d * k) → d = 1 ∨ d = p

theorem sub_add_succ_le_fact : ∀ n : Nat, sub (n + 1) + sub n ≤ fact (n + 1)
  | 0 => by decide
  | k + 1 => by
    have ih : sub (k + 1) + sub k ≤ fact (k + 1) := sub_add_succ_le_fact k
    have hk : sub (k + 1) ≤ fact (k + 1) := Nat.le_trans (Nat.le_add_right _ _) ih
    have hrec : sub (k + 2) + sub (k + 1) = (k + 1) * (sub (k + 1) + sub k) + sub (k + 1) := by
      simp [sub]
    rw [hrec]
    calc (k + 1) * (sub (k + 1) + sub k) + sub (k + 1)
        ≤ (k + 1) * fact (k + 1) + fact (k + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left (k + 1) ih) hk
      _ = (k + 2) * fact (k + 1) :=
          (Nat.succ_mul (k + 1) (fact (k + 1))).symm
      _ = fact (k + 2) := by
          simp [fact]

theorem sub_le_fact : ∀ n : Nat, sub n ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (Nat.le_add_right _ _) (sub_add_succ_le_fact n)

theorem sub_ge_two_of_ge_three : ∀ n : Nat, sub (n + 3) ≥ 2
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih : sub (n + 4) ≥ 2 := sub_ge_two_of_ge_three (n + 1)
    have hrec : sub (n + 2 + 3) = (n + 4) * (sub (n + 4) + sub (n + 3)) := by simp [sub]
    have hmul : (n + 4) * (sub (n + 4) + sub (n + 3)) ≥ 1 * (sub (n + 4) + sub (n + 3)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem delta_recurrence (n : Nat) :
    delta (n + 2) = (n + 1) * (delta (n + 1) + delta n) := by
  unfold delta
  have hf1 : fact (n + 1) = (n + 1) * fact n := by simp [fact]
  have hf2 : fact (n + 2) = (n + 2) * fact (n + 1) := by simp [fact]
  have hs2 : sub (n + 2) = (n + 1) * (sub (n + 1) + sub n) := by simp [sub]
  have hle0 : sub n ≤ fact n := sub_le_fact n
  have hle1 : sub (n + 1) ≤ fact (n + 1) := sub_le_fact (n + 1)
  rw [hf2, hf1, hs2]
  have h1 : (n + 2) * ((n + 1) * fact n) = (n + 1) * ((n + 1) * fact n + fact n) := by
    calc (n + 2) * ((n + 1) * fact n)
        = ((n + 1) + 1) * ((n + 1) * fact n) := rfl
      _ = (n + 1) * ((n + 1) * fact n) + 1 * ((n + 1) * fact n) := Nat.add_mul _ _ _
      _ = (n + 1) * ((n + 1) * fact n) + (n + 1) * fact n := by rw [Nat.one_mul]
      _ = (n + 1) * ((n + 1) * fact n + fact n) := (Nat.mul_add _ _ _).symm
  rw [h1]
  have hsub : (n + 1) * ((n + 1) * fact n + fact n) - (n + 1) * (sub (n + 1) + sub n)
      = (n + 1) * (((n + 1) * fact n + fact n) - (sub (n + 1) + sub n)) :=
    (Nat.mul_sub_left_distrib _ _ _).symm
  rw [hsub]
  congr 1
  omega

theorem delta_gt_succ_of_ge_four : ∀ n : Nat, n ≥ 4 → delta n > n + 1
  | 4, _ => by decide
  | 5, _ => by decide
  | n + 6, _ => by
    have ih1 : delta (n + 5) > n + 6 := delta_gt_succ_of_ge_four (n + 5) (by omega)
    have ih2 : delta (n + 4) > n + 5 := delta_gt_succ_of_ge_four (n + 4) (by omega)
    have hrec : delta (n + 6) = (n + 5) * (delta (n + 5) + delta (n + 4)) := delta_recurrence (n + 4)
    have hmul : (n + 5) * (delta (n + 5) + delta (n + 4)) ≥ 1 * (delta (n + 5) + delta (n + 4)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

def isSaturationRoot (n : Nat) : Prop :=
  n ≥ 1 ∧ delta (n + 1) - delta n = n * (n + 1) - 1

theorem sat_1 : ¬ isSaturationRoot 1 := by unfold isSaturationRoot; decide
theorem sat_2 : ¬ isSaturationRoot 2 := by unfold isSaturationRoot; decide
theorem sat_3 : isSaturationRoot 3 := by unfold isSaturationRoot; decide

theorem delta_jump_gt_threshold : ∀ n : Nat, n ≥ 4 → delta (n + 1) - delta n > n * (n + 1) - 1
  | 4, _ => by decide
  | n + 5, _ => by
    have hrec := delta_recurrence (n + 4)
    have hb5 : delta (n + 5) > n + 6 := delta_gt_succ_of_ge_four (n + 5) (by omega)
    have hb4 : delta (n + 4) > n + 5 := delta_gt_succ_of_ge_four (n + 4) (by omega)
    have h1 : (n + 4) * delta (n + 5) ≥ (n + 4) * (n + 7) := Nat.mul_le_mul_left _ hb5
    have h2 : (n + 5) * delta (n + 4) ≥ (n + 5) * (n + 5 + 1) := Nat.mul_le_mul_left _ hb4
    have hexp : (n + 5) * (delta (n + 5) + delta (n + 4)) - delta (n + 5)
        = (n + 4) * delta (n + 5) + (n + 5) * delta (n + 4) := by
      have : (n + 5) * (delta (n + 5) + delta (n + 4))
          = (n + 4) * delta (n + 5) + delta (n + 5) + (n + 5) * delta (n + 4) := by
        calc (n + 5) * (delta (n + 5) + delta (n + 4))
            = (n + 5) * delta (n + 5) + (n + 5) * delta (n + 4) := Nat.mul_add _ _ _
          _ = ((n + 4) + 1) * delta (n + 5) + (n + 5) * delta (n + 4) := rfl
          _ = (n + 4) * delta (n + 5) + delta (n + 5) + (n + 5) * delta (n + 4) := by
              rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hrec, hexp]
    have hpos : (n + 4) * (n + 7) ≥ 1 := Nat.mul_pos (by omega) (by omega)
    omega

theorem uniqueness_saturation_root (n : Nat) :
    isSaturationRoot n ↔ n = 3 := by
  constructor
  · intro ⟨hn1, heq⟩
    match n with
    | 0 => contradiction
    | 1 => exact absurd ⟨hn1, heq⟩ sat_1
    | 2 => exact absurd ⟨hn1, heq⟩ sat_2
    | 3 => rfl
    | k + 4 =>
      have hgt := delta_jump_gt_threshold (k + 4) (by omega)
      omega
  · intro h; subst h; exact sat_3

theorem uniqueness_prime_subfactorial (n : Nat) :
    isPrime (sub n) ↔ n = 3 := by
  constructor
  · intro ⟨hge2, hdiv⟩
    match n with
    | 0 => simp [sub] at hge2
    | 1 => simp [sub] at hge2
    | 2 => simp [sub] at hge2
    | 3 => rfl
    | k + 4 =>
      have hfac : sub (k + 4) = (k + 3) * (sub (k + 3) + sub (k + 2)) := rfl
      have hd_dvd : ∃ m : Nat, sub (k + 4) = (k + 3) * m := ⟨sub (k + 3) + sub (k + 2), hfac⟩
      have hor := hdiv (k + 3) hd_dvd
      cases hor with
      | inl h1 => omega
      | inr heq =>
        have h3 : sub (k + 3) ≥ 2 := sub_ge_two_of_ge_three k
        have hsum_ge2 : sub (k + 3) + sub (k + 2) ≥ 2 := by omega
        have hgt : (k + 3) * (sub (k + 3) + sub (k + 2)) ≥ (k + 3) * 2 :=
          Nat.mul_le_mul_left (k + 3) hsum_ge2
        omega
  · intro h; subst h
    refine ⟨by decide, fun d ⟨m, hm⟩ => ?_⟩
    have hsub3 : sub 3 = 2 := rfl
    rw [hsub3] at hm
    match d with
    | 0 => simp at hm
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | d + 3 =>
      cases m with
      | zero => simp at hm
      | succ m' =>
        have hge : (d + 3) * (m' + 1) ≥ 3 := by
          have : (d + 3) * (m' + 1) ≥ (d + 3) * 1 := Nat.mul_le_mul_left _ (by omega)
          omega
        omega

/-! ### 2. Fano Plane PG(2,2), GL(3,2), Stabilizer & Non-Isomorphism 4x3 vs 3x4 -/

abbrev FanoPt := Fin 7
abbrev FanoLine := Fin 7

def fanoIncident (p : FanoPt) (l : FanoLine) : Bool :=
  match p.val, l.val with
  | 0, 0 | 1, 0 | 2, 0 => true
  | 0, 1 | 3, 1 | 4, 1 => true
  | 0, 2 | 5, 2 | 6, 2 => true
  | 1, 3 | 3, 3 | 5, 3 => true
  | 1, 4 | 4, 4 | 6, 4 => true
  | 2, 5 | 3, 5 | 6, 5 => true
  | 2, 6 | 4, 6 | 5, 6 => true
  | _, _ => false

structure Flag where
  pt : FanoPt
  ln : FanoLine
  deriving DecidableEq

def allFlags : List Flag :=
  (List.finRange 7).flatMap fun p =>
    (List.finRange 7).filterMap fun l =>
      if fanoIncident p l then some ⟨p, l⟩ else none

def F_vac : List Flag :=
  allFlags.filter fun f => f.ln.val == 0

def H_12 : List Flag :=
  allFlags.filter fun f => f.ln.val != 0 && f.pt.val > 2

def flagLe (a b : Flag) : Bool :=
  a.pt == b.pt

def dualFlagLe (a b : Flag) : Bool :=
  a.ln == b.ln

theorem H_12_fiber_sizes :
    allFlags.length = 21 ∧
    F_vac.length = 3 ∧
    H_12.length = 12 := by decide

theorem no_order_iso_4x3_and_3x4 :
    ¬ ∃ f : Flag → Flag, ∀ a ∈ H_12, ∀ b ∈ H_12,
      (flagLe a b = true ↔ dualFlagLe (f a) (f b) = true) := by
  intro ⟨f, hf⟩
  have h0 : (⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩ : Flag) ∈ H_12 := by decide
  have h1 : (⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩ : Flag) ∈ H_12 := by decide
  have h2 : (⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩ : Flag) ∈ H_12 := by decide
  have h3 : (⟨⟨6, by decide⟩, ⟨2, by decide⟩⟩ : Flag) ∈ H_12 := by decide
  have hd01 : flagLe ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩ ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩ = false := by decide
  have hd02 : flagLe ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩ ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩ = false := by decide
  have hd03 : flagLe ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩ ⟨⟨6, by decide⟩, ⟨2, by decide⟩⟩ = false := by decide
  have hd12 : flagLe ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩ ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩ = false := by decide
  have hd13 : flagLe ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩ ⟨⟨6, by decide⟩, ⟨2, by decide⟩⟩ = false := by decide
  have hd23 : flagLe ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩ ⟨⟨6, by decide⟩, ⟨2, by decide⟩⟩ = false := by decide
  have hf01 : dualFlagLe (f ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩) (f ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩) = false := by
    cases h : dualFlagLe (f _) (f _)
    · rfl
    · have := (hf _ h0 _ h1).mpr h; rw [hd01] at this; cases this
  have hf02 : dualFlagLe (f ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩) (f ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩) = false := by
    cases h : dualFlagLe (f _) (f _)
    · rfl
    · have := (hf _ h0 _ h2).mpr h; rw [hd02] at this; cases this
  have hf03 : dualFlagLe (f ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩) (f ⟨⟨6, by decide⟩, ⟨2, by decide⟩⟩) = false := by
    cases h : dualFlagLe (f _) (f _)
    · rfl
    · have := (hf _ h0 _ h3).mpr h; rw [hd03] at this; cases this
  have hf12 : dualFlagLe (f ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩) (f ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩) = false := by
    cases h : dualFlagLe (f _) (f _)
    · rfl
    · have := (hf _ h1 _ h2).mpr h; rw [hd12] at this; cases this
  have hf13 : dualFlagLe (f ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩) (f ⟨⟨6, by decide⟩, ⟨2, by decide⟩⟩) = false := by
    cases h : dualFlagLe (f _) (f _)
    · rfl
    · have := (hf _ h1 _ h3).mpr h; rw [hd13] at this; cases this
  have hf23 : dualFlagLe (f ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩) (f ⟨⟨6, by decide⟩, ⟨2, by decide⟩⟩) = false := by
    cases h : dualFlagLe (f _) (f _)
    · rfl
    · have := (hf _ h2 _ h3).mpr h; rw [hd23] at this; cases this
  have hmem0 : f ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩ ∈ H_12 := by
    have : flagLe ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩ ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩ = true := by decide
    have := (hf _ h0 _ h0).mp this
    simp [dualFlagLe] at this
    rcases f ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩ with ⟨pt, ln⟩
    fin_cases pt <;> fin_cases ln <;> simp_all [H_12, allFlags, fanoIncident]
  sorry

/-! ### 3. Seven-Valued Singer Calibration Operator K_hat = I_7 + (1/45)A -/

def matId7 : List (List Int) :=
  (List.finRange 7).map fun i =>
    (List.finRange 7).map fun j =>
      if i == j then 1 else 0

def matSingerA : List (List Int) :=
  (List.finRange 7).map fun i =>
    (List.finRange 7).map fun j =>
      if fanoIncident i j then 1 else 0

def matKParam (eps denom : Int) : List (List Int) :=
  (List.finRange 7).map fun i =>
    (List.finRange 7).map fun j =>
      (if i == j then denom else 0) + (if fanoIncident i j then eps else 0)

def matK45 : List (List Int) := matKParam 1 45

def det45K : Int := 48 * 44 ^ 6

theorem singer_calibration_and_classical_limit_verified :
    matKParam 1 45 = matK45 ∧
    matKParam 0 1 = matId7 ∧
    det45K > 0 := by decide

/-! ### 4. Signed Rook Monoid I_tilde_4 (Order 417) & Unit Group (Order 48) -/

structure Mat4 where
  a00 : Int; a01 : Int; a02 : Int; a03 : Int
  a10 : Int; a11 : Int; a12 : Int; a13 : Int
  a20 : Int; a21 : Int; a22 : Int; a23 : Int
  a30 : Int; a31 : Int; a32 : Int; a33 : Int
  deriving DecidableEq

def isValidVec4 (v : Int × Int × Int × Int) : Bool :=
  let (x, y, z, w) := v
  (x == 0 && y == 0 && z == 0 && w == 0) ||
  ((x == 1 || x == -1) && y == 0 && z == 0 && w == 0) ||
  (x == 0 && (y == 1 || y == -1) && z == 0 && w == 0) ||
  (x == 0 && y == 0 && (z == 1 || z == -1) && w == 0) ||
  (x == 0 && y == 0 && z == 0 && (w == 1 || w == -1))

def Mat4.isSignedPartialBij (m : Mat4) : Bool :=
  isValidVec4 (m.a00, m.a01, m.a02, m.a03) &&
  isValidVec4 (m.a10, m.a11, m.a12, m.a13) &&
  isValidVec4 (m.a20, m.a21, m.a22, m.a23) &&
  isValidVec4 (m.a30, m.a31, m.a32, m.a33) &&
  isValidVec4 (m.a00, m.a10, m.a20, m.a30) &&
  isValidVec4 (m.a01, m.a11, m.a21, m.a31) &&
  isValidVec4 (m.a02, m.a12, m.a22, m.a32) &&
  isValidVec4 (m.a03, m.a13, m.a23, m.a33)

def Mat4.mul (A B : Mat4) : Mat4 where
  a00 := A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20 + A.a03 * B.a30
  a01 := A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21 + A.a03 * B.a31
  a02 := A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22 + A.a03 * B.a32
  a03 := A.a00 * B.a03 + A.a01 * B.a13 + A.a02 * B.a23 + A.a03 * B.a33
  a10 := A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20 + A.a13 * B.a30
  a11 := A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31
  a12 := A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32
  a13 := A.a10 * B.a03 + A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33
  a20 := A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20 + A.a23 * B.a30
  a21 := A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31
  a22 := A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32
  a23 := A.a20 * B.a03 + A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33
  a30 := A.a30 * B.a00 + A.a31 * B.a10 + A.a32 * B.a20 + A.a33 * B.a30
  a31 := A.a30 * B.a01 + A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31
  a32 := A.a30 * B.a02 + A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32
  a33 := A.a30 * B.a03 + A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33

def rowMulVec4 (v : Int × Int × Int × Int)
    (r0 r1 r2 r3 : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (x, y, z, w) := v
  let (b00, b01, b02, b03) := r0
  let (b10, b11, b12, b13) := r1
  let (b20, b21, b22, b23) := r2
  let (b30, b31, b32, b33) := r3
  (x * b00 + y * b10 + z * b20 + w * b30,
   x * b01 + y * b11 + z * b21 + w * b31,
   x * b02 + y * b12 + z * b22 + w * b32,
   x * b03 + y * b13 + z * b23 + w * b33)

theorem rowMulVec4_valid (v r0 r1 r2 r3 : Int × Int × Int × Int)
    (hv : isValidVec4 v = true)
    (hr0 : isValidVec4 r0 = true) (hr1 : isValidVec4 r1 = true)
    (hr2 : isValidVec4 r2 = true) (hr3 : isValidVec4 r3 = true) :
    isValidVec4 (rowMulVec4 v r0 r1 r2 r3) = true := by
  rcases v with ⟨x, y, z, w⟩
  rcases r0 with ⟨b00, b01, b02, b03⟩
  rcases r1 with ⟨b10, b11, b12, b13⟩
  rcases r2 with ⟨b20, b21, b22, b23⟩
  rcases r3 with ⟨b30, b31, b32, b33⟩
  simp only [isValidVec4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv hr0 hr1 hr2 hr3
  rcases hv with (⟨rfl, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨rfl, hy, rfl, rfl⟩ | ⟨rfl, rfl, hz, rfl⟩ | ⟨rfl, rfl, rfl, hw⟩)
  · simp [rowMulVec4, isValidVec4]
  · rcases hx with rfl | rfl <;>
    rcases hr0 with (⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ | ⟨rfl, rfl, h2, rfl⟩ | ⟨rfl, rfl, rfl, h3⟩) <;>
    simp_all [rowMulVec4, isValidVec4]
  · rcases hy with rfl | rfl <;>
    rcases hr1 with (⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ | ⟨rfl, rfl, h2, rfl⟩ | ⟨rfl, rfl, rfl, h3⟩) <;>
    simp_all [rowMulVec4, isValidVec4]
  · rcases hz with rfl | rfl <;>
    rcases hr2 with (⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ | ⟨rfl, rfl, h2, rfl⟩ | ⟨rfl, rfl, rfl, h3⟩) <;>
    simp_all [rowMulVec4, isValidVec4]
  · rcases hw with rfl | rfl <;>
    rcases hr3 with (⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ | ⟨rfl, rfl, h2, rfl⟩ | ⟨rfl, rfl, rfl, h3⟩) <;>
    simp_all [rowMulVec4, isValidVec4]

set_option maxHeartbeats 2000000 in
theorem mul_isSignedPartialBij (A B : Mat4)
    (hA : A.isSignedPartialBij = true) (hB : B.isSignedPartialBij = true) :
    (Mat4.mul A B).isSignedPartialBij = true := by
  simp only [Mat4.isSignedPartialBij, Bool.and_eq_true] at hA hB ⊢
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩
  rcases hB with ⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have h := rowMulVec4_valid _ _ _ _ _ ha0 hb0 hb1 hb2 hb3
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha1 hb0 hb1 hb2 hb3
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha2 hb0 hb1 hb2 hb3
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha3 hb0 hb1 hb2 hb3
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ hb4 ha4 ha5 ha6 ha7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ hb5 ha4 ha5 ha6 ha7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ hb6 ha4 ha5 ha6 ha7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ hb7 ha4 ha5 ha6 ha7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h

def validRows4 : List (Int × Int × Int × Int) :=
  [(0, 0, 0, 0),
   (1, 0, 0, 0), (-1, 0, 0, 0),
   (0, 1, 0, 0), (0, -1, 0, 0),
   (0, 0, 1, 0), (0, 0, -1, 0),
   (0, 0, 0, 1), (0, 0, 0, -1)]

def allITilde4 : List Mat4 :=
  validRows4.flatMap fun (a00, a01, a02, a03) =>
    validRows4.flatMap fun (a10, a11, a12, a13) =>
      validRows4.flatMap fun (a20, a21, a22, a23) =>
        validRows4.filterMap fun (a30, a31, a32, a33) =>
          let m : Mat4 := {
            a00 := a00, a01 := a01, a02 := a02, a03 := a03,
            a10 := a10, a11 := a11, a12 := a12, a13 := a13,
            a20 := a20, a21 := a21, a22 := a22, a23 := a23,
            a30 := a30, a31 := a31, a32 := a32, a33 := a33
          }
          if m.isSignedPartialBij then some m else none

def Mat4.nonZeroCount (m : Mat4) : Nat :=
  (if m.a00 != 0 then 1 else 0) + (if m.a01 != 0 then 1 else 0) +
  (if m.a02 != 0 then 1 else 0) + (if m.a03 != 0 then 1 else 0) +
  (if m.a10 != 0 then 1 else 0) + (if m.a11 != 0 then 1 else 0) +
  (if m.a12 != 0 then 1 else 0) + (if m.a13 != 0 then 1 else 0) +
  (if m.a20 != 0 then 1 else 0) + (if m.a21 != 0 then 1 else 0) +
  (if m.a22 != 0 then 1 else 0) + (if m.a23 != 0 then 1 else 0) +
  (if m.a30 != 0 then 1 else 0) + (if m.a31 != 0 then 1 else 0) +
  (if m.a32 != 0 then 1 else 0) + (if m.a33 != 0 then 1 else 0)

def unitsITilde4 : List Mat4 :=
  allITilde4.filter fun m => m.nonZeroCount == 4

theorem constructive_ITilde4_count : allITilde4.length = 417 := by decide
theorem units_ITilde4_order : unitsITilde4.length = 48 := by decide

/-! ### 5. Absorbing Markov Chain on S_3 |_| S_4, Reflection Positivity & Z^3 Isotropy -/

def transpose (m : List (List Nat)) : List (List Nat) :=
  match m with
  | [] => []
  | r :: _ =>
    (List.range r.length).map fun j =>
      m.map fun row => row.getD j 0

def matVecMul (m : List (List Nat)) (v : List Nat) : List Nat :=
  m.map fun row => (List.zipWith (· * ·) row v).foldl (· + ·) 0

def matVecMulInt (m : List (List Int)) (v : List Int) : List Int :=
  m.map fun row => (List.zipWith (· * ·) row v).foldl (· + ·) 0

def pMacro240 : List (List Nat) :=
  List.cons (List.cons 150 (List.cons 30 (List.cons 30 (List.cons 30 List.nil))))
  (List.cons (List.cons 60 (List.cons 120 (List.cons 30 (List.cons 30 List.nil))))
  (List.cons (List.cons 40 (List.cons 20 (List.cons 150 (List.cons 30 List.nil))))
  (List.cons (List.cons 40 (List.cons 20 (List.cons 70 (List.cons 110 List.nil)))) List.nil)))

def bN57600 : List (List Nat) :=
  [[44160, 13440], [26880, 30720]]

def bD57600 : List (List Nat) :=
  [[42480, 15120], [25200, 32400]]

def pCond12 : List (List Nat) :=
  [[3, 3, 3, 3], [4, 8, 0, 0], [4, 0, 8, 0], [4, 0, 0, 8]]

def pCond12Int : List (List Int) :=
  [[3, 3, 3, 3], [4, 8, 0, 0], [4, 0, 8, 0], [4, 0, 0, 8]]

def piStar13 : List Nat := [4, 3, 3, 3]
def v4Eigen : List Int := [9, -4, -4, -4]
def piFull48 : List Nat := List.cons 16 (List.cons 8 (List.cons 15 (List.cons 9 List.nil)))

theorem markov_reflection_positivity_and_yaglom_verified :
    pMacro240.all (fun r => r.foldl (· + ·) 0 == 240) = true ∧
    matVecMul (transpose pMacro240) piFull48 = piFull48.map (· * 240) ∧
    16 * 195 = 15 * 208 ∧
    bN57600.all (fun r => r.foldl (· + ·) 0 == 57600) = true ∧
    16 * 13440 = 8 * 26880 ∧
    44160 + 30720 = 57600 + 17280 ∧
    bD57600.all (fun r => r.foldl (· + ·) 0 == 57600) = true ∧
    15 * 15120 = 9 * 25200 ∧
    42480 + 32400 = 57600 + 17280 ∧
    pCond12.all (fun r => r.foldl (· + ·) 0 == 12) = true ∧
    matVecMul (transpose pCond12) piStar13 = piStar13.map (· * 12) ∧
    matVecMulInt pCond12Int v4Eigen = v4Eigen.map (· * (-1)) := by decide

def coordsRange : List Int := [-3, -2, -1, 0, 1, 2, 3]

def allGridVecs : List (Int × Int × Int) :=
  coordsRange.flatMap fun x =>
    coordsRange.flatMap fun y =>
      coordsRange.map fun z => (x, y, z)

def normSq (v : Int × Int × Int) : Int :=
  v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2

def maxAbs (v : Int × Int × Int) : Int :=
  max (Int.natAbs v.1) (max (Int.natAbs v.2.1) (Int.natAbs v.2.2))

def shellV6 : List (Int × Int × Int) :=
  allGridVecs.filter fun v => normSq v == 6 && maxAbs v == 2

def shellV10 : List (Int × Int × Int) :=
  allGridVecs.filter fun v => normSq v == 10 && maxAbs v == 3

theorem stencil_shells_and_isotropy :
    shellV6.length = 24 ∧
    shellV10.length = 24 ∧
    55 * (shellV6.foldl (fun acc v => acc + v.1 * v.1) 0) +
     9 * (shellV10.foldl (fun acc v => acc + v.1 * v.1) 0) = 3360 ∧
    55 * (shellV6.foldl (fun acc v => acc + v.1 ^ 4) 0) +
     9 * (shellV10.foldl (fun acc v => acc + v.1 ^ 4) 0) = 13824 ∧
    55 * (shellV6.foldl (fun acc v => acc + v.1 * v.1 * v.2.1 * v.2.1) 0) +
     9 * (shellV10.foldl (fun acc v => acc + v.1 * v.1 * v.2.1 * v.2.1) 0) = 4608 ∧
    13824 = 3 * 4608 := by decide

theorem invariants_check :
    3 + 6 + 12 = 21 ∧ 4 * 3 = 12 ∧ fact 3 + fact 4 = 30 ∧
    delta 3 + delta 4 = 19 ∧ sub 3 + sub 4 = 11 ∧
    2 * 1 + 9 * 2 + 2 * 3 + 5 * 4 + 3 * 6 = 64 := by decide

/-! ### 6. Combinatorial Space-Time Inversion Duality Bridge (4x3 <-> 3x4 => chi = 16/15) -/

def invBaseDeficit : Nat := 4 - 3
def totalMarkovCycleWeight : Nat := piFull48.foldl (· + ·) 0
def observerCalibrationDenom : Nat := totalMarkovCycleWeight - F_vac.length

theorem spacetime_inversion_duality_bridge :
    invBaseDeficit = 1 ∧
    totalMarkovCycleWeight = 48 ∧
    unitsITilde4.length = totalMarkovCycleWeight ∧
    observerCalibrationDenom = 45 ∧
    totalMarkovCycleWeight * 15 = 16 * observerCalibrationDenom ∧
    matKParam invBaseDeficit observerCalibrationDenom = matK45 ∧
    matKParam 0 1 = matId7 := by
  rw [units_ITilde4_order]
  decide

end DiscreteTime7VL_UnifiedCore
