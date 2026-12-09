/-
  NegativeCouplingAndPhaseTransition.lean
  Часть I: Знаковая арифметика (Int), фазовый переход при ε = -1 и поглощающие лучи
-/

namespace ShiftedMagmaSigned

/-- Знаковая деформированная операция на целых числах:
    a ∘_ε b = a * b + ε * |a - b|. -/
def smulZ (eps a b : Int) : Int :=
  a * b + eps * Int.natAbs (a - b)

/-- Сдвиговое тождество со знаком для a ≥ b:
    (a ∘_ε b) - ε² = (a - ε) * (b + ε). -/
theorem signed_shifted_mul_identity (eps a b : Int) (hab : b ≤ a) :
    smulZ eps a b - eps * eps = (a - eps) * (b + eps) := by
  have hsub : 0 ≤ a - b := Int.sub_nonneg.mpr hab
  have habs : (Int.natAbs (a - b) : Int) = a - b := Int.natAbs_of_nonneg hsub
  unfold smulZ
  rw [habs]
  have e1 : (a - eps) * (b + eps) = a * b + eps * a - eps * b - eps * eps := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  have e2 : eps * (a - b) = eps * a - eps * b := Int.mul_sub eps a b
  omega

/-- Специализация для отрицательной связи ε = -δ при a ≥ b:
    (a ∘_{-δ} b) - δ² = (a + δ) * (b - δ). -/
theorem neg_coupling_shifted_identity (delta a b : Int) (hab : b ≤ a) :
    smulZ (-delta) a b - delta * delta = (a + delta) * (b - delta) := by
  have h := signed_shifted_mul_identity (-delta) a b hab
  have hsq : (-delta) * (-delta) = delta * delta := Int.neg_mul_neg delta delta
  have ha : a - (-delta) = a + delta := Int.sub_neg a delta
  have hb : b + (-delta) = b - delta := Int.add_neg_eq_sub b delta
  rw [hsq, ha, hb] at h
  exact h

/-- Коммутативность знаковой операции для любого ε : Int. -/
theorem smulZ_comm (eps a b : Int) : smulZ eps a b = smulZ eps b a := by
  unfold smulZ
  have hmul : a * b = b * a := Int.mul_comm a b
  have habs : Int.natAbs (a - b) = Int.natAbs (b - a) := by
    have hneg : b - a = -(a - b) := by omega
    rw [hneg, Int.natAbs_neg]
  rw [hmul, habs]

/-- При ε = -1 и a ≥ b ≥ 2 значение a ∘_{-1} b ≥ 4. -/
theorem neg_one_lower_bound (a b : Int) (hb : 2 ≤ b) (hab : b ≤ a) :
    4 ≤ smulZ (-1) a b := by
  have hsub : 0 ≤ a - b := Int.sub_nonneg.mpr hab
  have habs : (Int.natAbs (a - b) : Int) = a - b := Int.natAbs_of_nonneg hsub
  unfold smulZ
  rw [habs]
  have hfac : a * b + (-1) * (a - b) = (a + 1) * (b - 1) + 1 := by
    rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have hpos : 3 * 1 ≤ (a + 1) * (b - 1) :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  omega

/-- Универсальный генератор сдвига при ε = -1: a ∘_{-1} 2 = a + 2. -/
theorem neg_one_shift_two (a : Int) (ha : 2 ≤ a) :
    smulZ (-1) a 2 = a + 2 := by
  have habs : (Int.natAbs (a - 2) : Int) = a - 2 := Int.natAbs_of_nonneg (by omega)
  unfold smulZ
  rw [habs]
  omega

def IsCompositeZ (eps n : Int) : Prop :=
  ∃ a b : Int, 2 ≤ a ∧ 2 ≤ b ∧ smulZ eps a b = n

def IsAtomZ (eps n : Int) : Prop :=
  2 ≤ n ∧ ¬ IsCompositeZ eps n

/-- Любое n ≥ 4 является составным в (M, ∘_{-1}). -/
theorem neg_one_all_ge_four_composite (n : Int) (hn : 4 ≤ n) :
    IsCompositeZ (-1) n := by
  refine ⟨n - 2, 2, by omega, by omega, ?_⟩
  have h := neg_one_shift_two (n - 2) (by omega)
  omega

/-- Атомы режима ε = -1: только 2 и 3. -/
theorem neg_one_atom_iff (n : Int) :
    IsAtomZ (-1) n ↔ (n = 2 ∨ n = 3) := by
  constructor
  · rintro ⟨hn2, hnotcomp⟩
    by_cases h4 : 4 ≤ n
    · exact False.elim (hnotcomp (neg_one_all_ge_four_composite n h4))
    · omega
  · rintro (rfl | rfl)
    · refine ⟨by omega, ?_⟩
      rintro ⟨a, b, ha, hb, heq⟩
      by_cases hab : b ≤ a
      · have h4 := neg_one_lower_bound a b hb hab
        omega
      · have h4 := neg_one_lower_bound b a ha (by omega)
        rw [smulZ_comm] at heq
        omega
    · refine ⟨by omega, ?_⟩
      rintro ⟨a, b, ha, hb, heq⟩
      by_cases hab : b ≤ a
      · have h4 := neg_one_lower_bound a b hb hab
        omega
      · have h4 := neg_one_lower_bound b a ha (by omega)
        rw [smulZ_comm] at heq
        omega

/-- Поглощающий луч при ε = -2: a ∘_{-2} 2 = 4. -/
theorem neg_two_absorbing_ray (a : Int) (ha : 2 ≤ a) :
    smulZ (-2) a 2 = 4 := by
  have habs : (Int.natAbs (a - 2) : Int) = a - 2 := Int.natAbs_of_nonneg (by omega)
  unfold smulZ
  rw [habs]
  omega

/-- Бесконечная серия поглощающих лучей при отрицательной связи ε = -δ:
    для любого a ≥ δ выполнено a ∘_{-δ} δ = δ². -/
theorem neg_delta_absorbing_ray (delta a : Int) (ha : delta ≤ a) :
    smulZ (-delta) a delta = delta * delta := by
  have habs : (Int.natAbs (a - delta) : Int) = a - delta :=
    Int.natAbs_of_nonneg (Int.sub_nonneg.mpr ha)
  unfold smulZ
  rw [habs]
  have h1 : (-delta) * (a - delta) = -(delta * a) + delta * delta := by
    rw [Int.neg_mul, Int.mul_sub]
    omega
  have hcomm : a * delta = delta * a := Int.mul_comm a delta
  omega

/-- Потеря замкнутости M = ℤ_{≥ 2} при δ ≥ 3: a ∘_{-δ} 2 ≤ 1. -/
theorem neg_delta_escapes_carrier (delta a : Int) (hd : 3 ≤ delta) (ha : 3 ≤ a) :
    smulZ (-delta) a 2 ≤ 1 := by
  have habs : (Int.natAbs (a - 2) : Int) = a - 2 := Int.natAbs_of_nonneg (by omega)
  unfold smulZ
  rw [habs]
  have h1 : 1 * 1 ≤ (delta - 2) * (a - 2) :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hid : a * 2 + (-delta) * (a - 2) = 4 - (delta - 2) * (a - 2) := by
    rw [Int.neg_mul, Int.mul_sub, Int.sub_mul, Int.mul_sub]
    omega
  omega

theorem neg_four_annihilation : smulZ (-4) 4 2 = 0 := by decide

/-- Знаковый ассоциатор [a, b, c]_ε = (a ∘_ε b) ∘_ε c - a ∘_ε (b ∘_ε c). -/
def assocZ (eps a b c : Int) : Int :=
  smulZ eps (smulZ eps a b) c - smulZ eps a (smulZ eps b c)

theorem assocZ_diagonal_right (eps a b : Int) (hab : b ≤ a) :
    assocZ eps a b b =
      (a * b + eps * (a - b)) * b + eps * Int.natAbs (a * b + eps * (a - b) - b)
      - (a * (b * b) + eps * Int.natAbs (a - b * b)) := by
  unfold assocZ smulZ
  have habs1 : (Int.natAbs (a - b) : Int) = a - b := Int.natAbs_of_nonneg (by omega)
  have habs2 : Int.natAbs (b - b) = 0 := by simp
  rw [habs1, habs2]
  simp

theorem assocZ_square_resonance_nonneg (eps b : Int) (heps : 0 ≤ eps) (hb : 1 ≤ b) :
    assocZ eps (b * b) b b = 0 := by
  have hb2 : b ≤ b * b := by
    have h1 : 1 * b ≤ b * b := Int.mul_le_mul_of_nonneg_right hb (by omega)
    omega
  rw [assocZ_diagonal_right eps (b * b) b hb2]
  have habs0 : Int.natAbs (b * b - b * b) = 0 := by simp
  have hnonneg : 0 ≤ b * b * b + eps * (b * b - b) - b := by
    have h1 : b ≤ b * b * b := by
      have h2 : b * 1 ≤ b * b * b := by
        have h3 : 1 ≤ b * b := Int.mul_le_mul hb hb (by omega) (by omega)
        exact Int.mul_le_mul_of_nonneg_left h3 (by omega)
      omega
    have h2 : 0 ≤ eps * (b * b - b) := Int.mul_nonneg heps (by omega)
    omega
  have habs1 : (Int.natAbs (b * b * b + eps * (b * b - b) - b) : Int) =
      b * b * b + eps * (b * b - b) - b := Int.natAbs_of_nonneg hnonneg
  rw [habs0, habs1]
  simp
  rw [Int.add_mul, Int.mul_add]
  omega

theorem assocZ_neg_one_linear_defect (n : Int) (hn : 6 ≤ n) :
    assocZ (-1) n 4 2 = 2 * n - 12 := by
  unfold assocZ smulZ
  have h1 : (Int.natAbs (n - 4) : Int) = n - 4 := Int.natAbs_of_nonneg (by omega)
  have h2 : (Int.natAbs (4 - 2) : Int) = 2 := by decide
  rw [h1, h2]
  have h3 : (Int.natAbs (n * 4 + -1 * (n - 4) - 2) : Int) = 3 * n + 2 := by
    have heq : n * 4 + -1 * (n - 4) - 2 = 3 * n + 2 := by omega
    rw [heq]
    exact Int.natAbs_of_nonneg (by omega)
  have h4 : (Int.natAbs (n - (4 * 2 + -1 * 2)) : Int) = n - 6 := by
    have heq : n - (4 * 2 + -1 * 2) = n - 6 := by omega
    rw [heq]
    exact Int.natAbs_of_nonneg (by omega)
  rw [h3, h4]
  omega

theorem shifted_six_k_branches_eps2 (k : Int) :
    ((6 * k - 1) + 4 = 3 * (2 * k + 1)) ∧ ((6 * k + 1) + 4 = 6 * k + 5) := by
  constructor <;> omega

theorem grothendieck_57_six_k_branch :
    (57 : Int) = 3 * (2 * 9 + 1) ∧ (57 - 2 * 2 = 6 * 9 - 1) := by
  constructor <;> decide

end ShiftedMagmaSigned
