/-!
  DiscreteTime7VL_DeformedPrimes_v2.lean
  7VL: Бесконечность неразложимых элементов (атомов), монотонность факторизации
  и порог обрушения единственности разложения в деформированной арифметике
  a ⊙_2 b = a * b + 2 * |a - b| (при кванте трения ε = !3 = 2).

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL_DeformedPrimes_v2

/-- Деформированное умножение наблюдателя при ε = !3 = 2:
    a ⊙_2 b = a * b + 2 * |a - b| -/
def defMul (a b : Nat) : Nat :=
  a * b + 2 * (if a ≥ b then a - b else b - a)

/-- Предикат простого числа в стандартной арифметике N -/
def IsStdPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Элемент m ≥ 2 называется ⊙_2-атомом (неразложимым),
    если он не представим в виде a ⊙_2 b ни для каких a, b ≥ 2 -/
def IsDeformedAtom (m : Nat) : Prop :=
  m ≥ 2 ∧ ∀ a b : Nat, a ≥ 2 → b ≥ 2 → defMul a b ≠ m

/-! ### 1. Фундаментальные тождества и монотонность операции ⊙_2 -/

/-- Коммутативность операции ⊙_2 -/
theorem defMul_comm (a b : Nat) : defMul a b = defMul b a := by
  dsimp [defMul]
  rw [Nat.mul_comm a b]
  split <;> split <;> omega

/-- Базовое алгебраическое тождество для a ≥ b ≥ 2:
    (u + 2) ⊙_2 (v + 2) = u * (v + 4) + 4, где u = a - 2, v = b - 2 -/
theorem defMul_shifted_ge {u v : Nat} (huv : u ≥ v) :
    defMul (u + 2) (v + 2) = u * (v + 4) + 4 := by
  dsimp [defMul]
  have hmul : (u + 2) * (v + 2) = u * v + 2 * u + 2 * v + 4 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hrhs : u * (v + 4) = u * v + 4 * u := by
    simp only [Nat.mul_add]
    rw [Nat.mul_comm u 4]
  rw [hmul, hrhs]
  split <;> omega

/-- Строгая монотонность ⊙_2: для любых a, b ≥ 2 произведение строго больше
    каждого из сомножителей (гарантия обрыва любых цепей разложения). -/
theorem defMul_strictly_increasing {a b : Nat} (ha : a ≥ 2) (hb : b ≥ 2) :
    a < defMul a b ∧ b < defMul a b := by
  suffices h : ∀ x y : Nat, x ≥ 2 → y ≥ 2 → x ≥ y → x < defMul x y ∧ y < defMul x y by
    by_cases hab : a ≥ b
    · exact h a b ha hb hab
    · have hba : b ≥ a := Nat.le_of_not_ge hab
      have res := h b a hb ha hba
      rw [defMul_comm]
      exact ⟨res.2, res.1⟩
  intro x y hx hy hxy
  obtain ⟨u, rfl⟩ : ∃ u, x = u + 2 := ⟨x - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = v + 2 := ⟨y - 2, by omega⟩
  have huv : u ≥ v := by omega
  rw [defMul_shifted_ge huv]
  have huv_prod : u * (v + 4) ≥ 4 * u := by
    have h4 : v + 4 ≥ 4 := by omega
    have hm : u * 4 ≤ u * (v + 4) := Nat.mul_le_mul_left u h4
    rw [Nat.mul_comm u 4] at hm
    exact hm
  omega

/-! ### 2. Теорема о бесконечности ⊙_2-атомов (универсальный сдвиг p + 4 для p ≥ 7) -/

/-- Теорема 1 (Бесконечное семейство ⊙_2-атомов вида p + 4):
    Для ЛЮБОГО стандартного простого числа p ≥ 7 число m = p + 4 является
    неразложимым ⊙_2-атомом (при p = 5 имеем 5 + 4 = 9 = 3 ⊙_2 3, поэтому
    точная граница начинается именно с p ≥ 7).
    Поскольку простых чисел бесконечно много, множество ⊙_2-атомов бесконечно. -/
theorem shifted_prime_is_deformed_atom {p : Nat} (hp : IsStdPrime p) (hp7 : p ≥ 7) :
    IsDeformedAtom (p + 4) := by
  refine ⟨by omega, ?_⟩
  suffices hge : ∀ a b : Nat, a ≥ 2 → b ≥ 2 → a ≥ b → defMul a b ≠ p + 4 by
    intro a b ha hb
    by_cases hab : a ≥ b
    · exact hge a b ha hb hab
    · rw [defMul_comm]
      exact hge b a hb ha (Nat.le_of_not_ge hab)
  intro a b ha hb hab h_eq
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v + 2 := ⟨b - 2, by omega⟩
  have huv : u ≥ v := by omega
  rw [defMul_shifted_ge huv] at h_eq
  have hp_prod : u * (v + 4) = p := by omega
  have h_dvd : u ∣ p := ⟨v + 4, hp_prod.symm⟩
  rcases hp.2 u h_dvd with hu1 | hup
  · rw [hu1, Nat.one_mul] at hp_prod
    rw [hu1] at huv
    omega
  · rw [hup] at hp_prod
    have hp_pos : 0 < p := by omega
    have h4_lt : 1 < v + 4 := by omega
    have h_lt : p * 1 < p * (v + 4) := Nat.mul_lt_mul_of_pos_left h4_lt hp_pos
    rw [Nat.mul_one, hp_prod] at h_lt
    exact Nat.lt_irrefl p h_lt

/-! ### 3. Вычислимый критерий атомарности и его математическая корректность -/

def isAtomBool (m : Nat) : Bool :=
  if m < 2 then false
  else if m < 4 then true
  else
    let target := m - 4
    let us := List.range (target / 4 + 1)
    !(us.any fun u =>
        u ≥ 1 && (List.range (u + 1)).any fun v => u * (v + 4) == target)

/-- Теорема-мост (Корректность вычислимого критерия):
    Если `isAtomBool m = true`, то `m` строго удовлетворяет математическому
    определению `IsDeformedAtom m` для ВСЕХ a, b ≥ 2. -/
theorem isAtomBool_sound {m : Nat} (h : isAtomBool m = true) : IsDeformedAtom m := by
  have hm2 : m ≥ 2 := by
    dsimp [isAtomBool] at h
    by_cases h2 : m < 2
    · simp [h2] at h
    · omega
  refine ⟨hm2, ?_⟩
  suffices hge : ∀ a b : Nat, a ≥ 2 → b ≥ 2 → a ≥ b → defMul a b ≠ m by
    intro a b ha hb
    by_cases hab : a ≥ b
    · exact hge a b ha hb hab
    · rw [defMul_comm]
      exact hge b a hb ha (Nat.le_of_not_ge hab)
  intro a b ha hb hab h_eq
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v + 2 := ⟨b - 2, by omega⟩
  have huv : u ≥ v := by omega
  rw [defMul_shifted_ge huv] at h_eq
  dsimp [isAtomBool] at h
  by_cases hm4 : m < 4
  · omega
  · have h2 : ¬(m < 2) := by omega
    simp only [ite_eq_right, h2, hm4, not_false_eq_true] at h
    rw [Bool.not_eq_true', List.any_eq_false] at h
    have hu_ge1 : u ≥ 1 := by
      by_cases hu0 : u = 0
      · subst hu0
        simp at h_eq
        omega
      · omega
    have h_prod : u * (v + 4) = m - 4 := by omega
    have hu_lt : u < (m - 4) / 4 + 1 := by
      have hu4 : u * 4 ≤ m - 4 := by
        have hm_le : u * 4 ≤ u * (v + 4) := Nat.mul_le_mul_left u (by omega)
        omega
      have hdiv : u ≤ (m - 4) / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr hu4
      omega
    have h_inner := h u (List.mem_range.mpr hu_lt)
    rw [Bool.and_eq_false_iff, List.any_eq_false] at h_inner
    rcases h_inner with h_not_u | h_v
    · simp [hu_ge1] at h_not_u
    · have h_pair := h_v v (List.mem_range.mpr (by omega))
      simp [h_prod] at h_pair

/-- Теорема 2 (Сертификат порога 16, «простого Гротендика» 57 и 49 атомов на [0..100]):
    1. На m = 16 единственность разложения ломается: 2 ⊙_2 5 = 16 и 4 ⊙_2 4 = 16.
    2. Число 57 (составное 3 * 19 в N) является строгим ⊙_2-атомом (`IsDeformedAtom 57`).
    3. На отрезке [0..100] существует ровно 49 неразложимых ⊙_2-атомов. -/
theorem deformed_primes_certificate_up_to_100 :
    (defMul 2 5 = 16 ∧ defMul 4 4 = 16) ∧
    IsDeformedAtom 57 ∧
    (isAtomBool 11 = true ∧ isAtomBool 15 = true ∧ isAtomBool 17 = true ∧
     isAtomBool 21 = true ∧ isAtomBool 23 = true ∧ isAtomBool 27 = true ∧
     isAtomBool 33 = true ∧ isAtomBool 35 = true) ∧
    ((List.range 101).filter isAtomBool).length = 49 := by
  refine ⟨by decide, isAtomBool_sound (by decide), by decide, by decide⟩

end DiscreteTime7VL_DeformedPrimes_v2
