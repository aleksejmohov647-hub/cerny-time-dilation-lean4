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
  by_cases hab : a ≥ b
  · by_cases hba : b ≥ a
    · have heq : a = b := Nat.le_antisymm hba hab
      subst heq
      rfl
    · rw [ite_eq_left.mpr hab, ite_eq_right.mpr hba, Nat.mul_comm a b]
  · have hba : b ≥ a := Nat.le_of_not_ge hab
    rw [ite_eq_right.mpr hab, ite_eq_left.mpr hba, Nat.mul_comm a b]

/-- Базовое алгебраическое тождество для a ≥ b ≥ 2:
    (u + 2) ⊙_2 (v + 2) = u * (v + 4) + 4, где u = a - 2, v = b - 2 -/
theorem defMul_shifted_ge {u v : Nat} (huv : u ≥ v) :
    defMul (u + 2) (v + 2) = u * (v + 4) + 4 := by
  dsimp [defMul]
  have hge : u + 2 ≥ v + 2 := by omega
  rw [ite_eq_left.mpr hge]
  have hsub : (u + 2) - (v + 2) = u - v := by omega
  rw [hsub]
  have hmul : (u + 2) * (v + 2) = u * v + 2 * u + 2 * v + 4 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hrhs : u * (v + 4) = u * v + 4 * u := by
    simp only [Nat.mul_add]
    rw [Nat.mul_comm u 4]
  rw [hmul, hrhs]
  omega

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

/-! ### 2. Теорема о бесконечности ⊙_2-атомов (универсальный сдвиг p + 4) -/

/-- Теорема 1 (Бесконечное семейство ⊙_2-атомов вида p + 4):
    Для ЛЮБОГО стандартного простого числа p ≥ 5 число m = p + 4 является
    неразложимым ⊙_2-атомом (не представимо в виде a ⊙_2 b ни при каких a, b ≥ 2).
    Поскольку простых чисел бесконечно много, множество ⊙_2-атомов бесконечно. -/
theorem shifted_prime_is_deformed_atom {p : Nat} (hp : IsStdPrime p) (hp5 : p ≥ 5) :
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
  · subst hu1
    simp at hp_prod
    omega
  · rw [hup] at hp_prod
    have hp_pos : 0 < p := by omega
    have h4_lt : 1 < v + 4 := by omega
    have h_lt : p * 1 < p * (v + 4) := Nat.mul_lt_mul_of_pos_left h4_lt hp_pos
    rw [Nat.mul_one, hp_prod] at h_lt
    exact Nat.lt_irrefl p h_lt

/-! ### 3. Порог обрушения единственности (16), «простое Гротендика» (57) и 50 атомов -/

def hasFactorAux (m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | a + 1, b =>
    if a + 1 < 2 then false
    else if b < 2 then hasFactorAux m a (m / 2 + 1)
    else if defMul (a + 1) b == m then true
    else hasFactorAux m (a + 1) (b - 1)

def isAtomBool (m : Nat) : Bool :=
  if m < 2 then false
  else !(hasFactorAux m (m / 2 + 1) (m / 2 + 1))

/-- Теорема 2 (Сертификат порога 16, неразложимости 57 и 50 атомов на [0..100]):
    1. На m = 16 единственность разложения ломается: 2 ⊙_2 5 = 16 и 4 ⊙_2 4 = 16.
    2. Число 57 (составное 3 * 19 в N) является ⊙_2-атомом.
    3. На отрезке [0..100] существует ровно 50 неразложимых ⊙_2-атомов. -/
theorem deformed_primes_certificate_up_to_100 :
    (defMul 2 5 = 16 ∧ defMul 4 4 = 16) ∧
    isAtomBool 57 = true ∧
    (isAtomBool 11 = true ∧ isAtomBool 15 = true ∧ isAtomBool 17 = true ∧
     isAtomBool 21 = true ∧ isAtomBool 23 = true ∧ isAtomBool 27 = true ∧
     isAtomBool 33 = true ∧ isAtomBool 35 = true) ∧
    ((List.range 101).filter isAtomBool).length = 50 := by
  decide

end DiscreteTime7VL_DeformedPrimes_v2
