/-!
  DiscreteTime7VL_DeformedPrimes_v2.lean
  7VL: Бесконечность неразложимых элементов (атомов), монотонность факторизации,
  парадоксы неассоциативности и порог обрушения единственности разложения
  в деформированной арифметике a ⊙_2 b = a * b + 2 * |a - b| (при ε = !3 = 2).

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

/-! ### 1. Фундаментальные тождества, парадоксы и монотонность операции ⊙_2 -/

/-- Коммутативность операции ⊙_2 -/
theorem defMul_comm (a b : Nat) : defMul a b = defMul b a := by
  dsimp [defMul]
  rw [Nat.mul_comm a b]
  split <;> split <;> omega

/-- Парадокс «анти-единицы»: 1 не является нейтральным элементом,
    а действует как оператор сдвига 1 ⊙_2 n = 3n - 2 для n ≥ 1 -/
theorem defMul_one_left {n : Nat} (hn : n ≥ 1) : defMul 1 n = 3 * n - 2 := by
  dsimp [defMul]
  split <;> omega

/-- Парадокс неассоциативности: порядок расстановки скобок меняет результат вдвое -/
theorem defMul_not_assoc :
    defMul (defMul 2 2) 3 = 14 ∧
    defMul 2 (defMul 2 3) = 28 ∧
    defMul (defMul 2 2) 3 ≠ defMul 2 (defMul 2 3) := by
  decide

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
    точная граница начинается именно с p ≥ 7). -/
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

/-! ### 3. Вычислимый критерий атомарности: корректность (soundness) и полнота (completeness) -/

def isAtomBool (m : Nat) : Bool :=
  if m < 2 then false
  else if m < 4 then true
  else if m == 4 then false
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
    split at h
    · contradiction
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
  split at h
  · contradiction
  · split at h
    · omega
    · split at h
      · contradiction
      · rename_i _ _ h_ne4
        rw [Bool.not_eq_true', List.any_eq_false] at h
        have hu_ge1 : u ≥ 1 := by
          by_cases hu0 : u = 0
          · subst hu0
            have hm4 : m = 4 := by
              have : 0 + 4 = m := by simpa [Nat.zero_mul] using h_eq
              exact this.symm
            subst hm4
            simp at h_ne4
          · omega
        have h_prod : u * (v + 4) = m - 4 := by omega
        have hu_lt : u < (m - 4) / 4 + 1 := by
          have hu4 : u * 4 ≤ m - 4 := by
            rw [← h_prod]
            exact Nat.mul_le_mul_left u (by omega)
          have hdiv : u ≤ (m - 4) / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr hu4
          exact Nat.lt_succ_of_le hdiv
        have h_inner := h u (List.mem_range.mpr hu_lt)
        apply h_inner
        rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        exact ⟨hu_ge1, ⟨v, List.mem_range.mpr (by omega), beq_iff_eq.mpr h_prod⟩⟩

/-- Полнота вычислимого критерия:
    Если `m` является ⊙_2-атомом, то `isAtomBool m` гарантированно возвращает `true`. -/
theorem isAtomBool_complete {m : Nat} (h : IsDeformedAtom m) : isAtomBool m = true := by
  rcases h with ⟨hm2, h_no_mul⟩
  dsimp [isAtomBool]
  split
  · omega
  · split
    · rfl
    · split
      · rename_i _ _ hm4
        have hm4_eq : m = 4 := beq_iff_eq.mp hm4
        exfalso
        apply h_no_mul 2 2 (by omega) (by omega)
        rw [hm4_eq]
        decide
      · rw [Bool.not_eq_true', List.any_eq_false]
        intro u _ h_cond
        rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h_cond
        rcases h_cond with ⟨_, v, hv_mem, h_beq⟩
        have hv_le_u : v ≤ u := by
          have := List.mem_range.mp hv_mem
          omega
        have h_prod : u * (v + 4) = m - 4 := beq_iff_eq.mp h_beq
        have h_def : defMul (u + 2) (v + 2) = m := by
          rw [defMul_shifted_ge hv_le_u]
          omega
        exact h_no_mul (u + 2) (v + 2) (by omega) (by omega) h_def

/-- Критерий эквивалентности `isAtomBool m = true ↔ IsDeformedAtom m` -/
theorem isAtomBool_iff (m : Nat) : isAtomBool m = true ↔ IsDeformedAtom m :=
  ⟨isAtomBool_sound, isAtomBool_complete⟩

/-! ### 4. Сертификат порога 16, «простого Гротендика» 57 и 48 атомов на [0..100] -/

theorem deformed_primes_certificate_up_to_100 :
    (defMul 2 5 = 16 ∧ defMul 4 4 = 16) ∧
    IsDeformedAtom 57 ∧
    (isAtomBool 11 = true ∧ isAtomBool 15 = true ∧ isAtomBool 17 = true ∧
     isAtomBool 21 = true ∧ isAtomBool 23 = true ∧ isAtomBool 27 = true ∧
     isAtomBool 33 = true ∧ isAtomBool 35 = true) ∧
    ((List.range 101).filter isAtomBool).length = 48 := by
  refine ⟨by decide, isAtomBool_sound (by decide), by decide, by decide⟩

end DiscreteTime7VL_DeformedPrimes_v2
