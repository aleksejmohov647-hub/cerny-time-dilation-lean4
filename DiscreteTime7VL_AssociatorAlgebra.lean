/-!
  DiscreteTime7VL_AssociatorAlgebra.lean
  7VL: Алгебраическая структура деформированной магмы (ℕ, ⊙_ε):
  1. Универсальный закон гибкости: (a ⊙_ε b) ⊙_ε a = a ⊙_ε (b ⊙_ε a) для всех a, b, ε ∈ ℕ.
  2. Антисимметрия ассоциатора по краям: Assoc_ε(c, b, a) = -Assoc_ε(a, b, c).
  3. Точная замкнутая формула ассоциатора в упорядоченном конусе (a ≥ b ≥ c) при ε = !3 = 2:
       (a ⊙_2 b) ⊙_2 c - a ⊙_2 (b ⊙_2 c) = 2 * (a - c) * (b - 2).
  4. Теорема резонансной ассоциативности при b = !3 = 2 и нарушение альтернативности.

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL_AssociatorAlgebra

/-! ### 1. Базовые определения деформированного умножения и ассоциатора -/

/-- Модуль разности |a - b| на натуральных числах -/
def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Симметричное деформированное умножение наблюдателя: a ⊙_ε b = a * b + ε * |a - b| -/
def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

/-- Ассоциатор в целых числах Z: Assoc_ε(a, b, c) = (a ⊙_ε b) ⊙_ε c - a ⊙_ε (b ⊙_ε c) -/
def associatorZ (eps a b c : Nat) : Int :=
  (mulSym eps (mulSym eps a b) c : Int) - (mulSym eps a (mulSym eps b c) : Int)

/-! ### 2. Коммутативность и универсальный закон гибкости (Flexibility Identity) -/

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp [absDiff]
  split <;> split <;> omega

/-- Коммутативность деформированного умножения для любого параметра ε ∈ ℕ -/
theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  dsimp [mulSym]
  rw [Nat.mul_comm a b, absDiff_comm a b]

/-- Теорема 1 (Универсальный закон гибкости):
    Для ЛЮБЫХ a, b, ε ∈ ℕ магма (ℕ, ⊙_ε) является гибкой алгеброй:
      (a ⊙_ε b) ⊙_ε a = a ⊙_ε (b ⊙_ε a). -/
theorem mulSym_flexible (eps a b : Nat) :
    mulSym eps (mulSym eps a b) a = mulSym eps a (mulSym eps b a) := by
  rw [mulSym_comm eps b a, mulSym_comm eps (mulSym eps a b) a]

/-- Теорема 2 (Антисимметрия ассоциатора по крайним аргументам):
    Для ЛЮБЫХ a, b, c, ε ∈ ℕ перестановка крайних элементов меняет знак ассоциатора:
      Assoc_ε(c, b, a) = -Assoc_ε(a, b, c). -/
theorem associatorZ_edge_antisymm (eps a b c : Nat) :
    associatorZ eps c b a = -associatorZ eps a b c := by
  dsimp [associatorZ]
  have h1 : mulSym eps (mulSym eps c b) a = mulSym eps a (mulSym eps b c) := by
    rw [mulSym_comm eps c b, mulSym_comm eps (mulSym eps b c) a]
  have h2 : mulSym eps c (mulSym eps b a) = mulSym eps (mulSym eps a b) c := by
    rw [mulSym_comm eps b a, mulSym_comm eps c (mulSym eps a b)]
  rw [h1, h2]
  omega

/-- Следствие: диагональный ассоциатор тождественно равен нулю для всех a, b, ε ∈ ℕ -/
theorem associatorZ_diag_zero (eps a b : Nat) :
    associatorZ eps a b a = 0 := by
  dsimp [associatorZ]
  rw [mulSym_flexible]
  omega

/-! ### 3. Вспомогательные леммы монотонности при ε = !3 = 2 -/

private theorem mulSym2_ge_left_of_ge {a b : Nat} (hb : b ≥ 2) (hab : a ≥ b) :
    mulSym 2 a b ≥ a := by
  dsimp [mulSym, absDiff]
  split
  · have hmul : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
    omega
  · omega

private theorem mulSym2_ge_right_of_ge {b c : Nat} (hb : b ≥ 2) (hbc : b ≥ c) :
    mulSym 2 b c ≥ b := by
  by_cases hc2 : c ≥ 2
  · dsimp [mulSym, absDiff]
    split
    · have hmul : b * c ≥ b * 2 := Nat.mul_le_mul_left b hc2
      omega
    · omega
  · dsimp [mulSym, absDiff]
    split
    · omega
    · omega

/-! ### 4. Главная теорема: замкнутая формула ассоциатора при ε = !3 = 2 -/

/-- Теорема 3 (Точная формула ассоциатора в упорядоченном конусе a ≥ b ≥ c при ε = !3 = 2):
    Для любых a ≥ b ≥ c (при b ≥ 2) разрыв скобок выражается точным полиномом:
      (a ⊙_2 b) ⊙_2 c - a ⊙_2 (b ⊙_2 c) = 2 * (a - c) * (b - 2). -/
theorem associator_closed_form_ordered (a b c : Nat) (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) :
    mulSym 2 (mulSym 2 a b) c - mulSym 2 a (mulSym 2 b c) =
      2 * (a - c) * (b - 2) := by
  have h_ab_ge_a : mulSym 2 a b ≥ a := mulSym2_ge_left_of_ge hb hab
  have h_ab_ge_c : mulSym 2 a b ≥ c := Nat.le_trans hbc (Nat.le_trans hab h_ab_ge_a)
  have h_bc_ge_b : mulSym 2 b c ≥ b := mulSym2_ge_right_of_ge hb hbc
  have h_ab_val : mulSym 2 a b = a * b + 2 * (a - b) := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_bc_val : mulSym 2 b c = b * c + 2 * (b - c) := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_lhs : mulSym 2 (mulSym 2 a b) c =
      (a * b + 2 * (a - b)) * c + 2 * (a * b + 2 * (a - b) - c) := by
    dsimp [mulSym, absDiff]
    split
    · rw [h_ab_val]
    · omega
  have h_rhs : mulSym 2 a (mulSym 2 b c) =
      a * (b * c + 2 * (b - c)) + 2 * absDiff a (b * c + 2 * (b - c)) := by
    dsimp [mulSym]
    rw [h_bc_val]
  -- Переходим к сдвинутым координатам c, b = c + d1, a = c + d1 + d2 и b = 2 + u
  obtain ⟨u, rfl⟩ : ∃ u, b = 2 + u := ⟨b - 2, by omega⟩
  obtain ⟨d1, hd1⟩ : ∃ d1, 2 + u = c + d1 := ⟨2 + u - c, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d2, a = 2 + u + d2 := ⟨a - (2 + u), by omega⟩
  rw [h_lhs, h_rhs]
  dsimp [absDiff]
  split
  · rename_i hge
    have hsub_ab : 2 + u + d2 - (2 + u) = d2 := by omega
    have hsub_bc : 2 + u - c = d1 := by omega
    have hsub_ac : 2 + u + d2 - c = d1 + d2 := by omega
    have hsub_b2 : 2 + u - 2 = u := by omega
    rw [hsub_ab, hsub_bc, hsub_ac, hsub_b2]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  · rename_i hlt
    have hsub_ab : 2 + u + d2 - (2 + u) = d2 := by omega
    have hsub_bc : 2 + u - c = d1 := by omega
    have hsub_ac : 2 + u + d2 - c = d1 + d2 := by omega
    have hsub_b2 : 2 + u - 2 = u := by omega
    rw [hsub_ab, hsub_bc, hsub_ac, hsub_b2]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega

/-- Теорема 4 (Резонансная ассоциативность на кванте трения b = !3 = 2):
    Если средний сомножитель равен 2, то для ЛЮБЫХ a ≥ 2 ≥ c
    скобки переставляются строго ассоциативно: (a ⊙_2 2) ⊙_2 c = a ⊙_2 (2 ⊙_2 c). -/
theorem associativity_at_quantum_two (a c : Nat) (ha : a ≥ 2) (hc : 2 ≥ c) :
    mulSym 2 (mulSym 2 a 2) c = mulSym 2 a (mulSym 2 2 c) := by
  have h := associator_closed_form_ordered a 2 c (by decide) ha hc
  have hzero : 2 * (a - c) * (2 - 2) = 0 := by decide
  rw [hzero] at h
  have hle : mulSym 2 a (mulSym 2 2 c) ≤ mulSym 2 (mulSym 2 a 2) c := by
    have h1 : mulSym 2 2 c = 4 := by
      dsimp [mulSym, absDiff]
      split <;> omega
    have h2 : mulSym 2 a 2 = 4 * a - 4 := by
      dsimp [mulSym, absDiff]
      split <;> omega
    rw [h1, h2]
    dsimp [mulSym, absDiff]
    split <;> split <;> omega
  omega

/-- Теорема 5 (Точный дефект левой альтернативности):
    В отличие от октонионов, левая альтернативность (a ⊙_2 a) ⊙_2 c = a ⊙_2 (a ⊙_2 c)
    нарушается при a ≥ c (a ≥ 2) ровно на величину 2 * (a - c) * (a - 2). -/
theorem left_alternativity_defect (a c : Nat) (ha : a ≥ 2) (hac : a ≥ c) :
    mulSym 2 (mulSym 2 a a) c - mulSym 2 a (mulSym 2 a c) =
      2 * (a - c) * (a - 2) :=
  associator_closed_form_ordered a a c ha (Nat.le_refl a) hac

end DiscreteTime7VL_AssociatorAlgebra
