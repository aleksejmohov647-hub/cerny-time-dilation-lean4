/-!
  DiscreteTime7VL_AssociatorAlgebra.lean (v2, исправленная редакция)
  7VL: Алгебраическая структура деформированной магмы (ℕ, ⊙_ε):
  1. Универсальный закон гибкости: (a ⊙_ε b) ⊙_ε a = a ⊙_ε (b ⊙_ε a) для всех a, b, ε ∈ ℕ.
  2. Зеркальная дуальность тройного произведения: (c ⊙_ε b) ⊙_ε a = a ⊙_ε (b ⊙_ε c).
  3. Обобщённое сдвиговое тождество для ВСЕХ ε ∈ ℕ: при a ≥ b и a ≥ ε
       a ⊙_ε b = (a - ε) * (b + ε) + ε * ε
     (при ε = 2 даёт (a ⊙_2 b) - 4 = (a - 2) * (b + 2); тождество верно во всём
      семействе ε и само по себе не выделяет ε = 2 — открытый вопрос уникальности).
  4. Точная замкнутая формула ассоциатора в регулярном конусе (b ⊙_2 c ≥ a ≥ b ≥ c, b ≥ 2):
       (a ⊙_2 b) ⊙_2 c + 2 * (b - c) = a ⊙_2 (b ⊙_2 c) + 2 * (a - b) * (2 * c + 3).
  5. Точный закон ассоциатора на кванте трения b = !3 = 2 (конус 2 ≤ a ≤ 4, c ≤ 2):
       (a ⊙_2 2) ⊙_2 c + 2 * (2 - c) = a ⊙_2 (2 ⊙_2 c) + 2 * (a - 2) * (2 * c + 3).
     Строгая ассоциативность на кванте выполняется только в вырожденной точке
     a = 2, c = 2. Контрпример к прежней формулировке теоремы 4:
     (a, c) = (3, 2): 28 ≠ 14; (a, c) = (4, 0): 24 ≠ 16.
  6. Точный дефект левой альтернативности в конусе a ⊙_2 c ≥ a ≥ c ≥ 2:
       a ⊙_2 (a ⊙_2 c) - (a ⊙_2 a) ⊙_2 c = 2 * (a - c).

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Редакция: ложная теорема «резонансной ассоциативности» заменена точной формулой
  ассоциатора на кванте; добавлено обобщённое сдвиговое тождество.
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL_AssociatorAlgebra

/-! ### 1. Базовые определения деформированного умножения -/

/-- Модуль разности |a - b| на натуральных числах -/
def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Симметричное деформированное умножение наблюдателя: a ⊙_ε b = a * b + ε * |a - b| -/
def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

/-! ### 2. Коммутативность, гибкость, зеркальная дуальность и сдвиговое тождество -/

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

/-- Теорема 2 (Зеркальная дуальность тройного произведения):
    Для ЛЮБЫХ a, b, c, ε ∈ ℕ перестановка крайних элементов меняет местами
    левую и правую расстановки скобок: (c ⊙_ε b) ⊙_ε a = a ⊙_ε (b ⊙_ε c). -/
theorem mulSym_triple_mirror (eps a b c : Nat) :
    mulSym eps (mulSym eps c b) a = mulSym eps a (mulSym eps b c) := by
  rw [mulSym_comm eps c b, mulSym_comm eps (mulSym eps b c) a]

private theorem absDiff_of_ge {a b : Nat} (hab : a ≥ b) : absDiff a b = a - b := by
  dsimp [absDiff]
  split
  · rfl
  · omega

/-- Теорема 3 (Обобщённое сдвиговое тождество, для ВСЕХ ε ∈ ℕ):
    При a ≥ b и a ≥ ε деформированное умножение сводится к обычному
    со сдвигом сомножителей на ε в противоположные стороны:
      a ⊙_ε b = (a - ε) * (b + ε) + ε * ε.
    При ε = 2 это даёт известный сдвиг (a ⊙_2 b) - 4 = (a - 2) * (b + 2).
    Замечание: тождество выполняется во всём семействе ε, поэтому само по себе
    оно не выделяет значение ε = 2 (вопрос уникальности ε требует более
    сильного структурного свойства, например существования порога
    единственности факторизации). -/
theorem mulSym_shift_ge {eps a b : Nat} (hab : a ≥ b) (hae : a ≥ eps) :
    mulSym eps a b = (a - eps) * (b + eps) + eps * eps := by
  dsimp [mulSym]
  rw [absDiff_of_ge hab]
  -- цель: a * b + eps * (a - b) = (a - eps) * (b + eps) + eps * eps
  have hL : eps * (a - b) = eps * a - eps * b := Nat.mul_sub_left_distrib eps a b
  rw [hL]
  simp only [Nat.mul_comm eps a]
  -- цель: a * b + (a * eps - eps * b) = (a - eps) * (b + eps) + eps * eps
  have hR : (a - eps) * (b + eps) + eps * eps = a * b + (a * eps - eps * b) := by
    have e1 : (a - eps) * (b + eps) = a * (b + eps) - eps * (b + eps) :=
      Nat.sub_mul a eps (b + eps)
    rw [e1, Nat.mul_add, Nat.mul_add]
    -- (a * b + a * eps) - (eps * b + eps * eps) + eps * eps = a * b + (a * eps - eps * b)
    have hge1 : eps * eps ≤ a * eps := Nat.mul_le_mul_right eps hae
    have hge2 : eps * b ≤ a * eps := by
      calc eps * b ≤ eps * a := Nat.mul_le_mul_left eps hab
        _ = a * eps := Nat.mul_comm eps a
    omega
  rw [hR]

/-! ### 3. Вспомогательные леммы раскрытия скобок при ε = !3 = 2 -/

private theorem mulSym2_of_ge {x y : Nat} (hxy : x ≥ y) :
    mulSym 2 x y = x * y + 2 * (x - y) := by
  dsimp [mulSym, absDiff]
  split
  · rfl
  · omega

private theorem mulSym2_of_lt {x y : Nat} (hxy : x < y) :
    mulSym 2 x y = x * y + 2 * (y - x) := by
  dsimp [mulSym, absDiff]
  split
  · omega
  · rfl

private theorem mulSym2_ge_left_of_ge {a b : Nat} (hb : b ≥ 2) (hab : a ≥ b) :
    mulSym 2 a b ≥ a := by
  rw [mulSym2_of_ge hab]
  have hmul : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
  omega

private theorem expand_rhs_prod (u d2 c k : Nat) :
    (2 + u + d2) * (2 * c + u * c + 2 * k) =
      4 * c + 4 * (u * c) + u * (u * c) + 2 * (d2 * c) + d2 * (u * c) +
      4 * k + 2 * (u * k) + 2 * (d2 * k) := by
  simp only [Nat.add_mul, Nat.mul_add]
  have hc2 : c * 2 = 2 * c := Nat.mul_comm c 2
  have huc2 : (u * c) * 2 = 2 * (u * c) := Nat.mul_comm (u * c) 2
  have hcu : c * u = u * c := Nat.mul_comm c u
  have huuc : u * (u * c) = (u * u) * c := (Nat.mul_assoc u u c).symm
  have hduc : d2 * (u * c) = (d2 * u) * c := (Nat.mul_assoc d2 u c).symm
  have hk2 : k * 2 = 2 * k := Nat.mul_comm k 2
  have huk2 : (u * k) * 2 = 2 * (u * k) := Nat.mul_comm (u * k) 2
  have hdk2 : (d2 * k) * 2 = 2 * (d2 * k) := Nat.mul_comm (d2 * k) 2
  have h2uc : 2 * (u * c) = (2 * u) * c := (Nat.mul_assoc 2 u c).symm
  have h2uk : 2 * (u * k) = (2 * u) * k := (Nat.mul_assoc 2 u k).symm
  have h2dc : 2 * (d2 * c) = (2 * d2) * c := (Nat.mul_assoc 2 d2 c).symm
  have h2dk : 2 * (d2 * k) = (2 * d2) * k := (Nat.mul_assoc 2 d2 k).symm
  try rw [hc2]
  try rw [huc2]
  try rw [hcu]
  try rw [huuc]
  try rw [hduc]
  try rw [hk2]
  try rw [huk2]
  try rw [hdk2]
  try rw [h2uc]
  try rw [h2uk]
  try rw [h2dc]
  try rw [h2dk]
  omega

private theorem lhs_canonical (u d2 c k : Nat) (_hbc : 2 + u = c + k) :
    mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c + 2 * c =
      4 * c + 4 * (u * c) + u * (u * c) + 4 * (d2 * c) + d2 * (u * c) +
      2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) := by
  have hab : 2 + u + d2 ≥ 2 + u := by omega
  have hb : 2 + u ≥ 2 := by omega
  have hge_c : 2 + u ≥ c := by omega
  have h_ab_ge_c : mulSym 2 (2 + u + d2) (2 + u) ≥ c :=
    Nat.le_trans hge_c (Nat.le_trans hab (mulSym2_ge_left_of_ge hb hab))
  rw [mulSym2_of_ge h_ab_ge_c, mulSym2_of_ge hab]
  have hsub : 2 + u + d2 - (2 + u) = d2 := by omega
  rw [hsub]
  have h_ab : (2 + u + d2) * (2 + u) + 2 * d2 =
      4 + 4 * u + u * u + 4 * d2 + d2 * u := by
    simp only [Nat.add_mul, Nat.mul_add]
    have hu2 : u * 2 = 2 * u := Nat.mul_comm u 2
    rw [hu2]
    omega
  rw [h_ab]
  have h_abc : (4 + 4 * u + u * u + 4 * d2 + d2 * u) * c =
      4 * c + 4 * (u * c) + u * (u * c) + 4 * (d2 * c) + d2 * (u * c) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [h_abc, Nat.mul_sub_left_distrib]
  omega

/-! ### 4. Главная теорема: замкнутая формула ассоциатора при ε = !3 = 2 -/

/-- Теорема 4 (Точная формула ассоциатора в регулярном конусе b ⊙_2 c ≥ a ≥ b ≥ c при ε = !3 = 2):
    Разрыв скобок выражается точным полиномиальным тождеством:
      (a ⊙_2 b) ⊙_2 c + 2 * (b - c) = a ⊙_2 (b ⊙_2 c) + 2 * (a - b) * (2 * c + 3). -/
theorem associator_closed_form_ordered (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : mulSym 2 b c ≥ a) :
    mulSym 2 (mulSym 2 a b) c + 2 * (b - c) =
      mulSym 2 a (mulSym 2 b c) + 2 * (a - b) * (2 * c + 3) := by
  have h_rhs_le : mulSym 2 a (mulSym 2 b c) + 2 * a =
      a * mulSym 2 b c + 2 * mulSym 2 b c := by
    have h1 : mulSym 2 a (mulSym 2 b c) =
        a * mulSym 2 b c + 2 * (mulSym 2 b c - a) := by
      by_cases heq : a = mulSym 2 b c
      · subst heq; rw [mulSym2_of_ge (Nat.le_refl _)]
      · have hlt : a < mulSym 2 b c := by omega
        rw [mulSym2_of_lt hlt]
    rw [h1, Nat.mul_sub_left_distrib]
    omega
  have ⟨u, hu⟩ : ∃ u, b = 2 + u := ⟨b - 2, by omega⟩
  subst hu
  have ⟨d2, hd2⟩ : ∃ d2, a = 2 + u + d2 := ⟨a - (2 + u), by omega⟩
  subst hd2
  have ⟨k, hck⟩ : ∃ k, 2 + u = c + k := ⟨2 + u - c, by omega⟩
  have hsub_bc : 2 + u - c = k := by omega
  have hsub_ab : 2 + u + d2 - (2 + u) = d2 := by omega
  have h_bc_val : mulSym 2 (2 + u) c = 2 * c + u * c + 2 * k := by
    rw [mulSym2_of_ge (by omega : 2 + u ≥ c), hsub_bc]
    simp only [Nat.add_mul]
  rw [hsub_bc, hsub_ab]
  suffices h_eq :
      (mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c + 2 * c) + 2 * k + 2 * (2 + u + d2) =
      (mulSym 2 (2 + u + d2) (mulSym 2 (2 + u) c) + 2 * (2 + u + d2)) +
      2 * d2 * (2 * c + 3) + 2 * c by
    omega
  rw [lhs_canonical u d2 c k hck, h_rhs_le, h_bc_val, expand_rhs_prod u d2 c k]
  have hu_ck : 2 * u + u * u = u * c + u * k := by
    calc 2 * u + u * u = u * 2 + u * u := by rw [Nat.mul_comm 2 u]
      _ = u * (2 + u) := (Nat.mul_add u 2 u).symm
      _ = u * (c + k) := by rw [hck]
      _ = u * c + u * k := Nat.mul_add u c k
  have hd2_ck : 2 * d2 + d2 * u = d2 * c + d2 * k := by
    calc 2 * d2 + d2 * u = d2 * 2 + d2 * u := by rw [Nat.mul_comm 2 d2]
      _ = d2 * (2 + u) := (Nat.mul_add d2 2 u).symm
      _ = d2 * (c + k) := by rw [hck]
      _ = d2 * c + d2 * k := Nat.mul_add d2 c k
  have h_target : 2 * d2 * (2 * c + 3) = 4 * (d2 * c) + 6 * d2 := by
    calc 2 * d2 * (2 * c + 3) = 2 * d2 * (2 * c) + 2 * d2 * 3 := Nat.mul_add _ _ _
      _ = 4 * (d2 * c) + 6 * d2 := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          omega
  have h_sum1 : 2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) =
      8 + 4 * u + 2 * (2 * u + u * u) + 4 * d2 + 2 * (2 * d2 + d2 * u) := by
    simp only [Nat.mul_add, Nat.mul_assoc]; omega
  rw [h_target, h_sum1, hu_ck, hd2_ck]
  simp only [Nat.mul_add]
  omega

/-! ### 5. Точный закон ассоциатора на кванте трения b = !3 = 2 -/

/-- Теорема 5 (Точный закон ассоциатора на кванте b = !3 = 2; исправленная редакция):
    На кванте b = 2 ассоциатор не обнуляется, а выражается замкнутой формулой:
      (a ⊙_2 2) ⊙_2 c + 2 * (2 - c) = a ⊙_2 (2 ⊙_2 c) + 2 * (a - 2) * (2 * c + 3),
    конус: 2 ≤ a ≤ 4, c ≤ 2 (поскольку 2 ⊙_2 c = 4 при c ≤ 2).
    Строгая ассоциативность (a ⊙_2 2) ⊙_2 c = a ⊙_2 (2 ⊙_2 c) выполняется только
    в вырожденной точке a = 2, c = 2. -/
theorem associator_at_quantum_two (a c : Nat)
    (ha : a ≥ 2) (hc : c ≤ 2) (hcon : a ≤ 4) :
    mulSym 2 (mulSym 2 a 2) c + 2 * (2 - c) =
      mulSym 2 a (mulSym 2 2 c) + 2 * (a - 2) * (2 * c + 3) := by
  have h4 : mulSym 2 2 c = 4 := by
    rw [mulSym2_of_ge hc]; omega
  have hcone : mulSym 2 2 c ≥ a := by omega
  exact associator_closed_form_ordered a 2 c ha (Nat.le_refl 2) hc hcone

/-- Теорема 5а (Вырожденная точка строгой ассоциативности на кванте):
    При a = 2, c = 2 скобки переставляются строго ассоциативно:
      (2 ⊙_2 2) ⊙_2 2 = 2 ⊙_2 (2 ⊙_2 2) = 12. -/
theorem associativity_at_quantum_two_degenerate :
    mulSym 2 (mulSym 2 2 2) 2 = 12 ∧ mulSym 2 2 (mulSym 2 2 2) = 12 := by
  decide

/-! ### 6. Точный дефект левой альтернативности -/

/-- Теорема 6 (Точный дефект левой альтернативности):
    В конусе a ⊙_2 c ≥ a ≥ c ≥ 2 левая альтернативность нарушается
    на величину ровно 2 * (a - c):
      a ⊙_2 (a ⊙_2 c) - (a ⊙_2 a) ⊙_2 c = 2 * (a - c). -/
theorem left_alternativity_defect (a c : Nat)
    (ha : a ≥ 2) (hac : a ≥ c) (hcone : mulSym 2 a c ≥ a) :
    mulSym 2 a (mulSym 2 a c) - mulSym 2 (mulSym 2 a a) c =
      2 * (a - c) := by
  have h := associator_closed_form_ordered a a c ha (Nat.le_refl a) hac hcone
  simp only [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h
  omega

end DiscreteTime7VL_AssociatorAlgebra
