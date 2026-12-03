/-!
  DiscreteTime7VL_AssociatorAlgebra.lean
  7VL: Алгебраическая структура деформированной магмы (ℕ, ⊙_ε):
  1. Универсальный закон гибкости: (a ⊙_ε b) ⊙_ε a = a ⊙_ε (b ⊙_ε a) для всех a, b, ε ∈ ℕ.
  2. Зеркальная дуальность тройного произведения: (c ⊙_ε b) ⊙_ε a = a ⊙_ε (b ⊙_ε c).
  3. Точная замкнутая формула ассоциатора в регулярном конусе (b ⊙_2 c ≥ a ≥ b ≥ c, b ≥ 2):
       (a ⊙_2 b) ⊙_2 c - a ⊙_2 (b ⊙_2 c) = 2 * (a - c) * (b - 2).
  4. Теорема резонансной ассоциативности при b = !3 = 2 и точный дефект левой альтернативности.

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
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

/-! ### 2. Коммутативность, гибкость и зеркальная дуальность -/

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
  rw [hc2, huc2, hcu, huuc, hduc, hk2, huk2, hdk2, h2uc, h2uk, h2dc, h2dk]
  omega

private theorem lhs_canonical (u d2 c k : Nat) (hbc : 2 + u = c + k) :
    mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c =
      4 * c + 4 * (u * c) + u * (u * c) + 4 * (d2 * c) + d2 * (u * c) +
      2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) - 2 * c := by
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

/-- Теорема 3 (Точная формула ассоциатора в регулярном конусе b ⊙_2 c ≥ a ≥ b ≥ c при ε = !3 = 2):
    Разрыв скобок выражается точным билинейным полиномом:
      (a ⊙_2 b) ⊙_2 c - a ⊙_2 (b ⊙_2 c) = 2 * (a - c) * (b - 2). -/
theorem associator_closed_form_ordered (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : mulSym 2 b c ≥ a) :
    mulSym 2 (mulSym 2 a b) c - mulSym 2 a (mulSym 2 b c) =
      2 * (a - c) * (b - 2) := by
  have h_rhs_le : mulSym 2 a (mulSym 2 b c) =
      a * mulSym 2 b c + 2 * mulSym 2 b c - 2 * a := by
    have h1 : mulSym 2 a (mulSym 2 b c) =
        a * mulSym 2 b c + 2 * (mulSym 2 b c - a) := by
      by_cases heq : a = mulSym 2 b c
      · subst heq; rw [mulSym2_of_ge (Nat.le_refl _)]; omega
      · have hlt : a < mulSym 2 b c := by omega
        rw [mulSym2_of_lt hlt]
    rw [h1, Nat.mul_sub_left_distrib]
    omega
  have ⟨u, hu⟩ : ∃ u, b = 2 + u := ⟨b - 2, by omega⟩
  subst hu
  have ⟨d2, hd2⟩ : ∃ d2, a = 2 + u + d2 := ⟨a - (2 + u), by omega⟩
  subst hd2
  have ⟨k, hck⟩ : ∃ k, 2 + u = c + k := ⟨2 + u - c, by omega⟩
  have hsub_b2 : 2 + u - 2 = u := by omega
  have hsub_ac : 2 + u + d2 - c = k + d2 := by omega
  have h_bc_val : mulSym 2 (2 + u) c = 2 * c + u * c + 2 * k := by
    rw [mulSym2_of_ge (by omega : 2 + u ≥ c)]
    have hsub : 2 + u - c = k := by omega
    rw [hsub]
    simp only [Nat.add_mul]
  rw [hsub_b2, hsub_ac, lhs_canonical u d2 c k hck, h_rhs_le, h_bc_val]
  rw [h_bc_val] at hcone
  rw [expand_rhs_prod u d2 c k]
  have hu_ck : u * c + u * k = 2 * u + u * u := by
    calc u * c + u * k = u * (c + k) := (Nat.mul_add u c k).symm
      _ = u * (2 + u) := by rw [← hck]
      _ = u * 2 + u * u := Nat.mul_add u 2 u
      _ = 2 * u + u * u := by rw [Nat.mul_comm u 2]
  have hd2_ck : d2 * c + d2 * k = 2 * d2 + d2 * u := by
    calc d2 * c + d2 * k = d2 * (c + k) := (Nat.mul_add d2 c k).symm
      _ = d2 * (2 + u) := by rw [← hck]
      _ = d2 * 2 + d2 * u := Nat.mul_add d2 2 u
      _ = 2 * d2 + d2 * u := by rw [Nat.mul_comm d2 2]
  have h_target : 2 * (k + d2) * u = 2 * (u * k) + 2 * (d2 * u) := by
    calc 2 * (k + d2) * u = (2 * k + 2 * d2) * u := by rw [Nat.mul_add]
      _ = 2 * k * u + 2 * d2 * u := Nat.add_mul (2 * k) (2 * d2) u
      _ = 2 * (u * k) + 2 * (d2 * u) := by
          rw [Nat.mul_assoc 2 k u, Nat.mul_comm k u, Nat.mul_assoc 2 d2 u]
  rw [h_target]
  omega

/-- Теорема 4 (Резонансная ассоциативность на кванте трения b = !3 = 2):
    Если средний сомножитель равен 2, то для ЛЮБЫХ a ≥ 2 ≥ c
    скобки переставляются строго ассоциативно: (a ⊙_2 2) ⊙_2 c = a ⊙_2 (2 ⊙_2 c). -/
theorem associativity_at_quantum_two (a c : Nat) (ha : a ≥ 2) (hc : 2 ≥ c) :
    mulSym 2 (mulSym 2 a 2) c = mulSym 2 a (mulSym 2 2 c) := by
  have h2c : mulSym 2 2 c = 4 := by
    rw [mulSym2_of_ge hc]; omega
  have ha2 : mulSym 2 a 2 = 4 * a - 4 := by
    rw [mulSym2_of_ge ha]; omega
  rw [h2c, ha2]
  have hge_c : 4 * a - 4 ≥ c := by omega
  rw [mulSym2_of_ge hge_c]
  by_cases ha4 : a ≥ 4
  · rw [mulSym2_of_ge ha4]; omega
  · have hlt4 : a < 4 := by omega
    rw [mulSym2_of_lt hlt4]; omega

/-- Теорема 5 (Точный дефект левой альтернативности):
    В отличие от октонионов, левая альтернативность (a ⊙_2 a) ⊙_2 c = a ⊙_2 (a ⊙_2 c)
    нарушается при a ≥ c ≥ 1 (a ≥ 2) ровно на величину 2 * (a - c) * (a - 2). -/
theorem left_alternativity_defect (a c : Nat) (ha : a ≥ 2) (hc : c ≥ 1) (hac : a ≥ c) :
    mulSym 2 (mulSym 2 a a) c - mulSym 2 a (mulSym 2 a c) =
      2 * (a - c) * (a - 2) := by
  apply associator_closed_form_ordered a a c ha (Nat.le_refl a) hac
  rw [mulSym2_of_ge hac]
  have hmul : a * c ≥ a * 1 := Nat.mul_le_mul_left a hc
  omega

end DiscreteTime7VL_AssociatorAlgebra
