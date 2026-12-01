/-!
  DiscreteTime7VL_DeformedPrimes_v4.lean
  7VL: Бесконечность неразложимых элементов (атомов), монотонность факторизации,
  мост вычислительной рефлексии, минимальность порога 16 и существование
  факторизации в деформированной арифметике a ⊙_2 b = a * b + 2 * |a - b|.

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL_DeformedPrimes_v4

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

theorem defMul_comm (a b : Nat) : defMul a b = defMul b a := by
  dsimp [defMul]
  rw [Nat.mul_comm a b]
  split <;> split <;> omega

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

theorem defMul_ge_two_mul {a b : Nat} (ha : a ≥ 2) (hb : b ≥ 2) :
    2 * a ≤ defMul a b ∧ 2 * b ≤ defMul a b := by
  have h1 : 2 * a ≤ a * b := by
    rw [Nat.mul_comm 2 a]
    exact Nat.mul_le_mul_left a hb
  have h2 : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha
  dsimp [defMul]
  omega

/-! ### 2. Теорема о бесконечности ⊙_2-атомов (универсальный сдвиг p + 4) -/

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
  · subst u
    rw [Nat.one_mul] at hp_prod
    omega
  · subst u
    have hp_pos : 0 < p := by omega
    have h4_lt : 1 < v + 4 := by omega
    have h_lt : p * 1 < p * (v + 4) := Nat.mul_lt_mul_of_pos_left h4_lt hp_pos
    rw [Nat.mul_one, hp_prod] at h_lt
    exact Nat.lt_irrefl p h_lt

/-! ### 3. Мост вычислительной рефлексии (isAtomBool ↔ IsDeformedAtom) -/

def checkB (m a : Nat) : Nat → Bool
  | 0 => false
  | b + 1 =>
    if b + 1 < 2 then false
    else if defMul a (b + 1) == m then true
    else checkB m a b

def checkA (m limitB : Nat) : Nat → Bool
  | 0 => false
  | a + 1 =>
    if a + 1 < 2 then false
    else if checkB m (a + 1) limitB then true
    else checkA m limitB a

def isAtomBool (m : Nat) : Bool :=
  if m < 2 then false
  else
    let lim := m / 2 + 1
    !(checkA m lim lim)

theorem checkB_eq_true_iff (m a limitB : Nat) :
    checkB m a limitB = true ↔ ∃ b, 2 ≤ b ∧ b ≤ limitB ∧ defMul a b = m := by
  induction limitB with
  | zero => simp [checkB]
  | succ k ih =>
    dsimp [checkB]
    split
    · constructor
      · intro h; contradiction
      · rintro ⟨b, _, _, _⟩; omega
    · split
      · next heq =>
        have hdm : defMul a (k + 1) = m := eq_of_beq heq
        constructor
        · intro _; exact ⟨k + 1, by omega, by omega, hdm⟩
        · intro _; rfl
      · next hneq =>
        have hdm : defMul a (k + 1) ≠ m := fun h => hneq (beq_iff_eq.mpr h)
        rw [ih]
        constructor
        · rintro ⟨b, hb2, hbk, hm⟩
          exact ⟨b, hb2, by omega, hm⟩
        · rintro ⟨b, hb2, hbk, hm⟩
          by_cases hbk1 : b = k + 1
          · subst hbk1; exact absurd hm hdm
          · exact ⟨b, hb2, by omega, hm⟩

theorem checkA_eq_true_iff (m limitB limitA : Nat) :
    checkA m limitB limitA = true ↔
      ∃ a b, 2 ≤ a ∧ a ≤ limitA ∧ 2 ≤ b ∧ b ≤ limitB ∧ defMul a b = m := by
  induction limitA with
  | zero => simp [checkA]
  | succ k ih =>
    dsimp [checkA]
    split
    · constructor
      · intro h; contradiction
      · rintro ⟨a, b, _, _, _, _, _⟩; omega
    · split
      · next hcb =>
        rw [checkB_eq_true_iff] at hcb
        rcases hcb with ⟨b, hb2, hbl, hdm⟩
        constructor
        · intro _; exact ⟨k + 1, b, by omega, by omega, hb2, hbl, hdm⟩
        · intro _; rfl
      · next hncb =>
        rw [ih]
        constructor
        · rintro ⟨a, b, ha2, hak, hb2, hbl, hdm⟩
          exact ⟨a, b, ha2, by omega, hb2, hbl, hdm⟩
        · rintro ⟨a, b, ha2, hak, hb2, hbl, hdm⟩
          by_cases hak1 : a = k + 1
          · subst hak1
            have hcb : checkB m (k + 1) limitB = true :=
              (checkB_eq_true_iff m (k + 1) limitB).mpr ⟨b, hb2, hbl, hdm⟩
            rw [hcb] at hncb
            contradiction
          · exact ⟨a, b, ha2, by omega, hb2, hbl, hdm⟩

theorem isAtomBool_iff_IsDeformedAtom (m : Nat) :
    isAtomBool m = true ↔ IsDeformedAtom m := by
  dsimp [isAtomBool, IsDeformedAtom]
  split
  · constructor
    · intro h; contradiction
    · rintro ⟨_, _⟩; omega
  · rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, checkA_eq_true_iff]
    constructor
    · intro hno
      refine ⟨by omega, fun a b ha hb hdm => ?_⟩
      have := defMul_ge_two_mul ha hb
      apply hno
      exact ⟨a, b, ha, by omega, hb, by omega, hdm⟩
    · rintro ⟨_, hforall⟩ ⟨a, b, ha, _, hb, _, hdm⟩
      exact hforall a b ha hb hdm

/-! ### 4. Сертификат порога 16, «простое Гротендика» (57) и единственность до 16 -/

set_option maxRecDepth 2000000 in
theorem deformed_primes_certificate_up_to_100 :
    (defMul 2 5 = 16 ∧ defMul 4 4 = 16) ∧
    isAtomBool 57 = true ∧
    (isAtomBool 11 = true ∧ isAtomBool 15 = true ∧ isAtomBool 17 = true ∧
     isAtomBool 21 = true ∧ isAtomBool 23 = true ∧ isAtomBool 27 = true ∧
     isAtomBool 33 = true ∧ isAtomBool 35 = true) ∧
    ((List.range 101).filter isAtomBool).length = 50 := by
  decide

theorem atom_57 : IsDeformedAtom 57 :=
  (isAtomBool_iff_IsDeformedAtom 57).mp deformed_primes_certificate_up_to_100.2.1

set_option maxRecDepth 2000000 in
theorem unique_factorization_below_16 {m a1 b1 a2 b2 : Nat}
    (hm : m < 16)
    (ha1 : a1 ≥ 2) (hb1 : b1 ≥ 2) (h1 : defMul a1 b1 = m)
    (ha2 : a2 ≥ 2) (hb2 : b2 ≥ 2) (h2 : defMul a2 b2 = m) :
    (a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2) := by
  have := defMul_ge_two_mul ha1 hb1
  have := defMul_ge_two_mul ha2 hb2
  have h_all : ∀ x y u v : Nat,
      x < 16 → y < 16 → u < 16 → v < 16 →
      x ≥ 2 → y ≥ 2 → u ≥ 2 → v ≥ 2 →
      defMul x y = defMul u v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    decide
  exact h_all a1 b1 a2 b2 (by omega) (by omega) (by omega) (by omega)
    ha1 hb1 ha2 hb2 (h1.trans h2.symm)

/-! ### 5. Существование полной факторизации в произведение ⊙_2-атомов -/

inductive DeformedExpr where
  | atom : Nat → DeformedExpr
  | mul  : DeformedExpr → DeformedExpr → DeformedExpr

def evalExpr : DeformedExpr → Nat
  | .atom n  => n
  | .mul l r => defMul (evalExpr l) (evalExpr r)

def IsAtomTree : DeformedExpr → Prop
  | .atom n  => IsDeformedAtom n
  | .mul l r => IsAtomTree l ∧ IsAtomTree r

theorem exists_atom_factorization (m : Nat) (hm : m ≥ 2) :
    ∃ t : DeformedExpr, IsAtomTree t ∧ evalExpr t = m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hatom : isAtomBool n = true
    · exact ⟨.atom n, (isAtomBool_iff_IsDeformedAtom n).mp hatom, rfl⟩
    · have hnot_atom : ¬ IsDeformedAtom n := fun h =>
        hatom ((isAtomBool_iff_IsDeformedAtom n).mpr h)
      have hdecomp : ∃ a b, a ≥ 2 ∧ b ≥ 2 ∧ defMul a b = n := by
        by_cases h_ex : ∃ a b, a ≥ 2 ∧ b ≥ 2 ∧ defMul a b = n
        · exact h_ex
        · exfalso
          apply hnot_atom
          refine ⟨hm, fun a b ha hb h_eq => ?_⟩
          exact h_ex ⟨a, b, ha, hb, h_eq⟩
      rcases hdecomp with ⟨a, b, ha, hb, hab⟩
      have hinc := defMul_strictly_increasing ha hb
      rw [hab] at hinc
      rcases ih a hinc.1 ha with ⟨ta, hta_tree, hta_eval⟩
      rcases ih b hinc.2 hb with ⟨tb, htb_tree, htb_eval⟩
      refine ⟨.mul ta tb, ⟨hta_tree, htb_tree⟩, ?_⟩
      dsimp [evalExpr]
      rw [hta_eval, htb_eval, hab]

end DiscreteTime7VL_DeformedPrimes_v4
