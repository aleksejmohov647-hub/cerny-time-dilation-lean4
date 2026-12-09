/-
  MagmaAssociatorAndElasticity.lean
  Часть II: Натуральная магма (M, ∘_ε), ассоциаторы и разрешимость атомов
-/

namespace ShiftedMagma.Paradoxes

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def magMul (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

theorem magMul_comm (eps a b : Nat) : magMul eps a b = magMul eps b a := by
  unfold magMul absDiff
  by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ a
  · have : a = b := by omega
    subst this; rfl
  · simp [h1, h2, Nat.mul_comm]
  · simp [h1, h2, Nat.mul_comm]
  · omega

theorem magMul_of_ge {eps x y : Nat} (h : x ≥ y) :
    magMul eps x y = x * y + eps * (x - y) := by
  unfold magMul absDiff
  rw [if_pos h]

theorem magMul_of_le {eps x y : Nat} (h : x ≤ y) :
    magMul eps x y = x * y + eps * (y - x) := by
  by_cases heq : x = y
  · subst heq; rw [magMul_of_ge (Nat.le_refl _)]
  · unfold magMul absDiff
    have hnot : ¬ (x ≥ y) := by omega
    rw [if_neg hnot]

theorem magMul_ge_left {eps a b : Nat} (hb : b ≥ 1) (hab : a ≥ b) :
    magMul eps a b ≥ a := by
  rw [magMul_of_ge hab]
  have h1 : a * b ≥ a * 1 := Nat.mul_le_mul_left a hb
  omega

/-- Парадокс «чёрной дыры» при положительном ε ≥ 2:
    элемент ε склеивает весь отрезок [2, ε] в одну точку ε². -/
theorem pos_absorbing_segment (eps b : Nat) (hb2 : b ≤ eps) :
    magMul eps eps b = eps * eps := by
  rw [magMul_of_ge hb2]
  have h1 : eps * (eps - b) = eps * eps - eps * b := Nat.mul_sub_left_distrib eps eps b
  have h2 : eps * b ≤ eps * eps := Nat.mul_le_mul_left eps hb2
  omega

-- ----------------------------------------------------------------------------
-- Закон дефекта левой альтернативности и точное уравнение ассоциатора
-- ----------------------------------------------------------------------------

theorem general_left_alternativity_defect (eps a c : Nat)
    (heps : eps ≥ 1) (ha : a ≥ eps) (hac : a ≥ c) (hcone : magMul eps a c ≥ a) :
    magMul eps a (magMul eps a c) - magMul eps (magMul eps a a) c = eps * (a - c) := by
  have haa : magMul eps a a = a * a := by
    rw [magMul_of_ge (Nat.le_refl a), Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have haa_ge_c : a * a ≥ c := by
    have h1 : a * a ≥ a * 1 := Nat.mul_le_mul_left a (by omega)
    omega
  have h_lhs : magMul eps (magMul eps a a) c = a * a * c + eps * (a * a - c) := by
    rw [haa, magMul_of_ge haa_ge_c]
  have h_rhs : magMul eps a (magMul eps a c) =
      a * (a * c + eps * (a - c)) + eps * (a * c + eps * (a - c) - a) := by
    rw [magMul_of_le hcone, magMul_of_ge hac]
  rw [h_lhs, h_rhs]
  have h_sub1 : eps * (a * a - c) = eps * (a * a) - eps * c := Nat.mul_sub_left_distrib eps (a * a) c
  have h_sub2 : eps * (a * c + eps * (a - c) - a) = eps * (a * c + eps * (a - c)) - eps * a :=
    Nat.mul_sub_left_distrib eps _ a
  have h_sub3 : eps * (a - c) = eps * a - eps * c := Nat.mul_sub_left_distrib eps a c
  rw [h_sub1, h_sub2, h_sub3]
  have h_exp1 : a * (a * c + eps * (a - c)) = a * (a * c) + a * (eps * a - eps * c) := by
    rw [Nat.mul_add, h_sub3]
  have h_exp2 : eps * (a * c + eps * (a - c)) = eps * (a * c) + eps * (eps * a - eps * c) := by
    rw [Nat.mul_add, h_sub3]
  rw [h_exp1, h_exp2]
  have h_assoc1 : a * a * c = a * (a * c) := Nat.mul_assoc a a c
  have h_assoc2 : eps * (a * a) = a * (eps * a) := by
    rw [← Nat.mul_assoc, Nat.mul_comm eps a, Nat.mul_assoc]
  have h_assoc3 : eps * (a * c) = a * (eps * c) := by
    rw [← Nat.mul_assoc, Nat.mul_comm eps a, Nat.mul_assoc]
  have h_le_ac : eps * c ≤ eps * a := Nat.mul_le_mul_left eps hac
  have h_sub4 : a * (eps * a - eps * c) = a * (eps * a) - a * (eps * c) :=
    Nat.mul_sub_left_distrib a _ _
  have h_sub5 : eps * (eps * a - eps * c) = eps * (eps * a) - eps * (eps * c) :=
    Nat.mul_sub_left_distrib eps _ _
  rw [h_assoc1, h_assoc2, h_assoc3, h_sub4, h_sub5]
  have h_bnd1 : a * (eps * c) ≤ a * (eps * a) := Nat.mul_le_mul_left a h_le_ac
  have h_bnd2 : eps * (eps * c) ≤ eps * (eps * a) := Nat.mul_le_mul_left eps h_le_ac
  have h_bnd3 : eps * a ≤ a * (eps * c) + (eps * (eps * a) - eps * (eps * c)) := by
    have hc1 : 1 ≤ c ∨ c = 0 := by omega
    rcases hc1 with hc_pos | rfl
    · have : a * (eps * 1) ≤ a * (eps * c) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left eps hc_pos)
      rw [Nat.mul_one, Nat.mul_comm a eps] at this
      omega
    · rw [Nat.mul_zero, Nat.mul_zero, Nat.sub_zero]
      have : 1 * (eps * a) ≤ eps * (eps * a) := Nat.mul_le_mul_right (eps * a) heps
      omega
  omega

theorem exact_associator_general (eps a b c : Nat)
    (heps : eps ≥ 1) (hc : c ≥ eps) (hab : a ≥ b) (hbc : b ≥ c)
    (hcone : magMul eps b c ≥ a) :
    magMul eps (magMul eps a b) c + eps * (b - c) =
      magMul eps a (magMul eps b c) + eps * (a - b) * (eps * c + eps + 1) := by
  have ⟨u, hu⟩ : ∃ u, b = eps + u := ⟨b - eps, by omega⟩
  subst hu
  have ⟨d, hd⟩ : ∃ d, a = eps + u + d := ⟨a - (eps + u), by omega⟩
  subst hd
  have ⟨k, hck⟩ : ∃ k, eps + u = c + k := ⟨eps + u - c, by omega⟩
  have hsub_bc : eps + u - c = k := by omega
  have hsub_ab : eps + u + d - (eps + u) = d := by omega
  have hab_ge_c : magMul eps (eps + u + d) (eps + u) ≥ c := by
    have h1 := magMul_ge_left (eps := eps) (by omega : eps + u ≥ 1) (by omega : eps + u + d ≥ eps + u)
    omega
  have h_lhs : magMul eps (magMul eps (eps + u + d) (eps + u)) c + eps * c =
      ((eps + u + d) * (eps + u) + eps * d) * c + eps * ((eps + u + d) * (eps + u) + eps * d) := by
    rw [magMul_of_ge hab_ge_c, magMul_of_ge hab, hsub_ab]
    have hle : c ≤ (eps + u + d) * (eps + u) + eps * d := by
      rw [← hsub_ab, ← magMul_of_ge hab]; exact hab_ge_c
    have hdist := Nat.mul_sub_left_distrib eps ((eps + u + d) * (eps + u) + eps * d) c
    have hle_eps : eps * c ≤ eps * ((eps + u + d) * (eps + u) + eps * d) :=
      Nat.mul_le_mul_left eps hle
    omega
  have h_bc_val : magMul eps (eps + u) c = eps * c + u * c + eps * k := by
    rw [magMul_of_ge hbc, hsub_bc]
    simp only [Nat.add_mul]
  have h_rhs : magMul eps (eps + u + d) (magMul eps (eps + u) c) + eps * (eps + u + d) =
      (eps + u + d) * (eps * c + u * c + eps * k) + eps * (eps * c + u * c + eps * k) := by
    rw [magMul_of_le hcone, h_bc_val]
    have hle : eps + u + d ≤ eps * c + u * c + eps * k := by
      rw [← h_bc_val]; exact hcone
    have hdist := Nat.mul_sub_left_distrib eps (eps * c + u * c + eps * k) (eps + u + d)
    have hle_eps : eps * (eps + u + d) ≤ eps * (eps * c + u * c + eps * k) :=
      Nat.mul_le_mul_left eps hle
    omega
  rw [hsub_bc, hsub_ab]
  suffices h_eq :
      (magMul eps (magMul eps (eps + u + d) (eps + u)) c + eps * c) + eps * k + eps * (eps + u + d) =
      (magMul eps (eps + u + d) (magMul eps (eps + u) c) + eps * (eps + u + d)) +
      eps * d * (eps * c + eps + 1) + eps * c by
    omega
  rw [h_lhs, h_rhs]
  have hu_ck : eps * u + u * u = u * c + u * k := by
    calc eps * u + u * u = u * eps + u * u := by rw [Nat.mul_comm eps u]
      _ = u * (eps + u) := (Nat.mul_add u eps u).symm
      _ = u * (c + k) := by rw [hck]
      _ = u * c + u * k := Nat.mul_add u c k
  have hd_ck : eps * d + d * u = d * c + d * k := by
    calc eps * d + d * u = d * eps + d * u := by rw [Nat.mul_comm eps d]
      _ = d * (eps + u) := (Nat.mul_add d eps u).symm
      _ = d * (c + k) := by rw [hck]
      _ = d * c + d * k := Nat.mul_add d c k
  have h_target : eps * d * (eps * c + eps + 1) = eps * (eps * (d * c)) + eps * (eps * d) + eps * d := by
    calc eps * d * (eps * c + eps + 1)
        = eps * d * (eps * c) + eps * d * eps + eps * d * 1 := by simp only [Nat.mul_add]
      _ = eps * (eps * (d * c)) + eps * (eps * d) + eps * d := by
          simp only [Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [h_target]
  have h_exp_lhs :
      ((eps + u + d) * (eps + u) + eps * d) * c + eps * ((eps + u + d) * (eps + u) + eps * d) =
      eps * (eps * c) + eps * (u * c) + u * (eps * c) + u * (u * c) + d * (eps * c) + d * (u * c) + eps * (d * c) +
      (eps * (eps * eps) + eps * (eps * u) + eps * (u * eps) + eps * (u * u) + eps * (d * eps) + eps * (d * u) + eps * (eps * d)) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  have h_exp_rhs :
      (eps + u + d) * (eps * c + u * c + eps * k) + eps * (eps * c + u * c + eps * k) =
      eps * (eps * c) + eps * (u * c) + eps * (eps * k) +
      u * (eps * c) + u * (u * c) + u * (eps * k) +
      d * (eps * c) + d * (u * c) + d * (eps * k) +
      eps * (eps * c) + eps * (u * c) + eps * (eps * k) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  rw [h_exp_lhs, h_exp_rhs]
  have h_u_step : eps * (u * eps) + eps * (u * u) = eps * (u * c) + u * (eps * k) := by
    calc eps * (u * eps) + eps * (u * u)
        = eps * (eps * u + u * u) := by rw [Nat.mul_comm u eps, ← Nat.mul_add]
      _ = eps * (u * c + u * k) := by rw [hu_ck]
      _ = eps * (u * c) + eps * (u * k) := Nat.mul_add eps _ _
      _ = eps * (u * c) + u * (eps * k) := by rw [← Nat.mul_assoc, Nat.mul_comm eps u, Nat.mul_assoc]
  have h_d_step : eps * (d * eps) + eps * (d * u) = eps * (d * c) + d * (eps * k) := by
    calc eps * (d * eps) + eps * (d * u)
        = eps * (eps * d + d * u) := by rw [Nat.mul_comm d eps, ← Nat.mul_add]
      _ = eps * (d * c + d * k) := by rw [hd_ck]
      _ = eps * (d * c) + eps * (d * k) := Nat.mul_add eps _ _
      _ = eps * (d * c) + d * (eps * k) := by rw [← Nat.mul_assoc, Nat.mul_comm eps d, Nat.mul_assoc]
  have h_eps_step : eps * (eps * eps) + eps * (eps * u) + eps * k = eps * (eps * c) + 2 * (eps * (eps * k)) := by
    have h1 : eps * eps + eps * u = eps * c + eps * k := by
      calc eps * eps + eps * u = eps * (eps + u) := (Nat.mul_add eps eps u).symm
        _ = eps * (c + k) := by rw [hck]
        _ = eps * c + eps * k := Nat.mul_add eps c k
    calc eps * (eps * eps) + eps * (eps * u) + eps * k
        = eps * (eps * eps + eps * u) + eps * k := by rw [← Nat.mul_add]
      _ = eps * (eps * c + eps * k) + eps * k := by rw [h1]
      _ = eps * (eps * c) + eps * (eps * k) + eps * k := by rw [Nat.mul_add]
      _ = eps * (eps * c) + (eps * (eps * k) + eps * k) := Nat.add_assoc _ _ _
    have h_k_bound : eps * k ≤ eps * (eps * k) := by
      have : 1 * (eps * k) ≤ eps * (eps * k) := Nat.mul_le_mul_right (eps * k) heps
      omega
    omega
  have h_c_bound : eps * c ≥ eps * eps := Nat.mul_le_mul_left eps hc
  have h_dc_bound : eps * (d * c) ≥ eps * (d * eps) :=
    Nat.mul_le_mul_left eps (Nat.mul_le_mul_left d hc)
  have h_ed_comm : eps * (d * eps) = eps * (eps * d) := by
    rw [Nat.mul_comm d eps]
  have h_rem_step : eps * (eps * d) + eps * (eps + u + d) =
      eps * (eps * d) + eps * d + eps * c + eps * k := by
    have : eps + u + d = c + k + d := by omega
    rw [this]
    simp only [Nat.mul_add]
    omega
  omega

/-- Общее 2-параметрическое резонансное семейство ассоциативных троек для любого ε ≥ 1. -/
theorem general_two_param_stationary_family (eps c n : Nat) (heps : eps ≥ 1) (hc : c ≥ eps) :
    let b := (eps * c + eps + 1) * n + c
    let a := (eps * c + eps + 2) * n + c
    magMul eps (magMul eps a b) c = magMul eps a (magMul eps b c) := by
  intro b a
  have hab : a ≥ b := by
    dsimp [a, b]
    have : (eps * c + eps + 1) * n ≤ (eps * c + eps + 2) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hbc : b ≥ c := by dsimp [b]; omega
  have hcone : magMul eps b c ≥ a := by
    rw [magMul_of_ge hbc]
    have hmul : b * c ≥ b * eps := Nat.mul_le_mul_left b hc
    have hmul2 : b * eps ≥ b * 1 := Nat.mul_le_mul_left b heps
    have hdiff : b - c = (eps * c + eps + 1) * n := by dsimp [b]; omega
    have hab_diff : a - b = n := by
      dsimp [a, b]
      have : (eps * c + eps + 2) * n = (eps * c + eps + 1) * n + n := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have heps_diff : eps * (b - c) ≥ b - c := by
      have : 1 * (b - c) ≤ eps * (b - c) := Nat.mul_le_mul_right (b - c) heps
      omega
    omega
  have h := exact_associator_general eps a b c heps hc hab hbc hcone
  have hsub1 : b - c = (eps * c + eps + 1) * n := by dsimp [b]; omega
  have hsub2 : a - b = n := by
    dsimp [a, b]
    have : (eps * c + eps + 2) * n = (eps * c + eps + 1) * n + n := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hsub1, hsub2] at h
  have hcomm : eps * n * (eps * c + eps + 1) = eps * ((eps * c + eps + 1) * n) := by
    calc eps * n * (eps * c + eps + 1) = eps * (n * (eps * c + eps + 1)) := Nat.mul_assoc eps n _
      _ = eps * ((eps * c + eps + 1) * n) := by rw [Nat.mul_comm n (eps * c + eps + 1)]
  omega

theorem dual_general_two_param_stationary_family (eps c n : Nat) (heps : eps ≥ 1) (hc : c ≥ eps) :
    let b := (eps * c + eps + 1) * n + c
    let a := (eps * c + eps + 2) * n + c
    magMul eps (magMul eps c b) a = magMul eps c (magMul eps b a) := by
  intro b a
  have h := general_two_param_stationary_family eps c n heps hc
  dsimp only at h
  rw [magMul_comm eps c b, magMul_comm eps (magMul eps b c) a,
      magMul_comm eps b a, magMul_comm eps c (magMul eps a b)]
  exact h.symm

-- ----------------------------------------------------------------------------
-- Определение атомов, деревьев разложения и разрешимости Decidable (IsAtom eps n)
-- ----------------------------------------------------------------------------

def IsAtom (eps n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ a b : Nat, a ≥ 2 → b ≥ 2 → magMul eps a b ≠ n

inductive AssocTree where
  | leaf : Nat → AssocTree
  | node : AssocTree → AssocTree → AssocTree
  deriving DecidableEq, Repr

def AssocTree.eval (eps : Nat) : AssocTree → Nat
  | .leaf v => v
  | .node L R => magMul eps (L.eval eps) (R.eval eps)

def AssocTree.leafCount : AssocTree → Nat
  | .leaf _ => 1
  | .node L R => L.leafCount + R.leafCount

def AssocTree.allAtoms (eps : Nat) : AssocTree → Prop
  | .leaf v => IsAtom eps v
  | .node L R => L.allAtoms eps ∧ R.allAtoms eps

def IsAtomicDecomp (eps n : Nat) (T : AssocTree) : Prop :=
  T.eval eps = n ∧ T.allAtoms eps

private theorem shift_identity_general (eps x y : Nat) (hx : x ≥ eps) (hxy : x ≥ y) :
    (x - eps) * (y + eps) + eps * eps = x * y + eps * (x - y) := by
  let u := x - eps
  have hx_eq : x = u + eps := by omega
  rw [hx_eq]
  have h1 : u * (y + eps) = u * y + u * eps := Nat.mul_add u y eps
  have h2 : (u + eps) * y = u * y + eps * y := Nat.add_mul u eps y
  have h3 : u * eps = eps * u := Nat.mul_comm u eps
  have h4 : eps * ((u + eps) - y) = eps * (u + eps) - eps * y :=
    Nat.mul_sub_left_distrib eps (u + eps) y
  have h5 : eps * (u + eps) = eps * u + eps * eps := Nat.mul_add eps u eps
  have h6 : eps * y ≤ eps * (u + eps) := Nat.mul_le_mul_left eps (by omega)
  omega

private theorem magMul_le_eps_sq (eps x y : Nat) (hx : x ≤ eps) (hxy : x ≥ y) :
    magMul eps x y ≤ eps * eps := by
  rw [magMul_of_ge hxy]
  have h1 : x * (y + eps) ≤ eps * (y + eps) := Nat.mul_le_mul_right (y + eps) hx
  have h2 : x * (y + eps) = x * y + x * eps := Nat.mul_add x y eps
  have h3 : eps * (y + eps) = eps * y + eps * eps := Nat.mul_add eps y eps
  have h4 : eps * (x - y) = eps * x - eps * y := Nat.mul_sub_left_distrib eps x y
  have h5 : x * eps = eps * x := Nat.mul_comm x eps
  have h6 : eps * y ≤ eps * x := Nat.mul_le_mul_left eps hxy
  omega

/-- Обобщенный вычислимый тест на атомность в (M, ∘_ε) для любого ε ≥ 1. -/
def isAtomBool (eps n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec checkPairs (x y : Nat) : Bool :=
      match x with
      | 0 => true
      | x' + 1 =>
        if x < 2 then true
        else if y < 2 then checkPairs x' n
        else if magMul eps x y == n then false
        else checkPairs (x' + 1) (y - 1)
    if n ≤ eps * eps then
      checkPairs n n
    else
      let m := n - eps * eps
      let rec checkDiv (v fuel : Nat) : Bool :=
        match fuel with
        | 0 => true
        | fuel' + 1 =>
          if v * v > n + 2 * eps * v - eps * eps then true
          else if m % v == 0 then false
          else checkDiv (v + 1) fuel'
      checkDiv (eps + 2) n

private theorem checkPairs_sound (eps n : Nat) :
    ∀ (x y : Nat), isAtomBool.checkPairs eps n x y = true →
    ∀ a b : Nat, 2 ≤ a → a ≤ x → 2 ≤ b → (a < x ∨ b ≤ y) → magMul eps a b ≠ n := by
  intro x
  induction x with
  | zero => intro y _ a _ _ ha_le; omega
  | succ x' ih =>
    intro y
    induction y with
    | zero =>
      intro hcheck a ha2 ha_le hb2 hor
      unfold isAtomBool.checkPairs at hcheck
      split at hcheck
      · omega
      · split at hcheck
        · by_cases hax : a = x' + 1
          · omega
          · exact ih n hcheck a ha2 (by omega) hb2 (Or.inr (by omega))
        · omega
    | succ y' ihy =>
      intro hcheck a ha2 ha_le hb2 hor
      unfold isAtomBool.checkPairs at hcheck
      split at hcheck
      · omega
      · split at hcheck
        · omega
        · split at hcheck
          · contradiction
          · rename_i hge2 hy2 hneq
            by_cases hax : a = x' + 1
            · by_cases hby : b = y' + 1
              · subst hax; subst hby
                intro heq; simp [heq] at hneq
              · apply ihy hcheck a ha2 ha_le hb2
                rcases hor with hlt | hle
                · omega
                · exact Or.inr (by omega)
            · apply ihy hcheck a ha2 ha_le hb2
              exact Or.inl (by omega)

private theorem checkPairs_complete (eps n : Nat)
    (hno : ∀ a b : Nat, a ≥ 2 → b ≥ 2 → magMul eps a b ≠ n) :
    ∀ x y : Nat, isAtomBool.checkPairs eps n x y = true := by
  intro x
  induction x with
  | zero => intro y; rfl
  | succ x' ih =>
    intro y
    induction y with
    | zero =>
      unfold isAtomBool.checkPairs
      split
      · rfl
      · split
        · exact ih n
        · omega
    | succ y' ihy =>
      unfold isAtomBool.checkPairs
      split
      · rfl
      · split
        · omega
        · split
          · rename_i hx2 hy2 heq
            have hmul : magMul eps (x' + 1) (y' + 1) = n := by simpa using heq
            exact False.elim (hno (x' + 1) (y' + 1) (by omega) (by omega) hmul)
          · exact ihy

private theorem checkDiv_gen_sound (eps n m : Nat) (hm : m = n - eps * eps) :
    ∀ (fuel v : Nat), v ≥ eps + 2 →
    isAtomBool.checkDiv eps n m v fuel = true →
    ∀ d : Nat, v ≤ d → d < v + fuel → d * d ≤ n + 2 * eps * d - eps * eps → m % d ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro v _ _ d hvd hlt _; omega
  | succ fuel' ih =>
    intro v hv hcheck d hvd hlt hsq
    unfold isAtomBool.checkDiv at hcheck
    split at hcheck
    · rename_i hgt
      have hd_sub : d = v + (d - v) := by omega
      have hsq_ge : d * d ≥ v * v + 2 * eps * (d - v) := by
        have h1 : d * d ≥ v * d := Nat.mul_le_mul_right d hvd
        have h2 : v * d = v * v + v * (d - v) := by rw [hd_sub, Nat.mul_add]
        have h3 : v * (d - v) ≥ (eps + 2) * (d - v) := Nat.mul_le_mul_right (d - v) hv
        have h4 : (eps + 2) * (d - v) = eps * (d - v) + 2 * (d - v) := Nat.add_mul eps 2 (d - v)
        omega
      omega
    · split at hcheck
      · contradiction
      · rename_i hnot_gt hnot_dvd
        by_cases heq : d = v
        · subst heq
          intro hmod; simp [hmod] at hnot_dvd
        · exact ih (v + 1) (by omega) hcheck d (by omega) (by omega) hsq

theorem checkDiv_gen_complete (eps n m : Nat) (hm : m = n - eps * eps) :
    ∀ (fuel v : Nat), v ≥ eps + 2 →
    (∀ d : Nat, v ≤ d → d * d ≤ n + 2 * eps * d - eps * eps → m % d ≠ 0) →
    isAtomBool.checkDiv eps n m v fuel = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel' ih =>
    intro v hv hno_dvd
    unfold isAtomBool.checkDiv
    split
    · rfl
    · rename_i hnot_gt
      have hsq : v * v ≤ n + 2 * eps * v - eps * eps := by omega
      have hmod : m % v ≠ 0 := hno_dvd v (Nat.le_refl v) hsq
      split
      · rename_i hdvd_bool
        have : m % v = 0 := by simpa using hdvd_bool
        contradiction
      · apply ih (v + 1) (by omega)
        intro d hvd hd_sq
        exact hno_dvd d (by omega) hd_sq

theorem isAtomBool_sound (eps n : Nat) (h : isAtomBool eps n = true) :
    IsAtom eps n := by
  unfold isAtomBool at h
  split at h
  · contradiction
  · rename_i hge2
    dsimp only at h
    split at h
    · rename_i hle_sq
      refine ⟨by omega, ?_⟩
      intro a b ha hb hmul
      have ha_le : a ≤ n := by
        unfold magMul absDiff at hmul
        by_cases hab : a ≥ b
        · rw [if_pos hab] at hmul
          have : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
          omega
        · rw [if_neg hab] at hmul
          have : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
          omega
      have hb_le : b ≤ n := by
        rw [magMul_comm] at hmul
        unfold magMul absDiff at hmul
        by_cases hba : b ≥ a
        · rw [if_pos hba] at hmul
          have : b * a ≥ b * 2 := Nat.mul_le_mul_left b ha
          omega
        · rw [if_neg hba] at hmul
          have : b * a ≥ b * 2 := Nat.mul_le_mul_left b ha
          omega
      exact checkPairs_sound eps n n n h a b (by omega) ha_le (by omega) (Or.inr hb_le) hmul
    · rename_i hgt_sq
      refine ⟨by omega, ?_⟩
      intro a b ha hb hmul
      suffices h_ord : ∀ x y : Nat, x ≥ 2 → y ≥ 2 → x ≥ y → magMul eps x y ≠ n by
        by_cases hab : a ≥ b
        · exact h_ord a b ha hb hab
        · rw [magMul_comm] at hmul
          exact h_ord b a hb ha (by omega) hmul
      intro x y hx hy hxy heq
      have hx_gt_eps : x > eps := by
        by_cases hxle : x ≤ eps
        · have := magMul_le_eps_sq eps x y hxle hxy
          omega
        · omega
      rw [magMul_of_ge hxy] at heq
      let u := x - eps
      let v := y + eps
      have huv_prod : u * v = n - eps * eps := by
        have h_sh := shift_identity_general eps x y (by omega) hxy
        omega
      have hv_ge : v ≥ eps + 2 := by dsimp [v]; omega
      have hv_le_u2eps : v ≤ u + 2 * eps := by dsimp [u, v]; omega
      have hv_lt : v < (eps + 2) + n := by
        have hu1 : u ≥ 1 := by dsimp [u]; omega
        have : 1 * v ≤ u * v := Nat.mul_le_mul_right v hu1
        omega
      have hv_sq : v * v ≤ n + 2 * eps * v - eps * eps := by
        have : v * v ≤ (u + 2 * eps) * v := Nat.mul_le_mul_right v hv_le_u2eps
        rw [Nat.add_mul] at this
        have : 2 * eps * v = (2 * eps) * v := Nat.mul_assoc 2 eps v
        omega
      have h_no_dvd := checkDiv_gen_sound eps n (n - eps * eps) rfl n (eps + 2) hv_ge h v hv_ge hv_lt hv_sq
      have h_dvd : (n - eps * eps) % v = 0 := by
        rw [← huv_prod, Nat.mul_comm u v, Nat.mul_mod_right]
      exact h_no_dvd h_dvd

theorem isAtomBool_complete (eps n : Nat) (hatom : IsAtom eps n) :
    isAtomBool eps n = true := by
  unfold isAtomBool
  rcases hatom with ⟨hn2, hno_fac⟩
  have hnot_lt2 : ¬ (n < 2) := by omega
  rw [if_neg hnot_lt2]
  dsimp only
  by_cases hle_sq : n ≤ eps * eps
  · rw [if_pos hle_sq]
    exact checkPairs_complete eps n hno_fac n n
  · rw [if_neg hle_sq]
    apply checkDiv_gen_complete eps n (n - eps * eps) rfl n (eps + 2) (by omega)
    intro d hd_ge hdsq hmod
    have hd_sub : d - eps ≥ 2 := by omega
    have hq_ge1 : (n - eps * eps) / d ≥ 1 := by
      by_cases hq0 : (n - eps * eps) / d = 0
      · have hlt : n - eps * eps < d := by
          have := Nat.div_add_mod (n - eps * eps) d
          rw [hq0, hmod, Nat.mul_zero, Nat.zero_add] at this
          have hrem : (n - eps * eps) % d < d := Nat.mod_lt _ (by omega)
          omega
        have : d * d > n + 2 * eps * d - eps * eps := by
          have hd2 : d ≥ 2 := by omega
          have : d * d ≥ 2 * d := Nat.mul_le_mul_right d hd2
          omega
        omega
      · omega
    let u := (n - eps * eps) / d
    let x := u + eps
    let y := d - eps
    have huv : u * d = n - eps * eps := by
      have := Nat.div_add_mod (n - eps * eps) d
      rw [hmod, Nat.add_zero, Nat.mul_comm] at this
      exact this
    have hx_ge_y : x ≥ y := by
      have h_ud_le : u * d ≤ (d - 2 * eps) * d := by
        have : (d - 2 * eps) * d = d * d - 2 * eps * d := by
          rw [Nat.sub_mul, Nat.mul_assoc]
        omega
      have hu_le : u ≤ d - 2 * eps := by
        by_cases hgt : u > d - 2 * eps
        · have : u * d ≥ (d - 2 * eps + 1) * d := Nat.mul_le_mul_right d (by omega)
          have : (d - 2 * eps + 1) * d = (d - 2 * eps) * d + d := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · omega
      dsimp [x, y]; omega
    have hmul_eq : magMul eps x y = n := by
      rw [magMul_of_ge hx_ge_y]
      have h_sh := shift_identity_general eps x y (by dsimp [x]; omega) hx_ge_y
      have hx_sub : x - eps = u := by dsimp [x]; omega
      have hy_add : y + eps = d := by dsimp [y]; omega
      rw [hx_sub, hy_add] at h_sh
      omega
    exact hno_fac x y (by dsimp [x]; omega) hd_sub hmul_eq

theorem isAtomBool_iff (eps n : Nat) : isAtomBool eps n = true ↔ IsAtom eps n :=
  ⟨isAtomBool_sound eps n, isAtomBool_complete eps n⟩

instance instDecidableIsAtom (eps n : Nat) : Decidable (IsAtom eps n) :=
  if h : isAtomBool eps n = true then
    isTrue (isAtomBool_sound eps n h)
  else
    isFalse (fun ha => h (isAtomBool_complete eps n ha))

end ShiftedMagma.Paradoxes
