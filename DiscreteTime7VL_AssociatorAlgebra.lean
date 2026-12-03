namespace DiscreteTime7VL_AssociatorAlgebra

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

def associatorZ (eps a b c : Nat) : Int :=
  (mulSym eps (mulSym eps a b) c : Int) - (mulSym eps a (mulSym eps b c) : Int)

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp [absDiff]
  split <;> split <;> omega

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  dsimp [mulSym]
  rw [Nat.mul_comm a b, absDiff_comm a b]

theorem mulSym_flexible (eps a b : Nat) :
    mulSym eps (mulSym eps a b) a = mulSym eps a (mulSym eps b a) := by
  rw [mulSym_comm eps b a, mulSym_comm eps (mulSym eps a b) a]

theorem associatorZ_edge_antisymm (eps a b c : Nat) :
    associatorZ eps c b a = -associatorZ eps a b c := by
  dsimp [associatorZ]
  have h1 : mulSym eps (mulSym eps c b) a = mulSym eps a (mulSym eps b c) := by
    rw [mulSym_comm eps c b, mulSym_comm eps (mulSym eps b c) a]
  have h2 : mulSym eps c (mulSym eps b a) = mulSym eps (mulSym eps a b) c := by
    rw [mulSym_comm eps b a, mulSym_comm eps c (mulSym eps a b)]
  rw [h1, h2]
  omega

theorem associatorZ_diag_zero (eps a b : Nat) :
    associatorZ eps a b a = 0 := by
  dsimp [associatorZ]
  rw [mulSym_flexible]
  omega

theorem mulSym2_ge_self_of_ge {x y : Nat} (hx : x ≥ 2) (hxy : x ≥ y) :
    mulSym 2 x y ≥ x := by
  dsimp [mulSym, absDiff]
  split
  · by_cases hy2 : y ≥ 2
    · have hm : x * y ≥ x * 2 := Nat.mul_le_mul_left x hy2
      omega
    · omega
  · omega

theorem associator_closed_form_asymptotic (a b c : Nat)
    (hb : b ≥ 2) (hbc : b ≥ c) (habc : a ≥ mulSym 2 b c) :
    mulSym 2 (mulSym 2 a b) c - mulSym 2 a (mulSym 2 b c) =
      2 * (2 * (a * c) + a - 3 * c) := by
  have h_bc_ge_b : mulSym 2 b c ≥ b := mulSym2_ge_self_of_ge hb hbc
  have ha_ge_b : a ≥ b := Nat.le_trans h_bc_ge_b habc
  have ha2 : a ≥ 2 := Nat.le_trans hb ha_ge_b
  have ha_ge_c : a ≥ c := Nat.le_trans hbc ha_ge_b
  have h_ab_ge_a : mulSym 2 a b ≥ a := mulSym2_ge_self_of_ge ha2 ha_ge_b
  have h_ab_ge_c : mulSym 2 a b ≥ c := Nat.le_trans ha_ge_c h_ab_ge_a
  have h_ab : mulSym 2 a b = a * b + 2 * a - 2 * b := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_bc : mulSym 2 b c = b * c + 2 * b - 2 * c := by
    dsimp [mulSym, absDiff]; split <;> omega
  have hab_prod_ge : a * b ≥ 2 * b := by
    have hm := Nat.mul_le_mul_right b ha2; rwa [Nat.mul_comm 2 b]
  have hac_prod_ge : a * c ≥ 2 * c := by
    have hm := Nat.mul_le_mul_right c ha2; rwa [Nat.mul_comm 2 c]
  have hbc_prod_ge : b * c ≥ 2 * c := by
    have hm := Nat.mul_le_mul_right c hb; rwa [Nat.mul_comm 2 c]
  have h_lhs_raw : mulSym 2 (mulSym 2 a b) c =
      (a * b + 2 * a - 2 * b) * c + 2 * (a * b + 2 * a - 2 * b) - 2 * c := by
    have hstep : mulSym 2 (mulSym 2 a b) c = mulSym 2 a b * c + 2 * (mulSym 2 a b - c) := by
      dsimp [mulSym, absDiff]; split; · rfl; · omega
    rw [hstep, h_ab]; omega
  have h_lhs : mulSym 2 (mulSym 2 a b) c =
      a * (b * c) + 2 * (a * c) - 2 * (b * c) + 2 * (a * b) + 4 * a - 4 * b - 2 * c := by
    have hdist1 : (a * b + 2 * a - 2 * b) * c = a * (b * c) + 2 * (a * c) - 2 * (b * c) := by
      rw [Nat.sub_mul, Nat.add_mul, Nat.mul_assoc a b c]
      have h2a : (2 * a) * c = 2 * (a * c) := Nat.mul_assoc 2 a c
      have h2b : (2 * b) * c = 2 * (b * c) := Nat.mul_assoc 2 b c
      rw [h2a, h2b]
    rw [h_lhs_raw, hdist1]; omega
  have h_rhs_raw : mulSym 2 a (mulSym 2 b c) =
      a * (b * c + 2 * b - 2 * c) + 2 * a - 2 * (b * c + 2 * b - 2 * c) := by
    have hstep : mulSym 2 a (mulSym 2 b c) = a * mulSym 2 b c + 2 * (a - mulSym 2 b c) := by
      dsimp [mulSym, absDiff]; split; · rfl; · omega
    rw [hstep, h_bc]; omega
  have h_rhs : mulSym 2 a (mulSym 2 b c) =
      a * (b * c) + 2 * (a * b) - 2 * (a * c) + 2 * a - 2 * (b * c) - 4 * b + 4 * c := by
    have hdist2 : a * (b * c + 2 * b - 2 * c) = a * (b * c) + 2 * (a * b) - 2 * (a * c) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_add]
      have h2ab : a * (2 * b) = 2 * (a * b) := Nat.mul_left_comm a 2 b
      have h2ac : a * (2 * c) = 2 * (a * c) := Nat.mul_left_comm a 2 c
      rw [h2ab, h2ac]
    rw [h_rhs_raw, hdist2]; omega
  rw [h_lhs, h_rhs]; omega

theorem associator_strictly_positive_asymptotic (a b c : Nat)
    (hb : b ≥ 2) (hbc : b ≥ c) (habc : a ≥ mulSym 2 b c) :
    mulSym 2 (mulSym 2 a b) c > mulSym 2 a (mulSym 2 b c) := by
  have hform := associator_closed_form_asymptotic a b c hb hbc habc
  have ha_ge_b : a ≥ b := Nat.le_trans (mulSym2_ge_self_of_ge hb hbc) habc
  have ha2 : a ≥ 2 := Nat.le_trans hb ha_ge_b
  have hac_prod_ge : a * c ≥ 2 * c := by
    have hm := Nat.mul_le_mul_right c ha2; rwa [Nat.mul_comm 2 c]
  omega

theorem left_alternativity_exact_defect (a c : Nat) (hc : c ≥ 2) (hac : a ≥ c + 2) :
    mulSym 2 a (mulSym 2 a c) - mulSym 2 (mulSym 2 a a) c =
      2 * (a - 2) * (a - c - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = c + 2 + d := ⟨a - (c + 2), by omega⟩
  have h_aa : mulSym 2 (c + 2 + d) (c + 2 + d) = (c + 2 + d) * (c + 2 + d) := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_ac : mulSym 2 (c + 2 + d) c = (c + 2 + d) * c + 2 * (2 + d) := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_lhs_ge_c : (c + 2 + d) * (c + 2 + d) ≥ c := by
    have h1 : (c + 2 + d) * (c + 2 + d) ≥ 1 * (c + 2 + d) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h_ac_ge_a : (c + 2 + d) * c + 2 * (2 + d) ≥ c + 2 + d := by
    have h1 : (c + 2 + d) * c ≥ (c + 2 + d) * 2 := Nat.mul_le_mul_left _ hc
    omega
  have h_aa_ge_ac : (c + 2 + d) * (c + 2 + d) ≥ (c + 2 + d) * c + 2 * (2 + d) := by
    have hmul : (c + 2 + d) * (c + 2 + d) =
        (c + 2 + d) * c + (c + 2 + d) * (2 + d) := by
      have hsplit : c + 2 + d = c + (2 + d) := by omega
      conv_lhs => rw [hsplit, Nat.mul_add]
    have hrem : (c + 2 + d) * (2 + d) ≥ 2 * (2 + d) := by
      have hm := Nat.mul_le_mul_right (2 + d) (show c + 2 + d ≥ 2 by omega)
      rwa [Nat.mul_comm 2 (2 + d)]
    omega
  have h_lhs : mulSym 2 (mulSym 2 (c + 2 + d) (c + 2 + d)) c =
      (c + 2 + d) * (c + 2 + d) * c + 2 * ((c + 2 + d) * (c + 2 + d) - c) := by
    rw [h_aa]; dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_rhs : mulSym 2 (c + 2 + d) (mulSym 2 (c + 2 + d) c) =
      (c + 2 + d) * ((c + 2 + d) * c + 2 * (2 + d)) +
      2 * ((c + 2 + d) * c + 2 * (2 + d) - (c + 2 + d)) := by
    rw [h_ac]; dsimp [mulSym, absDiff]; split; · omega; · rfl
  have h_dist_l : (c + 2 + d) * (c + 2 + d) * c =
      (c + 2 + d) * ((c + 2 + d) * c) := Nat.mul_assoc _ _ _
  have h_dist_r : (c + 2 + d) * ((c + 2 + d) * c + 2 * (2 + d)) =
      (c + 2 + d) * ((c + 2 + d) * c) + (c + 2 + d) * (2 * (2 + d)) := Nat.mul_add _ _ _
  have h_sub1 : c + 2 + d - 2 = c + d := by omega
  have h_sub2 : c + 2 + d - c - 2 = d := by omega
  rw [h_lhs, h_rhs, h_dist_l, h_dist_r, h_sub1, h_sub2]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

theorem associator_concrete_witnesses :
    mulSym 2 (mulSym 2 10 3) 2 - mulSym 2 10 (mulSym 2 3 2) = 88 ∧
    mulSym 2 5 (mulSym 2 5 2) - mulSym 2 (mulSym 2 5 5) 2 = 6 := by
  decide

end DiscreteTime7VL_AssociatorAlgebra
