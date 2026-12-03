namespace DiscreteTime7VL_AssociatorAlgebra

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

def associatorZ (eps a b c : Nat) : Int :=
  (mulSym eps (mulSym eps a b) c : Int) - (mulSym eps a (mulSym eps b c) : Int)

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp [absDiff]; split <;> split <;> omega

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  dsimp [mulSym]; rw [Nat.mul_comm a b, absDiff_comm a b]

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
  rw [h1, h2]; omega

theorem associatorZ_diag_zero (eps a b : Nat) :
    associatorZ eps a b a = 0 := by
  dsimp [associatorZ]; rw [mulSym_flexible]; omega

theorem mulSym2_ge_self_of_ge {x y : Nat} (hx : x ≥ 2) (hxy : x ≥ y) :
    mulSym 2 x y ≥ x := by
  dsimp [mulSym, absDiff]; split
  · by_cases hy2 : y ≥ 2
    · have hm : x * y ≥ x * 2 := Nat.mul_le_mul_left x hy2
      omega
    · omega
  · omega

private theorem nat_sub_eq_of_int {X Y Z : Nat} (h : (X : Int) - (Y : Int) = (Z : Int)) :
    X - Y = Z := by
  omega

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
  have h_ab : mulSym 2 a b = a * b + 2 * (a - b) := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_bc : mulSym 2 b c = b * c + 2 * (b - c) := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_lhs : mulSym 2 (mulSym 2 a b) c =
      mulSym 2 a b * c + 2 * (mulSym 2 a b - c) := by
    dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_rhs : mulSym 2 a (mulSym 2 b c) =
      a * mulSym 2 b c + 2 * (a - mulSym 2 b c) := by
    dsimp [mulSym, absDiff]; split; · rfl; · omega
  rw [h_lhs, h_rhs, h_ab, h_bc]
  apply nat_sub_eq_of_int
  have habZ : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := Int.ofNat_sub ha_ge_b
  have hbcZ : ((b - c : Nat) : Int) = (b : Int) - (c : Int) := Int.ofNat_sub hbc
  have h1Z : ((a * b + 2 * (a - b) - c : Nat) : Int) =
      ((a * b + 2 * (a - b) : Nat) : Int) - (c : Int) := Int.ofNat_sub (by omega)
  have h2Z : ((a - (b * c + 2 * (b - c)) : Nat) : Int) =
      (a : Int) - ((b * c + 2 * (b - c) : Nat) : Int) := Int.ofNat_sub (by omega)
  have h3Z : ((2 * (a * c) + a - 3 * c : Nat) : Int) =
      ((2 * (a * c) + a : Nat) : Int) - ((3 * c : Nat) : Int) := by
    apply Int.ofNat_sub
    have hm := Nat.mul_le_mul_right c ha2
    have hm2 : a * c ≥ 2 * c := by rw [Nat.mul_comm 2 c]; exact hm
    omega
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at habZ hbcZ h1Z h2Z h3Z ⊢
  rw [h1Z, h2Z, h3Z]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [habZ, hbcZ]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have hcomm1 : (b : Int) * (a : Int) = (a : Int) * (b : Int) := Int.mul_comm _ _
  have hcomm2 : (c : Int) * (a : Int) = (a : Int) * (c : Int) := Int.mul_comm _ _
  have hcomm3 : (c : Int) * (b : Int) = (b : Int) * (c : Int) := Int.mul_comm _ _
  have h2ac : (2 : Int) * ((a : Int) * (c : Int)) = (a : Int) * ((2 : Int) * (c : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 (a : Int), Int.mul_assoc]
  have h2ab : (2 : Int) * ((a : Int) * (b : Int)) = (a : Int) * ((2 : Int) * (b : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 (a : Int), Int.mul_assoc]
  have h2bc : (2 : Int) * ((b : Int) * (c : Int)) = (b : Int) * ((2 : Int) * (c : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 (b : Int), Int.mul_assoc]
  rw [h2ac, h2ab, h2bc]
  omega

theorem associator_strictly_positive_asymptotic (a b c : Nat)
    (hb : b ≥ 2) (hbc : b ≥ c) (habc : a ≥ mulSym 2 b c) :
    mulSym 2 (mulSym 2 a b) c > mulSym 2 a (mulSym 2 b c) := by
  have hform := associator_closed_form_asymptotic a b c hb hbc habc
  have ha_ge_b : a ≥ b := Nat.le_trans (mulSym2_ge_self_of_ge hb hbc) habc
  have ha2 : a ≥ 2 := Nat.le_trans hb ha_ge_b
  have hac_prod_ge : a * c ≥ 2 * c := by
    have hm := Nat.mul_le_mul_right c ha2
    rw [Nat.mul_comm 2 c]; exact hm
  omega

theorem left_alternativity_exact_defect (a c : Nat) (hc : c ≥ 2) (hac : a ≥ c + 2) :
    mulSym 2 a (mulSym 2 a c) - mulSym 2 (mulSym 2 a a) c =
      2 * (a - 2) * (a - c - 2) := by
  have ha2 : a ≥ 2 := by omega
  have h_aa : mulSym 2 a a = a * a := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_ac : mulSym 2 a c = a * c + 2 * (a - c) := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_ac_ge_a : a * c + 2 * (a - c) ≥ a := by
    have hm : a * c ≥ a * 2 := Nat.mul_le_mul_left a hc
    omega
  have h_aa_ge_c : a * a ≥ c := by
    have hm : a * a ≥ a * 2 := Nat.mul_le_mul_left a ha2
    omega
  have h_aa_ge_ac : a * a ≥ a * c + 2 * (a - c) := by
    have hsplit : a = c + (a - c) := by omega
    have hmul : a * a = a * c + a * (a - c) := by
      calc a * a = a * (c + (a - c)) := by rw [← hsplit]
        _ = a * c + a * (a - c) := Nat.mul_add a c (a - c)
    have hm : a * (a - c) ≥ 2 * (a - c) := by
      have h1 := Nat.mul_le_mul_right (a - c) ha2
      rw [Nat.mul_comm 2 (a - c)]; exact h1
    omega
  have h_lhs : mulSym 2 (mulSym 2 a a) c = a * a * c + 2 * (a * a - c) := by
    rw [h_aa]; dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_rhs : mulSym 2 a (mulSym 2 a c) =
      a * (a * c + 2 * (a - c)) + 2 * (a * c + 2 * (a - c) - a) := by
    rw [h_ac]; dsimp [mulSym, absDiff]; split; · omega; · rfl
  rw [h_lhs, h_rhs]
  apply nat_sub_eq_of_int
  have hacZ : ((a - c : Nat) : Int) = (a : Int) - (c : Int) := Int.ofNat_sub (by omega)
  have h1Z : ((a * c + 2 * (a - c) - a : Nat) : Int) =
      ((a * c + 2 * (a - c) : Nat) : Int) - (a : Int) := Int.ofNat_sub h_ac_ge_a
  have h2Z : ((a * a - c : Nat) : Int) = ((a * a : Nat) : Int) - (c : Int) :=
    Int.ofNat_sub h_aa_ge_c
  have ha2Z : ((a - 2 : Nat) : Int) = (a : Int) - 2 := Int.ofNat_sub ha2
  have hac2Z : ((a - c - 2 : Nat) : Int) = (a : Int) - (c : Int) - 2 := Int.ofNat_sub (by omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hacZ h1Z h2Z ha2Z hac2Z ⊢
  rw [h1Z, h2Z, ha2Z, hac2Z]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hacZ]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h2ac : (2 : Int) * ((a : Int) * (c : Int)) = (a : Int) * ((2 : Int) * (c : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 (a : Int), Int.mul_assoc]
  have h2aa : (2 : Int) * ((a : Int) * (a : Int)) = (a : Int) * ((2 : Int) * (a : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 (a : Int), Int.mul_assoc]
  rw [h2ac, h2aa]
  omega

theorem associator_concrete_witnesses :
    mulSym 2 (mulSym 2 10 3) 2 - mulSym 2 10 (mulSym 2 3 2) = 88 ∧
    mulSym 2 5 (mulSym 2 5 2) - mulSym 2 (mulSym 2 5 5) 2 = 6 := by
  decide

end DiscreteTime7VL_AssociatorAlgebra
