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

private theorem ofNat_add_id (x y : Nat) : Int.ofNat (x + y) = Int.ofNat x + Int.ofNat y := by
  omega

private theorem ofNat_mul_id (x y : Nat) : Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := by
  induction y with
  | zero => simp
  | succ k ih =>
    have hmul : x * (k + 1) = x * k + x := Nat.mul_succ x k
    rw [hmul, ofNat_add_id, ih]
    have hsucc : Int.ofNat (k + 1) = Int.ofNat k + 1 := by omega
    rw [hsucc, Int.mul_add, Int.mul_one]

private theorem nat_sub_eq_of_int {X Y Z : Nat}
    (h : Int.ofNat X - Int.ofNat Y = Int.ofNat Z) : X - Y = Z := by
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
    dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_bc : mulSym 2 b c = b * c + 2 * (b - c) := by
    dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_ab_ge_c' : a * b + 2 * (a - b) ≥ c := by rwa [← h_ab]
  have habc' : a ≥ b * c + 2 * (b - c) := by rwa [← h_bc]
  have h_lhs : mulSym 2 (mulSym 2 a b) c =
      (a * b + 2 * (a - b)) * c + 2 * (a * b + 2 * (a - b) - c) := by
    rw [h_ab]; dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_rhs : mulSym 2 a (mulSym 2 b c) =
      a * (b * c + 2 * (b - c)) + 2 * (a - (b * c + 2 * (b - c))) := by
    rw [h_bc]; dsimp [mulSym, absDiff]; split; · rfl; · omega
  rw [h_lhs, h_rhs]
  apply nat_sub_eq_of_int
  have habZ : Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := Int.ofNat_sub ha_ge_b
  have hbcZ : Int.ofNat (b - c) = Int.ofNat b - Int.ofNat c := Int.ofNat_sub hbc
  have h1Z : Int.ofNat (a * b + 2 * (a - b) - c) =
      Int.ofNat a * Int.ofNat b + Int.ofNat 2 * (Int.ofNat a - Int.ofNat b) - Int.ofNat c := by
    rw [Int.ofNat_sub h_ab_ge_c']; simp only [ofNat_add_id, ofNat_mul_id, habZ]
  have h2Z : Int.ofNat (a - (b * c + 2 * (b - c))) =
      Int.ofNat a - (Int.ofNat b * Int.ofNat c + Int.ofNat 2 * (Int.ofNat b - Int.ofNat c)) := by
    rw [Int.ofNat_sub habc']; simp only [ofNat_add_id, ofNat_mul_id, hbcZ]
  have h3Z : Int.ofNat (2 * (a * c) + a - 3 * c) =
      Int.ofNat 2 * (Int.ofNat a * Int.ofNat c) + Int.ofNat a - Int.ofNat 3 * Int.ofNat c := by
    have hge3 : 2 * (a * c) + a ≥ 3 * c := by
      have hm : 2 * c ≤ a * c := Nat.mul_le_mul_right c ha2
      omega
    rw [Int.ofNat_sub hge3]; simp only [ofNat_add_id, ofNat_mul_id]
  simp only [ofNat_add_id, ofNat_mul_id]
  rw [h1Z, h2Z, h3Z, habZ, hbcZ]
  have hn2 : Int.ofNat 2 = 2 := rfl
  have hn3 : Int.ofNat 3 = 3 := rfl
  rw [hn2, hn3]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h2ab : Int.ofNat a * (2 * Int.ofNat b) = 2 * (Int.ofNat a * Int.ofNat b) :=
    Int.mul_left_comm (Int.ofNat a) 2 (Int.ofNat b)
  have h2ac : Int.ofNat a * (2 * Int.ofNat c) = 2 * (Int.ofNat a * Int.ofNat c) :=
    Int.mul_left_comm (Int.ofNat a) 2 (Int.ofNat c)
  rw [h2ab, h2ac]
  omega

theorem associator_strictly_positive_asymptotic (a b c : Nat)
    (hb : b ≥ 2) (hbc : b ≥ c) (habc : a ≥ mulSym 2 b c) :
    mulSym 2 (mulSym 2 a b) c > mulSym 2 a (mulSym 2 b c) := by
  have hform := associator_closed_form_asymptotic a b c hb hbc habc
  have ha_ge_b : a ≥ b := Nat.le_trans (mulSym2_ge_self_of_ge hb hbc) habc
  have ha2 : a ≥ 2 := Nat.le_trans hb ha_ge_b
  have hac_prod_ge : 2 * c ≤ a * c := Nat.mul_le_mul_right c ha2
  omega

theorem left_alternativity_exact_defect (a c : Nat) (hc : c ≥ 2) (hac : a ≥ c) :
    mulSym 2 a (mulSym 2 a c) - mulSym 2 (mulSym 2 a a) c =
      2 * (a - c) := by
  have ha2 : a ≥ 2 := Nat.le_trans hc hac
  have h_aa : mulSym 2 a a = a * a := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_ac : mulSym 2 a c = a * c + 2 * (a - c) := by
    dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_ac_ge_a : a * c + 2 * (a - c) ≥ a := by
    have hm : a * c ≥ a * 2 := Nat.mul_le_mul_left a hc
    omega
  have h_aa_ge_c : a * a ≥ c := by
    have hm : a * a ≥ a * 2 := Nat.mul_le_mul_left a ha2
    omega
  have h_lhs : mulSym 2 (mulSym 2 a a) c = a * a * c + 2 * (a * a - c) := by
    rw [h_aa]; dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_rhs : mulSym 2 a (mulSym 2 a c) =
      a * (a * c + 2 * (a - c)) + 2 * (a * c + 2 * (a - c) - a) := by
    rw [h_ac]; dsimp [mulSym, absDiff]; split <;> omega
  rw [h_lhs, h_rhs]
  apply nat_sub_eq_of_int
  have hacZ : Int.ofNat (a - c) = Int.ofNat a - Int.ofNat c := Int.ofNat_sub hac
  have h1Z : Int.ofNat (a * c + 2 * (a - c) - a) =
      Int.ofNat a * Int.ofNat c + Int.ofNat 2 * (Int.ofNat a - Int.ofNat c) - Int.ofNat a := by
    rw [Int.ofNat_sub h_ac_ge_a]; simp only [ofNat_add_id, ofNat_mul_id, hacZ]
  have h2Z : Int.ofNat (a * a - c) = Int.ofNat a * Int.ofNat a - Int.ofNat c := by
    rw [Int.ofNat_sub h_aa_ge_c]; simp only [ofNat_mul_id]
  simp only [ofNat_add_id, ofNat_mul_id]
  rw [h1Z, h2Z, hacZ]
  have hn2 : Int.ofNat 2 = 2 := rfl
  rw [hn2]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h2ac : Int.ofNat a * (2 * Int.ofNat c) = 2 * (Int.ofNat a * Int.ofNat c) :=
    Int.mul_left_comm (Int.ofNat a) 2 (Int.ofNat c)
  have h2aa : Int.ofNat a * (2 * Int.ofNat a) = 2 * (Int.ofNat a * Int.ofNat a) :=
    Int.mul_left_comm (Int.ofNat a) 2 (Int.ofNat a)
  rw [h2ac, h2aa]
  omega

theorem associator_concrete_witnesses :
    mulSym 2 (mulSym 2 10 3) 2 - mulSym 2 10 (mulSym 2 3 2) = 88 ∧
    mulSym 2 5 (mulSym 2 5 2) - mulSym 2 (mulSym 2 5 5) 2 = 6 ∧
    mulSym 2 6 (mulSym 2 6 2) - mulSym 2 (mulSym 2 6 6) 2 = 8 := by
  decide

end DiscreteTime7VL_AssociatorAlgebra
