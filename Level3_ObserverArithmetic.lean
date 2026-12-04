namespace Level3_ObserverArithmetic

open Level0_Difference

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

def obsMul (a b : Nat) : Nat :=
  mulSym derivedFrictionQuantum a b

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp [absDiff]; split <;> split <;> omega

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  dsimp [mulSym]; rw [Nat.mul_comm a b, absDiff_comm a b]

theorem mulSym_flexible (eps a b : Nat) :
    mulSym eps (mulSym eps a b) a = mulSym eps a (mulSym eps b a) := by
  rw [mulSym_comm eps b a, mulSym_comm eps (mulSym eps a b) a]

theorem mulSym_triple_mirror (eps a b c : Nat) :
    mulSym eps (mulSym eps c b) a = mulSym eps a (mulSym eps b c) := by
  rw [mulSym_comm eps c b, mulSym_comm eps (mulSym eps b c) a]

private theorem absDiff_of_ge {a b : Nat} (hab : a ≥ b) : absDiff a b = a - b := by
  dsimp [absDiff]; split <;> omega

theorem mulSym_shift_ge {eps a b : Nat} (hab : a ≥ b) (hae : a ≥ eps) :
    mulSym eps a b = (a - eps) * (b + eps) + eps * eps := by
  dsimp [mulSym]
  rw [absDiff_of_ge hab]
  have hL : eps * (a - b) = eps * a - eps * b := Nat.mul_sub_left_distrib eps a b
  rw [hL]
  simp only [Nat.mul_comm eps a]
  have hR : (a - eps) * (b + eps) + eps * eps = a * b + (a * eps - eps * b) := by
    have e1 : (a - eps) * (b + eps) = a * (b + eps) - eps * (b + eps) :=
      Nat.sub_mul a eps (b + eps)
    rw [e1, Nat.mul_add, Nat.mul_add]
    have hge1 : eps * eps ≤ a * eps := Nat.mul_le_mul_right eps hae
    have hge2 : eps * b ≤ a * eps := by
      calc eps * b ≤ eps * a := Nat.mul_le_mul_left eps hab
        _ = a * eps := Nat.mul_comm eps a
    omega
  rw [hR]

theorem unique_friction_quantum_threshold :
    (∀ eps : Nat, eps ≥ 1 → (mulSym eps eps eps = 4 ↔ eps = 2)) ∧
    (∀ u v : Nat, u ≥ v → obsMul (u + 2) (v + 2) = u * (v + 4) + 4) := by
  refine ⟨?_, ?_⟩
  · intro eps heps
    dsimp [mulSym, absDiff]
    split <;> constructor <;> intro h <;> nlinarith
  · intro u v huv
    change mulSym 2 (u + 2) (v + 2) = u * (v + 4) + 4
    have h := mulSym_shift_ge (eps := 2) (a := u + 2) (b := v + 2) (by omega) (by omega)
    have hsub : u + 2 - 2 = u := by omega
    have hadd : v + 2 + 2 = v + 4 := by omega
    rw [hsub, hadd] at h
    exact h
