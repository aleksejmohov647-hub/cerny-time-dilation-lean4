def chiNum : Int := 16
def chiDen : Int := 15
def markovNorm : Int := 240
def pellU : Int := 31
def pellW : Int := 2

def intervalSq (t x y z : Int) : Int :=
  chiNum * (t * t) - chiDen * (x * x + y * y + z * z)

def boostX (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t - 30 * x, -32 * t + 31 * x, y, z)

def boostXInv (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t + 30 * x, 32 * t + 31 * x, y, z)

private theorem mul4_rearr1 (a b t x : Int) : (a * t) * (b * x) = (a * b) * (t * x) := by
  calc (a * t) * (b * x)
      = a * (t * (b * x)) := Int.mul_assoc a t (b * x)
    _ = a * ((t * b) * x) := by rw [← Int.mul_assoc t b x]
    _ = a * ((b * t) * x) := by rw [Int.mul_comm t b]
    _ = a * (b * (t * x)) := by rw [Int.mul_assoc b t x]
    _ = (a * b) * (t * x) := (Int.mul_assoc a b (t * x)).symm

private theorem mul4_rearr2 (a b t x : Int) : (b * x) * (a * t) = (a * b) * (t * x) := by
  rw [Int.mul_comm (b * x) (a * t)]
  exact mul4_rearr1 a b t x

private theorem sq_lin_diff (a b t x : Int) :
    (a * t - b * x) * (a * t - b * x) =
      (a * a) * (t * t) - 2 * ((a * b) * (t * x)) + (b * b) * (x * x) := by
  have hexp : (a * t - b * x) * (a * t - b * x) =
      (a * t) * (a * t) - (a * t) * (b * x) - (b * x) * (a * t) + (b * x) * (b * x) := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  rw [hexp, mul4_rearr1 a a t t, mul4_rearr1 a b t x, mul4_rearr2 a b t x, mul4_rearr1 b b x x]
  have h2 : 2 * ((a * b) * (t * x)) = (a * b) * (t * x) + (a * b) * (t * x) := by
    have : (2 : Int) = 1 + 1 := rfl
    rw [this, Int.add_mul, Int.one_mul]
  rw [h2]
  omega

private theorem sq_lin_neg_add (a b t x : Int) :
    (-a * t + b * x) * (-a * t + b * x) =
      (a * a) * (t * t) - 2 * ((a * b) * (t * x)) + (b * b) * (x * x) := by
  have hrew : -a * t + b * x = b * x - a * t := by
    have : -a * t = -(a * t) := Int.neg_mul a t
    rw [this]
    omega
  rw [hrew, sq_lin_diff b a x t]
  have hcomm1 : (b * a) * (x * t) = (a * b) * (t * x) := by
    rw [Int.mul_comm b a, Int.mul_comm x t]
  rw [hcomm1]
  omega

private theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  exact Int.mul_le_mul hab hab ha hb

theorem hypothesis_discrete_lorentz_invariance (t x y z : Int) :
    (pellU * pellU - markovNorm * (pellW * pellW) = 1) ∧
    (let (t', x', y', z') := boostX t x y z
     intervalSq t' x' y' z' = intervalSq t x y z ∧
     boostXInv t' x' y' z' = (t, x, y, z)) ∧
    (t > 0 → 16 * (t * t) ≥ 15 * (x * x) → 31 * t - 30 * x > 0) := by
  refine ⟨by decide, ?_, ?_⟩
  · dsimp [boostX, boostXInv, intervalSq, chiNum, chiDen]
    refine ⟨?_, ?_⟩
    · rw [sq_lin_diff 31 30 t x, sq_lin_neg_add 32 31 t x]
      simp only [Int.mul_add, Int.mul_sub]
      omega
    · congr 1
      · simp only [Int.mul_sub, Int.mul_add]; omega
      · congr 1
        simp only [Int.mul_sub, Int.mul_add]; omega
  · intro ht hcausal
    by_cases hsign : x ≤ 0
    · omega
    · by_cases hfut : 31 * t - 30 * x > 0
      · exact hfut
      · exfalso
        have h31 : 31 * t ≤ 30 * x := by omega
        have hsq : (31 * t) * (31 * t) ≤ (30 * x) * (30 * x) := int_sq_le_sq (by omega) h31
        rw [mul4_rearr1 31 31 t t, mul4_rearr1 30 30 x x] at hsq
        have ht2 : 1 * 1 ≤ t * t := int_sq_le_sq (by omega) (by omega)
        omega
