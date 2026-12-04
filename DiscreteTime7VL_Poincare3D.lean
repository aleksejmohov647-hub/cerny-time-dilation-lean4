/-!
  DiscreteTime7VL_Poincare3D.lean
  7VL: Полная дискретная группа Лоренца на решётке Z^(3,1):
  1. Дискретные 3D-вращения (генераторы группы октаэдра O_h порядка 48 = |U(Ĩ_4)|),
     сохраняющие пространственную норму x^2 + y^2 + z^2 и интервал Минковского 16*t^2 - 15*r^2.
  2. Ортогональные бусты B_x, B_y и B_z вдоль всех трёх пространственных осей,
     порождённые уравнением Пелля u^2 - 240*w^2 = 1 и сопряжением 3D-вращениями.
  3. Дискретная прецессия Томаса (вращение Вигнера): некоммутативность неколлинеарных бустов
     (B_x ∘ B_y ≠ B_y ∘ B_x) при строгой инвариантности интервала Минковского.

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL_Poincare3D

/-! ### 1. Метрика наблюдателя 16*t^2 - 15*(x^2 + y^2 + z^2) -/

def chiNum : Int := 16
def chiDen : Int := 15

def spatialNormSq (x y z : Int) : Int :=
  x * x + y * y + z * z

def intervalSq (t x y z : Int) : Int :=
  chiNum * (t * t) - chiDen * spatialNormSq x y z

/-! ### 2. Дискретные 3D-вращения пространства (группа O_h порядка 48 = |U(Ĩ_4)|) -/

/-- Поворот на 90° вокруг оси z: (t, x, y, z) ↦ (t, -y, x, z) -/
def rotZ90 (t x y z : Int) : Int × Int × Int × Int :=
  (t, -y, x, z)

/-- Обратный поворот на -90° вокруг оси z: (t, x, y, z) ↦ (t, y, -x, z) -/
def rotZ90Inv (t x y z : Int) : Int × Int × Int × Int :=
  (t, y, -x, z)

/-- Поворот на 90° вокруг оси x: (t, x, y, z) ↦ (t, x, -z, y) -/
def rotX90 (t x y z : Int) : Int × Int × Int × Int :=
  (t, x, -z, y)

/-- Обратный поворот на -90° вокруг оси x: (t, x, y, z) ↦ (t, x, z, -y) -/
def rotX90Inv (t x y z : Int) : Int × Int × Int × Int :=
  (t, x, z, -y)

/-- Теорема 1 (Инвариантность 3D-нормы и интервала Минковского при дискретных вращениях):
    Генераторы группы вращений куба строго сохраняют пространственную сферу
    и релятивистский интервал для всех (t, x, y, z) ∈ Z^4. -/
theorem rotZ90_preserves_interval (t x y z : Int) :
    let (t', x', y', z') := rotZ90 t x y z
    spatialNormSq x' y' z' = spatialNormSq x y z ∧
    intervalSq t' x' y' z' = intervalSq t x y z := by
  dsimp [rotZ90, spatialNormSq, intervalSq]
  have hneg : (-y) * (-y) = y * y := Int.neg_mul_neg y y
  rw [hneg]
  refine ⟨by omega, by omega⟩

theorem rotX90_preserves_interval (t x y z : Int) :
    let (t', x', y', z') := rotX90 t x y z
    spatialNormSq x' y' z' = spatialNormSq x y z ∧
    intervalSq t' x' y' z' = intervalSq t x y z := by
  dsimp [rotX90, spatialNormSq, intervalSq]
  have hneg : (-z) * (-z) = z * z := Int.neg_mul_neg z z
  rw [hneg]
  refine ⟨by omega, by omega⟩

/-- Некоммутативность 3D-вращений (SO(3; Z) неабелева), 4-тактная периодичность и обратимость -/
theorem rotations_3D_group_laws (t x y z : Int) :
    rotZ90 1 1 0 0 ≠ rotX90 1 1 0 0 ∧
    (let s1 := rotZ90 t x y z
     let s2 := rotZ90 s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
     let s3 := rotZ90 s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
     let s4 := rotZ90 s3.1 s3.2.1 s3.2.2.1 s3.2.2.2
     s4 = (t, x, y, z)) ∧
    (let r1 := rotZ90 t x y z
     rotZ90Inv r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 = (t, x, y, z)) ∧
    (let r2 := rotX90 t x y z
     rotX90Inv r2.1 r2.2.1 r2.2.2.1 r2.2.2.2 = (t, x, y, z)) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · dsimp [rotZ90]
    congr 1
    · congr 1
      · simp only [Int.neg_neg]
      · congr 1
        simp only [Int.neg_neg]
  · dsimp [rotZ90, rotZ90Inv]
    congr 1
    congr 1
    simp only [Int.neg_neg]
  · dsimp [rotX90, rotX90Inv]
    congr 1
    congr 1
    congr 1
    simp only [Int.neg_neg]

/-! ### 3. Вспомогательные леммы для ортогональных бустов Лоренца -/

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

/-! ### 4. Ортогональные бусты B_x, B_y, B_z, ковариантность сопряжения и прецессия Томаса -/

/-- Дискретный буст вдоль оси x (u = 31, w = 2) -/
def boostX (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t - 30 * x, -32 * t + 31 * x, y, z)

/-- Дискретный буст вдоль оси y -/
def boostY (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t - 30 * y, x, -32 * t + 31 * y, z)

/-- Дискретный буст вдоль оси z -/
def boostZ (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t - 30 * z, x, y, -32 * t + 31 * z)

/-- Теорема 2 (Алгебраическая ковариантность бустов при 3D-вращениях):
    Бусты вдоль осей y и z строго порождаются сопряжением базового буста B_x
    дискретными вращениями: B_y = R_z ∘ B_x ∘ R_z^(-1) и B_z = R_x ∘ B_y ∘ R_x^(-1). -/
theorem boosts_generated_by_rotation_conjugation (t x y z : Int) :
    (let p1 := rotZ90Inv t x y z
     let p2 := boostX p1.1 p1.2.1 p1.2.2.1 p1.2.2.2
     rotZ90 p2.1 p2.2.1 p2.2.2.1 p2.2.2.2 = boostY t x y z) ∧
    (let q1 := rotX90Inv t x y z
     let q2 := boostY q1.1 q1.2.1 q1.2.2.1 q1.2.2.2
     rotX90 q2.1 q2.2.1 q2.2.2.1 q2.2.2.2 = boostZ t x y z) := by
  refine ⟨?_, ?_⟩
  · dsimp [rotZ90Inv, boostX, rotZ90, boostY]
    congr 1
    · have h1 : 30 * -x = -(30 * x) := Int.mul_neg 30 x
      rw [h1]
      omega
    · congr 1
      · simp only [Int.neg_neg]
      · congr 1
        have h2 : 31 * -x = -(31 * x) := Int.mul_neg 31 x
        rw [h2]
        omega
  · dsimp [rotX90Inv, boostY, rotX90, boostZ]
    congr 1
    · have h1 : 30 * -y = -(30 * y) := Int.mul_neg 30 y
      rw [h1]
      omega
    · congr 1
      congr 1
      · simp only [Int.neg_neg]
      · have h2 : 31 * -y = -(31 * y) := Int.mul_neg 31 y
        rw [h2]
        omega

theorem boostX_preserves_interval (t x y z : Int) :
    let (t', x', y', z') := boostX t x y z
    intervalSq t' x' y' z' = intervalSq t x y z := by
  dsimp [boostX, intervalSq, spatialNormSq, chiNum, chiDen]
  rw [sq_lin_diff 31 30 t x, sq_lin_neg_add 32 31 t x]
  simp only [Int.mul_add, Int.mul_sub]
  omega

theorem boostY_preserves_interval (t x y z : Int) :
    let (t', x', y', z') := boostY t x y z
    intervalSq t' x' y' z' = intervalSq t x y z := by
  dsimp [boostY, intervalSq, spatialNormSq, chiNum, chiDen]
  rw [sq_lin_diff 31 30 t y, sq_lin_neg_add 32 31 t y]
  simp only [Int.mul_add, Int.mul_sub]
  omega

theorem boostZ_preserves_interval (t x y z : Int) :
    let (t', x', y', z') := boostZ t x y z
    intervalSq t' x' y' z' = intervalSq t x y z := by
  dsimp [boostZ, intervalSq, spatialNormSq, chiNum, chiDen]
  rw [sq_lin_diff 31 30 t z, sq_lin_neg_add 32 31 t z]
  simp only [Int.mul_add, Int.mul_sub]
  omega

/-- Теорема 3 (Полная инвариантность композиции неколлинеарных бустов и прецессия Томаса):
    1. Последовательное применение ортогональных бустов B_y ∘ B_x строго сохраняет интервал
       для всех (t, x, y, z) ∈ Z^4.
    2. Операторы B_x и B_y не коммутируют (B_y(B_x(e)) ≠ B_x(B_y(e))), порождая
       нетривиальное пространственное вращение Вигнера — Томаса. -/
theorem noncollinear_boosts_thomas_precession (t x y z : Int) :
    (let (t1, x1, y1, z1) := boostX t x y z
     let (t2, x2, y2, z2) := boostY t1 x1 y1 z1
     intervalSq t2 x2 y2 z2 = intervalSq t x y z) ∧
    (let p1 := boostX 1 0 0 0
     let p2 := boostY 1 0 0 0
     boostY p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 ≠ boostX p2.1 p2.2.1 p2.2.2.1 p2.2.2.2) := by
  refine ⟨?_, by decide⟩
  dsimp
  have h1 := boostX_preserves_interval t x y z
  dsimp at h1
  have h2 := boostY_preserves_interval (31 * t - 30 * x) (-32 * t + 31 * x) y z
  dsimp at h2
  exact h2.trans h1

end DiscreteTime7VL_Poincare3D
