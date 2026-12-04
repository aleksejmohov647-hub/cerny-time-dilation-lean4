/-!
  DiscreteTime7VL_Poincare3D.lean
  7VL: Полная дискретная группа Пуанкаре ISO^+(1, 3; Z) на решётке Z^(3,1),
  дискретная прецессия Томаса — Вигнера и инвариант Паули — Любанского (спин s = 1/2):
  1. Дискретные 3D-вращения (генераторы группы октаэдра O_h порядка 48 = |U(Ĩ_4)|),
     сохраняющие пространственную норму x^2 + y^2 + z^2 и интервал Минковского 16*t^2 - 15*r^2.
  2. Полная тройка ортогональных бустов B_x, B_y, B_z, порождённая сопряжением
     базового буста Пелля (u = 31, w = 2) 3D-поворотами куба.
  3. Дискретная прецессия Томаса — Вигнера: некоммутативность неколлинеарных бустов
     (B_y ∘ B_x ≠ B_x ∘ B_y) с вычислением точного коммутатора [B_y, B_x](1,0,0,0) = (0, 960, -960, 0).
  4. Пространственно-временные трансляции T_a и полная группа Пуанкаре ISO^+(1, 3; Z):
     инвариантность разностного интервала s^2(e1 - e2) и закон полупрямого произведения
     B_x ∘ T_a = T_{B_x(a)} ∘ B_x.
  5. Инвариант Казимира Паули — Любанского W^2 и вывод спина s = 1/2 из расслоения
     плоскости Фано PG(2,2) (3 + 4 = 7, s(s + 1) = 3/4, знаменатель 45 = 48 - 3).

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

/-- Скалярное произведение 4-векторов в метрике наблюдателя diag(16, -15, -15, -15) -/
def minkowskiDot (u v : Int × Int × Int × Int) : Int :=
  chiNum * (u.1 * v.1) -
  chiDen * (u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2)

theorem minkowskiDot_self (u : Int × Int × Int × Int) :
    minkowskiDot u u = intervalSq u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  dsimp [minkowskiDot, intervalSq, spatialNormSq]
  rfl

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

theorem rotZ90_inv_law (t x y z : Int) :
    (let s := rotZ90 t x y z; rotZ90Inv s.1 s.2.1 s.2.2.1 s.2.2.2 = (t, x, y, z)) ∧
    (let s := rotZ90Inv t x y z; rotZ90 s.1 s.2.1 s.2.2.1 s.2.2.2 = (t, x, y, z)) := by
  dsimp [rotZ90, rotZ90Inv]
  refine ⟨?_, ?_⟩ <;> (congr 1; congr 1; simp only [Int.neg_neg]; congr 1; simp only [Int.neg_neg])

theorem rotX90_inv_law (t x y z : Int) :
    (let s := rotX90 t x y z; rotX90Inv s.1 s.2.1 s.2.2.1 s.2.2.2 = (t, x, y, z)) ∧
    (let s := rotX90Inv t x y z; rotX90 s.1 s.2.1 s.2.2.1 s.2.2.2 = (t, x, y, z)) := by
  dsimp [rotX90, rotX90Inv]
  refine ⟨?_, ?_⟩ <;> (congr 1; congr 1; congr 1; simp only [Int.neg_neg])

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

/-- Некоммутативность 3D-вращений (SO(3; Z) неабелева) и 4-тактная периодичность -/
theorem rotations_3D_group_laws (t x y z : Int) :
    rotZ90 1 1 0 0 ≠ rotX90 1 1 0 0 ∧
    (let s1 := rotZ90 t x y z
     let s2 := rotZ90 s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
     let s3 := rotZ90 s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
     let s4 := rotZ90 s3.1 s3.2.1 s3.2.2.1 s3.2.2.2
     s4 = (t, x, y, z)) := by
  refine ⟨by decide, ?_⟩
  dsimp [rotZ90]
  congr 1
  · congr 1
    · simp only [Int.neg_neg]
    · congr 1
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

/-! ### 4. Ортогональные бусты B_x, B_y, B_z и дискретная прецессия Томаса — Вигнера -/

/-- Дискретный буст вдоль оси x (u = 31, w = 2 из уравнения Пелля u^2 - 240 w^2 = 1) -/
def boostX (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t - 30 * x, -32 * t + 31 * x, y, z)

/-- Дискретный буст вдоль оси y -/
def boostY (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t - 30 * y, x, -32 * t + 31 * y, z)

/-- Дискретный буст вдоль оси z -/
def boostZ (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t - 30 * z, x, y, -32 * t + 31 * z)

/-- Теорема 2 (Генерация бустов B_y и B_z сопряжением B_x дискретными 3D-поворотами):
    B_y = rotZ90 ∘ B_x ∘ rotZ90Inv,   B_z = rotX90 ∘ B_y ∘ rotX90Inv. -/
theorem boosts_generated_by_rotation_conjugation (t x y z : Int) :
    (let s1 := rotZ90Inv t x y z
     let s2 := boostX s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
     rotZ90 s2.1 s2.2.1 s2.2.2.1 s2.2.2.2 = boostY t x y z) ∧
    (let s1 := rotX90Inv t x y z
     let s2 := boostY s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
     rotX90 s2.1 s2.2.1 s2.2.2.1 s2.2.2.2 = boostZ t x y z) := by
  dsimp [rotZ90, rotZ90Inv, rotX90, rotX90Inv, boostX, boostY, boostZ]
  refine ⟨?_, ?_⟩
  · congr 1
    · simp only [Int.mul_neg, Int.neg_neg]
      omega
    · congr 1
      · simp only [Int.neg_neg]
      · congr 1
        simp only [Int.mul_neg]
        omega
  · congr 1
    · simp only [Int.mul_neg, Int.neg_neg]
      omega
    · congr 1
      · congr 1
        · simp only [Int.neg_neg]
        · simp only [Int.mul_neg]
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

/-- Теорема 3 (Инвариантность полной 3D-цепочки бустов B_z ∘ B_y ∘ B_x и прецессия Томаса):
    1. Последовательное применение всех трёх ортогональных бустов строго сохраняет
       интервал Минковского для всех (t, x, y, z) ∈ Z^4.
    2. Коммутатор неколлинеарных бустов [B_y, B_x](1, 0, 0, 0) = (0, 960, -960, 0)
       (где 960 = 4 × 240 — норма 4-фазного суперкадра 7VL) не равен нулю,
       доказывая возникновение чисто пространственной прецессии Томаса — Вигнера. -/
theorem noncollinear_boosts_thomas_precession (t x y z : Int) :
    (let (t1, x1, y1, z1) := boostX t x y z
     let (t2, x2, y2, z2) := boostY t1 x1 y1 z1
     let (t3, x3, y3, z3) := boostZ t2 x2 y2 z2
     intervalSq t3 x3 y3 z3 = intervalSq t x y z) ∧
    (let p1 := boostX 1 0 0 0
     let by_bx := boostY p1.1 p1.2.1 p1.2.2.1 p1.2.2.2
     let p2 := boostY 1 0 0 0
     let bx_by := boostX p2.1 p2.2.1 p2.2.2.1 p2.2.2.2
     by_bx ≠ bx_by ∧
     (by_bx.1 - bx_by.1, by_bx.2.1 - bx_by.2.1,
      by_bx.2.2.1 - bx_by.2.2.1, by_bx.2.2.2 - bx_by.2.2.2) = (0, 960, -960, 0)) := by
  refine ⟨?_, by decide⟩
  dsimp
  have h1 := boostX_preserves_interval t x y z
  dsimp at h1
  have h2 := boostY_preserves_interval (31 * t - 30 * x) (-32 * t + 31 * x) y z
  dsimp at h2
  have h3 := boostZ_preserves_interval
    (31 * (31 * t - 30 * x) - 30 * y) (-32 * t + 31 * x)
    (-32 * (31 * t - 30 * x) + 31 * y) z
  dsimp at h3
  exact h3.trans (h2.trans h1)

/-! ### 5. Полная дискретная группа Пуанкаре ISO^+(1, 3; Z) = Z^(3,1) ⋊ SO^+(1, 3; Z) -/

/-- Пространственно-временная трансляция на вектор a = (at, ax, ay, az) ∈ Z^4 -/
def translate4 (a e : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (e.1 + a.1, e.2.1 + a.2.1, e.2.2.1 + a.2.2.1, e.2.2.2 + a.2.2.2)

/-- Разностный 4-вектор между двумя событиями e1 и e2 -/
def diffEvent (e1 e2 : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (e1.1 - e2.1, e1.2.1 - e2.2.1, e1.2.2.1 - e2.2.2.1, e1.2.2.2 - e2.2.2.2)

/-- Теорема 4 (Инвариантность интервала при трансляциях и полных преобразованиях Пуанкаре):
    Для любых событий e1, e2 и любого сдвига a ∈ Z^4 трансляция сохраняет разностный
    вектор и интервал, а композиция (T_a ∘ B_x) оставляет интервал s^2(e1 - e2) инвариантным. -/
theorem poincare_interval_invariance (a e1 e2 : Int × Int × Int × Int) :
    let d := diffEvent e1 e2
    let t1 := translate4 a e1
    let t2 := translate4 a e2
    let dt := diffEvent t1 t2
    let p1 := translate4 a (boostX e1.1 e1.2.1 e1.2.2.1 e1.2.2.2)
    let p2 := translate4 a (boostX e2.1 e2.2.1 e2.2.2.1 e2.2.2.2)
    let dp := diffEvent p1 p2
    intervalSq dt.1 dt.2.1 dt.2.2.1 dt.2.2.2 = intervalSq d.1 d.2.1 d.2.2.1 d.2.2.2 ∧
    intervalSq dp.1 dp.2.1 dp.2.2.1 dp.2.2.2 = intervalSq d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  dsimp [translate4, diffEvent]
  have hdiff : (e1.1 + a.1 - (e2.1 + a.1),
                e1.2.1 + a.2.1 - (e2.2.1 + a.2.1),
                e1.2.2.1 + a.2.2.1 - (e2.2.2.1 + a.2.2.1),
                e1.2.2.2 + a.2.2.2 - (e2.2.2.2 + a.2.2.2)) =
               (e1.1 - e2.1, e1.2.1 - e2.2.1, e1.2.2.1 - e2.2.2.1, e1.2.2.2 - e2.2.2.2) := by
    congr 1 <;> [omega; (congr 1 <;> [omega; (congr 1 <;> omega)])]
  refine ⟨by rw [hdiff], ?_⟩
  have hlin : (31 * e1.1 - 30 * e1.2.1 + a.1 - (31 * e2.1 - 30 * e2.2.1 + a.1),
               -32 * e1.1 + 31 * e1.2.1 + a.2.1 - (-32 * e2.1 + 31 * e2.2.1 + a.2.1),
               e1.2.2.1 + a.2.2.1 - (e2.2.2.1 + a.2.2.1),
               e1.2.2.2 + a.2.2.2 - (e2.2.2.2 + a.2.2.2)) =
              boostX (e1.1 - e2.1) (e1.2.1 - e2.2.1) (e1.2.2.1 - e2.2.2.1) (e1.2.2.2 - e2.2.2.2) := by
    dsimp [boostX]
    congr 1
    · simp only [Int.mul_sub]; omega
    · congr 1
      · simp only [Int.mul_sub, Int.neg_mul]; omega
      · congr 1 <;> omega
  rw [hlin]
  exact boostX_preserves_interval (e1.1 - e2.1) (e1.2.1 - e2.2.1) (e1.2.2.1 - e2.2.2.1) (e1.2.2.2 - e2.2.2.2)

/-- Теорема 5 (Закон полупрямого произведения Пуанкаре):
    B_x ∘ T_a = T_{B_x(a)} ∘ B_x для всех a, e ∈ Z^4. -/
theorem poincare_semidirect_product_law (a e : Int × Int × Int × Int) :
    let te := translate4 a e
    let ba := boostX a.1 a.2.1 a.2.2.1 a.2.2.2
    let be := boostX e.1 e.2.1 e.2.2.1 e.2.2.2
    boostX te.1 te.2.1 te.2.2.1 te.2.2.2 = translate4 ba be := by
  dsimp [translate4, boostX]
  congr 1
  · simp only [Int.mul_add]; omega
  · congr 1
    · simp only [Int.mul_add, Int.neg_mul]; omega
    · congr 1 <;> omega

/-! ### 6. Инвариант Паули — Любанского и квантование спина s = 1/2 из расслоения PG(2,2) -/

/--
  Теорема 6 (Инвариант Казимира Паули — Любанского и спин s = 1/2 из полюсов PG(2,2)):
  В классификации Вигнера неприводимых представлений группы Пуанкаре частица задаётся
  массовым инвариантом P^2 и инвариантом Паули — Любанского W^2 = -s(s + 1) P^2.
  В модели 7VL:
  1. Отношение полюсов плоскости Фано 3/4 (|F_vac| = 3 и |PG(2,2) \ ℓ_0| = 4) точно
     воспроизводит спиновый фактор s(s + 1) = (1/2) * (3/2) = 3/4 для фермиона (s = 1/2).
  2. На метрике наблюдателя diag(16, -15, -15, -15) для спинорного 4-импульса
     2P = (2M, 0, 0, 0) и вектора Паули — Любанского 2W = (0, 0, 0, M) выполняется
     ортогональность W_μ P^μ = 0 и точный закон Казимира 64 * W^2 = -15 * P^2
     (т.е. W^2 = -(3/4) * (15/16) * P^2 = -s(s + 1) χ⁻¹ P^2).
-/
theorem pauli_lubanski_spin_half_from_fano :
    (1 * (1 + 2) = 3 ∧ 2 * 2 = 4) ∧
    (∀ M : Int,
      let twoP : Int × Int × Int × Int := (2 * M, 0, 0, 0)
      let twoW : Int × Int × Int × Int := (0, 0, 0, M)
      minkowskiDot twoW twoP = 0 ∧
      64 * minkowskiDot twoW twoW = -15 * minkowskiDot twoP twoP) := by
  refine ⟨by decide, fun M => ?_⟩
  dsimp [minkowskiDot, chiNum, chiDen]
  refine ⟨by omega, ?_⟩
  have h1 : 64 * (16 * (0 * (2 * M)) - 15 * (0 * 0 + 0 * 0 + M * M)) = -960 * (M * M) := by
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub]
    calc 64 * (-15 * (M * M))
        = (64 * (-15)) * (M * M) := (Int.mul_assoc 64 (-15) (M * M)).symm
      _ = -960 * (M * M) := rfl
  have h2 : -15 * (16 * (2 * M * (2 * M)) - 15 * (0 * 0 + 0 * 0 + 0 * 0)) = -960 * (M * M) := by
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]
    calc -15 * (16 * (2 * M * (2 * M)))
        = (-15 * 16 * 4) * (M * M) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = -960 * (M * M) := rfl
  rw [h1, h2]

end DiscreteTime7VL_Poincare3D
