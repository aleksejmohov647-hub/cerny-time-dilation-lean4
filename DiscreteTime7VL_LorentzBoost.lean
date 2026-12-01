/-!
  DiscreteTime7VL_LorentzBoost.lean
  7VL: Дискретные преобразования Лоренца (бусты) на целочисленной решётке Z^(3,1),
  порождённые уравнением Пелля u^2 - 240 * w^2 = 1 (где 240 = 16 * 15 — нормировочный вес
  марковской матрицы pMacro240 из ядра 7VL).

  Математическая структура:
  - Квант времени χ = c^2 = 16/15 фиксирует масштабированный интервал Минковского
    s^2(t, x, y, z) = 16*t^2 - 15*(x^2 + y^2 + z^2).
  - Уравнение Пелля u^2 - (16 * 15) * w^2 = 1 (u = 31, w = 2) порождает рациональную
    координатную скорость v = 32/31 < c и целочисленную унимодулярную матрицу буста
    Λ = [[31, -30], [-32, 31]] ∈ SO^+(1, 3; Z).
  - Доказана инвариантность интервала, светового конуса, двусторонняя обратимость на Z^4,
    групповое сложение скоростей (Λ^2) и строгая ортохронность для всех причинных событий
    (16*t^2 ≥ 15*x^2, t > 0 => t' > 0).

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL_LorentzBoost

/-! ### 1. Константы канала наблюдателя и уравнение Пелля (240 = 16 * 15) -/

def chiNum : Int := 16          -- Числитель кванта времени χ = 16/15 (ведущий вес S_3)
def chiDen : Int := 15          -- Знаменатель кванта времени χ = 16/15 (ведущий вес S_4)
def markovNorm : Int := 240     -- 16 * 15 = 240 (нормировка матрицы pMacro240)

def pellU : Int := 31           -- Минимальное нетривиальное решение u^2 - 240 * w^2 = 1
def pellW : Int := 2

theorem pell_240_verified :
    chiNum * chiDen = markovNorm ∧
    pellU * pellU - markovNorm * (pellW * pellW) = 1 ∧
    (32 : Int) * 32 * chiDen < chiNum * 31 * 31 := by
  decide

/-! ### 2. Масштабированный интервал Минковского на базе (3 + 1) -/

/-- Интервал Минковского наблюдателя: s^2(t, x, y, z) = 16*t^2 - 15*(x^2 + y^2 + z^2) -/
def intervalSq (t x y z : Int) : Int :=
  chiNum * (t * t) - chiDen * (x * x + y * y + z * z)

/-- Предикат принадлежности дискретному световому конусу: s^2 = 0 -/
def onLightCone (t x y z : Int) : Prop :=
  intervalSq t x y z = 0

/-! ### 3. Прямой и обратный дискретные бусты Лоренца вдоль оси x -/

/-- Прямой дискретный буст Лоренца:
    t' = 31*t - 30*x,   x' = -32*t + 31*x,   y' = y,   z' = z -/
def boostX (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t - 30 * x, -32 * t + 31 * x, y, z)

/-- Обратный дискретный буст Лоренца:
    t = 31*t' + 30*x',   x = 32*t' + 31*x',   y = y',   z = z' -/
def boostXInv (t x y z : Int) : Int × Int × Int × Int :=
  (31 * t + 30 * x, 32 * t + 31 * x, y, z)

/-- Двукратный дискретный буст (релятивистское сложение двух одинаковых скоростей v ⊕ v) -/
def doubleBoostX (t x y z : Int) : Int × Int × Int × Int :=
  let (t1, x1, y1, z1) := boostX t x y z
  boostX t1 x1 y1 z1

/-! ### 4. Вспомогательные леммы квадратичной алгебры на Int (чистый Init) -/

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

private theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with hpos | hneg
  · exact Int.mul_nonneg hpos hpos
  · have h1 : 0 ≤ -t := by omega
    have h2 : 0 ≤ (-t) * (-t) := Int.mul_nonneg h1 h1
    rw [Int.neg_mul_neg] at h2
    exact h2

private theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  exact Int.mul_le_mul hab hab ha hb

/-! ### 5. Главные универсальные теоремы релятивистской инвариантности -/

/-- Теорема 1: Дискретный буст Лоренца строго сохраняет интервал Минковского
    для ЛЮБЫХ целых координат (t, x, y, z) ∈ Z^4. -/
theorem boostX_preserves_interval (t x y z : Int) :
    let (t', x', y', z') := boostX t x y z
    intervalSq t' x' y' z' = intervalSq t x y z := by
  dsimp [boostX, intervalSq, chiNum, chiDen]
  rw [sq_lin_diff 31 30 t x, sq_lin_neg_add 32 31 t x]
  simp only [Int.mul_add, Int.mul_sub]
  omega

/-- Теорема 2: Инвариантность дискретного светового конуса при бусте Лоренца. -/
theorem boostX_preserves_lightCone (t x y z : Int) :
    let (t', x', y', z') := boostX t x y z
    onLightCone t' x' y' z' ↔ onLightCone t x y z := by
  dsimp [onLightCone]
  have h := boostX_preserves_interval t x y z
  dsimp at h
  rw [h]

/-- Теорема 3: Двусторонняя обратимость буста на целочисленной решётке (det Λ = 1). -/
theorem boostX_bijective_on_grid (t x y z : Int) :
    (let (t', x', y', z') := boostX t x y z; boostXInv t' x' y' z' = (t, x, y, z)) ∧
    (let (t', x', y', z') := boostXInv t x y z; boostX t' x' y' z' = (t, x, y, z)) := by
  dsimp [boostX, boostXInv]
  refine ⟨?_, ?_⟩
  · congr 1
    · simp only [Int.mul_sub, Int.mul_add]
      omega
    · congr 1
      simp only [Int.mul_sub, Int.mul_add]
      omega
  · congr 1
    · simp only [Int.mul_add]
      omega
    · congr 1
      simp only [Int.mul_add, Int.neg_mul]
      omega

/-- Теорема 4: Групповой закон сложения скоростей (двойной буст сохраняет интервал
    и соответствует релятивистскому сложению скоростей v_2 = 1984 / 1921 < c). -/
theorem doubleBoostX_preserves_interval_and_subluminal (t x y z : Int) :
    (let (t2, x2, y2, z2) := doubleBoostX t x y z
     intervalSq t2 x2 y2 z2 = intervalSq t x y z) ∧
    (1984 : Int) * 1984 * 15 < 16 * 1921 * 1921 := by
  refine ⟨?_, by decide⟩
  dsimp [doubleBoostX]
  have h1 := boostX_preserves_interval t x y z
  dsimp at h1
  have h2 := boostX_preserves_interval (31 * t - 30 * x) (-32 * t + 31 * x) y z
  dsimp at h2
  exact h2.trans h1

/-- Теорема 5: Строгая ортохронность (сохранение причинного будущего):
    для любого времениподобного или светового события в будущем (t > 0 и 16*t^2 ≥ 15*x^2)
    преобразованное время t' = 31*t - 30*x остаётся строго положительным (t' > 0). -/
theorem boostX_preserves_causal_future (t x : Int) (ht : t > 0) (hcausal : 16 * (t * t) ≥ 15 * (x * x)) :
    31 * t - 30 * x > 0 := by
  by_cases hsign : x ≤ 0
  · omega
  · by_cases hfut : 31 * t - 30 * x > 0
    · exact hfut
    · exfalso
      have h31 : 31 * t ≤ 30 * x := by omega
      have hsq : (31 * t) * (31 * t) ≤ (30 * x) * (30 * x) :=
        int_sq_le_sq (by omega) h31
      rw [mul4_rearr1 31 31 t t, mul4_rearr1 30 30 x x] at hsq
      have ht2 : 0 ≤ t * t := int_sq_nonneg t
      omega

end DiscreteTime7VL_LorentzBoost
