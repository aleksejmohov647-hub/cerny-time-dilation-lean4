/-!
  DiscreteTime7VL_LorentzBoost.lean
  7VL: Дискретные преобразования Лоренца (бусты) на целочисленной решётке Z^(3,1),
  порождённые уравнением Пелля u^2 - 240 * w^2 = 1 (где 240 = 16 * 15 — нормировочный вес
  марковской матрицы pMacro240 из ядра 7VL).

  Доказываемые утверждения (универсально для всех t, x, y, z ∈ Z):
  1. Минимальное решение уравнения Пелля u^2 - 240 * w^2 = 1: u = 31, w = 2 (961 - 960 = 1).
  2. Дискретный буст вдоль оси x:
       t' = 31*t - 30*x,   x' = -32*t + 31*x,   y' = y,   z' = z
     является унимодулярным (det = 1) и двусторонне обратимым на Z^4.
  3. Строгая инвариантность масштабированного интервала Минковского:
       16*(t')^2 - 15*((x')^2 + (y')^2 + (z')^2) = 16*t^2 - 15*(x^2 + y^2 + z^2).
  4. Досветовой предел скорости: v = 32/31, v^2 = 1024/961 < 16/15 = c^2 (χ),
     при этом световой конус и знак времени (t > 0 при |x| < c*|t|) строго сохраняются.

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

/-! ### 4. Вспомогательные леммы квадратичной алгебры на Int -/

private theorem sq_lin_diff (a b t x : Int) :
    (a * t - b * x) * (a * t - b * x) =
      (a * a) * (t * t) - 2 * (a * b) * (t * x) + (b * b) * (x * x) := by
  have hexp : (a * t - b * x) * (a * t - b * x) =
      (a * t) * (a * t) - (a * t) * (b * x) - (b * x) * (a * t) + (b * x) * (b * x) := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have h1 : (a * t) * (a * t) = (a * a) * (t * t) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : (a * t) * (b * x) = (a * b) * (t * x) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h3 : (b * x) * (a * t) = (a * b) * (t * x) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h4 : (b * x) * (b * x) = (b * b) * (x * x) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hexp, h1, h2, h3, h4]
  omega

private theorem sq_lin_neg_add (a b t x : Int) :
    (-a * t + b * x) * (-a * t + b * x) =
      (a * a) * (t * t) - 2 * (a * b) * (t * x) + (b * b) * (x * x) := by
  have hexp : (-a * t + b * x) * (-a * t + b * x) =
      (-a * t) * (-a * t) + (-a * t) * (b * x) + (b * x) * (-a * t) + (b * x) * (b * x) := by
    simp only [Int.add_mul, Int.mul_add]
    omega
  have h1 : (-a * t) * (-a * t) = (a * a) * (t * t) := by
    have : -a * t = -(a * t) := Int.neg_mul a t
    rw [this, Int.neg_mul_neg]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : (-a * t) * (b * x) = -((a * b) * (t * x)) := by
    have : -a * t = -(a * t) := Int.neg_mul a t
    rw [this, Int.neg_mul]
    congr 1
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h3 : (b * x) * (-a * t) = -((a * b) * (t * x)) := by
    have : -a * t = -(a * t) := Int.neg_mul a t
    rw [this, Int.mul_neg]
    congr 1
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h4 : (b * x) * (b * x) = (b * b) * (x * x) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hexp, h1, h2, h3, h4]
  omega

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
      simp only [Int.mul_sub, Int.mul_add, Int.mul_neg]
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

/-- Теорема 5: Сохранение направления стрелы времени (ортохронность буста):
    для любого времениподобного события в будущем (t > 0 и 16*t^2 > 15*x^2)
    преобразованное время t' = 31*t - 30*x остаётся строго положительным (t' > 0). -/
theorem boostX_preserves_future_arrow (t x : Int) (ht : t > 0) (htimelike : 16 * (t * t) > 15 * (x * x)) :
    31 * t - 30 * x > 0 := by
  by_cases hsign : x ≤ 0
  · omega
  · have hxpos : x > 0 := by omega
    by_cases hfut : 31 * t - 30 * x > 0
    · exact hfut
    · exfalso
      have h31 : 31 * t ≤ 30 * x := by omega
      have hsq : (31 * t) * (31 * t) ≤ (30 * x) * (30 * x) :=
        Int.mul_self_le_mul_self (by omega) h31
      have h961 : (31 * t) * (31 * t) = 961 * (t * t) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h900 : (30 * x) * (30 * x) = 900 * (x * x) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h961, h900] at hsq
      omega

end DiscreteTime7VL_LorentzBoost
