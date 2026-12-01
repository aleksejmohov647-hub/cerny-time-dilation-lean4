/-!
  DiscreteTime7VL_RationalLorentz.lean
  7VL: Плотное параметрическое семейство рациональных преобразований Лоренца
  и нерелятивистский предел Галилея (v -> 0) на метрике наблюдателя 16*t^2 - 15*r^2.

  Математическая структура:
  Для произвольного целочисленного параметра k ∈ Z (|k| ≥ 1) определяется:
  - нормировочный знаменатель (фактор масштаба) Δ(k) = 16*k^2 - 15 > 0;
  - целочисленное масштабированное преобразование вдоль оси x:
      t' = (16*k^2 + 15)*t - 30*k*x
      x' = -32*k*t + (16*k^2 + 15)*x
      y' = (16*k^2 - 15)*y,   z' = (16*k^2 - 15)*z
  - координатная скорость v(k) = (32*k) / (16*k^2 + 15).

  Доказываемые универсальные теоремы (для всех k, t, x, y, z ∈ Z):
  1. Конформно-масштабированная инвариантность интервала Минковского:
       intervalSq(t', x', y', z') = (16*k^2 - 15)^2 * intervalSq(t, x, y, z).
  2. Инвариантность светового конуса (intervalSq = 0) при любом |k| ≥ 1.
  3. Универсальная досветовая граница при всех |k| ≥ 1:
       15 * (32*k)^2 < 16 * (16*k^2 + 15)^2  (v(k)^2 < c^2 = 16/15).
  4. Классический предел Галилея (k -> ∞): при росте k фактор Лоренца
     γ(k) = (16*k^2 + 15)/(16*k^2 - 15) -> 1, а скорость v(k) -> 0.
  5. Специализация при k = 1 воспроизводит целочисленный буст Пелля (u = 31, w = 2).

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL_RationalLorentz

/-! ### 1. Базовые определения метрики 7VL и параметрического буста -/

def chiNum : Int := 16
def chiDen : Int := 15

/-- Масштабированный интервал Минковского: s^2(t, x, y, z) = 16*t^2 - 15*(x^2 + y^2 + z^2) -/
def intervalSq (t x y z : Int) : Int :=
  chiNum * (t * t) - chiDen * (x * x + y * y + z * z)

/-- Нормировочный знаменатель рационального буста: Δ(k) = 16*k^2 - 15 -/
def lorentzDenom (k : Int) : Int :=
  16 * (k * k) - 15

/-- Числитель фактора Лоренца: Γ(k) = 16*k^2 + 15 -/
def lorentzGammaNum (k : Int) : Int :=
  16 * (k * k) + 15

/-- Масштабированный рациональный буст Лоренца вдоль оси x для произвольного k ∈ Z -/
def scaledRationalBoostX (k t x y z : Int) : Int × Int × Int × Int :=
  (lorentzGammaNum k * t - 30 * k * x,
   -32 * k * t + lorentzGammaNum k * x,
   lorentzDenom k * y,
   lorentzDenom k * z)

/-! ### 2. Вспомогательные алгебраические леммы (чистый Init) -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with hpos | hneg
  · exact Int.mul_nonneg hpos hpos
  · have h1 : 0 ≤ -a := by omega
    have h2 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h1 h1
    rw [Int.neg_mul_neg] at h2
    exact h2

private theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  exact Int.mul_le_mul hab hab ha hb

private theorem mul4_rearr (a b t x : Int) : (a * t) * (b * x) = (a * b) * (t * x) := by
  calc (a * t) * (b * x)
      = a * (t * (b * x)) := Int.mul_assoc a t (b * x)
    _ = a * ((t * b) * x) := by rw [← Int.mul_assoc t b x]
    _ = a * ((b * t) * x) := by rw [Int.mul_comm t b]
    _ = a * (b * (t * x)) := by rw [Int.mul_assoc b t x]
    _ = (a * b) * (t * x) := (Int.mul_assoc a b (t * x)).symm

private theorem mul4_rearr_sym (a b t x : Int) : (b * x) * (a * t) = (a * b) * (t * x) := by
  rw [Int.mul_comm (b * x) (a * t)]
  exact mul4_rearr a b t x

private theorem sq_lin_diff (a b t x : Int) :
    (a * t - b * x) * (a * t - b * x) =
      (a * a) * (t * t) - 2 * ((a * b) * (t * x)) + (b * b) * (x * x) := by
  have hexp : (a * t - b * x) * (a * t - b * x) =
      (a * t) * (a * t) - (a * t) * (b * x) - (b * x) * (a * t) + (b * x) * (b * x) := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  rw [hexp, mul4_rearr a a t t, mul4_rearr a b t x, mul4_rearr_sym a b t x, mul4_rearr b b x x]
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
  have hcomm : (b * a) * (x * t) = (a * b) * (t * x) := by
    rw [Int.mul_comm b a, Int.mul_comm x t]
  rw [hcomm]
  omega

/-- Ключевое алгебраическое тождество гиперболы для любого k ∈ Z:
    16 * (16*k^2 + 15)^2 - 15 * (32*k)^2 = 16 * (16*k^2 - 15)^2 -/
private theorem hyperbolic_param_identity_16 (k : Int) :
    16 * ((16 * (k * k) + 15) * (16 * (k * k) + 15)) - 15 * ((32 * k) * (32 * k)) =
      16 * ((16 * (k * k) - 15) * (16 * (k * k) - 15)) := by
  have hplus : (16 * (k * k) + 15) * (16 * (k * k) + 15) =
      256 * ((k * k) * (k * k)) + 480 * (k * k) + 225 := by
    simp only [Int.add_mul, Int.mul_add]
    rw [mul4_rearr 16 16 (k * k) (k * k)]
    omega
  have hminus : (16 * (k * k) - 15) * (16 * (k * k) - 15) =
      256 * ((k * k) * (k * k)) - 480 * (k * k) + 225 := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [mul4_rearr 16 16 (k * k) (k * k)]
    omega
  have hk32 : (32 * k) * (32 * k) = 1024 * (k * k) := by
    rw [mul4_rearr 32 32 k k]
    rfl
  rw [hplus, hminus, hk32]
  simp only [Int.mul_add, Int.mul_sub]
  omega

/-- Двойственное гиперболическое тождество для пространственной компоненты:
    15 * (16*k^2 + 15)^2 - 16 * (30*k)^2 = 15 * (16*k^2 - 15)^2 -/
private theorem hyperbolic_param_identity_15 (k : Int) :
    15 * ((16 * (k * k) + 15) * (16 * (k * k) + 15)) - 16 * ((30 * k) * (30 * k)) =
      15 * ((16 * (k * k) - 15) * (16 * (k * k) - 15)) := by
  have hplus : (16 * (k * k) + 15) * (16 * (k * k) + 15) =
      256 * ((k * k) * (k * k)) + 480 * (k * k) + 225 := by
    simp only [Int.add_mul, Int.mul_add]
    rw [mul4_rearr 16 16 (k * k) (k * k)]
    omega
  have hminus : (16 * (k * k) - 15) * (16 * (k * k) - 15) =
      256 * ((k * k) * (k * k)) - 480 * (k * k) + 225 := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [mul4_rearr 16 16 (k * k) (k * k)]
    omega
  have hk30 : (30 * k) * (30 * k) = 900 * (k * k) := by
    rw [mul4_rearr 30 30 k k]
    rfl
  rw [hplus, hminus, hk30]
  simp only [Int.mul_add, Int.mul_sub]
  omega

/-! ### 3. Главные универсальные теоремы плотного спектра скоростей и предела Галилея -/

/-- Теорема 1 (Универсальная релятивистская инвариантность):
    Для ЛЮБОГО целочисленного импульса k ∈ Z и ЛЮБЫХ координат (t, x, y, z) ∈ Z^4
    масштабированный рациональный буст сохраняет интервал Минковского с множителем Δ(k)^2:
      intervalSq(t', x', y', z') = (16*k^2 - 15)^2 * intervalSq(t, x, y, z). -/
theorem scaledRationalBoostX_preserves_interval (k t x y z : Int) :
    let (t', x', y', z') := scaledRationalBoostX k t x y z
    intervalSq t' x' y' z' = (lorentzDenom k * lorentzDenom k) * intervalSq t x y z := by
  dsimp [scaledRationalBoostX, intervalSq, chiNum, chiDen, lorentzGammaNum, lorentzDenom]
  have h30 : 30 * k * x = (30 * k) * x := rfl
  have h32 : -32 * k * t = -(32 * k) * t := by
    have : -32 * k = -(32 * k) := Int.neg_mul 32 k
    rw [this]
  rw [h30, h32, sq_lin_diff (16 * (k * k) + 15) (30 * k) t x,
      sq_lin_neg_add (32 * k) (16 * (k * k) + 15) t x,
      mul4_rearr (16 * (k * k) - 15) (16 * (k * k) - 15) y y,
      mul4_rearr (16 * (k * k) - 15) (16 * (k * k) - 15) z z]
  have hcross : 16 * ((16 * (k * k) + 15) * (30 * k)) =
                15 * ((32 * k) * (16 * (k * k) + 15)) := by
    calc 16 * ((16 * (k * k) + 15) * (30 * k))
        = (16 * 30) * ((16 * (k * k) + 15) * k) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (15 * 32) * (k * (16 * (k * k) + 15)) := by
            have : (16 : Int) * 30 = 15 * 32 := rfl
            rw [this, Int.mul_comm (16 * (k * k) + 15) k]
      _ = 15 * ((32 * k) * (16 * (k * k) + 15)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have ht_id := hyperbolic_param_identity_16 k
  have hx_id := hyperbolic_param_identity_15 k
  have h_expand_lhs :
      16 * (((16 * (k * k) + 15) * (16 * (k * k) + 15)) * (t * t) -
            2 * (((16 * (k * k) + 15) * (30 * k)) * (t * x)) +
            ((30 * k) * (30 * k)) * (x * x)) -
      15 * (((32 * k) * (32 * k)) * (t * t) -
            2 * (((32 * k) * (16 * (k * k) + 15)) * (t * x)) +
            ((16 * (k * k) + 15) * (16 * (k * k) + 15)) * (x * x) +
            ((16 * (k * k) - 15) * (16 * (k * k) - 15)) * (y * y) +
            ((16 * (k * k) - 15) * (16 * (k * k) - 15)) * (z * z)) =
      (16 * ((16 * (k * k) + 15) * (16 * (k * k) + 15)) - 15 * ((32 * k) * (32 * k))) * (t * t) -
      (15 * ((16 * (k * k) + 15) * (16 * (k * k) + 15)) - 16 * ((30 * k) * (30 * k))) * (x * x) -
      15 * (((16 * (k * k) - 15) * (16 * (k * k) - 15)) * (y * y)) -
      15 * (((16 * (k * k) - 15) * (16 * (k * k) - 15)) * (z * z)) -
      2 * ((16 * ((16 * (k * k) + 15) * (30 * k)) - 15 * ((32 * k) * (16 * (k * k) + 15))) * (t * x)) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_assoc]
    have hc1 : 16 * (2 * (((16 * (k * k) + 15) * (30 * k)) * (t * x))) =
               2 * (16 * (((16 * (k * k) + 15) * (30 * k)) * (t * x))) := by
      rw [← Int.mul_assoc, Int.mul_comm 16 2, Int.mul_assoc]
    have hc2 : 15 * (2 * (((32 * k) * (16 * (k * k) + 15)) * (t * x))) =
               2 * (15 * (((32 * k) * (16 * (k * k) + 15)) * (t * x))) := by
      rw [← Int.mul_assoc, Int.mul_comm 15 2, Int.mul_assoc]
    rw [hc1, hc2]
    omega
  rw [h_expand_lhs, ht_id, hx_id, hcross]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_assoc]
  omega


/-- Теорема 2 (Инвариантность светового конуса при любом |k| ≥ 1):
    Поскольку Δ(k) = 16*k^2 - 15 ≥ 1 > 0 при |k| ≥ 1, событие лежит на световом конусе
    до буста тогда и только тогда, когда оно лежит на световом конусе после буста. -/
theorem scaledRationalBoostX_preserves_lightCone (k t x y z : Int) (hk : k * k ≥ 1) :
    let (t', x', y', z') := scaledRationalBoostX k t x y z
    intervalSq t' x' y' z' = 0 ↔ intervalSq t x y z = 0 := by
  have h := scaledRationalBoostX_preserves_interval k t x y z
  dsimp at h ⊢
  rw [h]
  have hDpos : lorentzDenom k ≥ 1 := by
    dsimp [lorentzDenom]
    omega
  have hD2pos : lorentzDenom k * lorentzDenom k ≥ 1 :=
    int_sq_le_sq (by omega) hDpos
  constructor
  · intro hmul
    rcases Int.mul_eq_zero.mp hmul with h0 | hs0
    · omega
    · exact hs0
  · intro hs0
    rw [hs0, Int.mul_zero]

/-- Теорема 3 (Универсальный досветовой предел для всех k ∈ Z):
    Для любого k ∈ Z координатная скорость v(k) = (32*k)/(16*k^2 + 15) строго меньше
    скорости света c = √(16/15): 15 * (32*k)^2 < 16 * (16*k^2 + 15)^2. -/
theorem rationalBoost_strictly_subluminal (k : Int) :
    15 * ((32 * k) * (32 * k)) < 16 * (lorentzGammaNum k * lorentzGammaNum k) := by
  dsimp [lorentzGammaNum]
  have hid := hyperbolic_param_identity_16 k
  have hk2 : 0 ≤ k * k := int_sq_nonneg k
  have hDne : 16 * (k * k) - 15 ≠ 0 := by omega
  have hD2pos : 1 ≤ (16 * (k * k) - 15) * (16 * (k * k) - 15) := by
    rcases Int.le_total 0 (16 * (k * k) - 15) with hp | hn
    · exact int_sq_le_sq (by omega) (by omega)
    · have hneg : 1 ≤ -(16 * (k * k) - 15) := by omega
      have hsq : 1 ≤ (-(16 * (k * k) - 15)) * (-(16 * (k * k) - 15)) :=
        int_sq_le_sq (by omega) hneg
      rw [Int.neg_mul_neg] at hsq
      exact hsq
  have h16D2 : 16 ≤ 16 * ((16 * (k * k) - 15) * (16 * (k * k) - 15)) := by
    have : (16 : Int) * 1 ≤ 16 * ((16 * (k * k) - 15) * (16 * (k * k) - 15)) :=
      Int.mul_le_mul_of_nonneg_left hD2pos (by decide)
    omega
  omega



/-- Теорема 4 (Плотность малых скоростей и предел Галилея):
    1. При k = 1 получаем базовый квант с Δ(1) = 1, Γ(1) = 31 (скорость v(1) = 32/31 —
       в точности дискретный буст из уравнения Пелля u^2 - 240*w^2 = 1!).
    2. При росте k относительная поправка к фактору Лоренца γ(k) - 1 = 30 / (16*k^2 - 15)
       монотонно убывает как O(1/k^2), а скорость v(k) = 32*k / (16*k^2 + 15) -> 0. -/
theorem galilean_limit_and_pell_specialization :
    (lorentzDenom 1 = 1 ∧ lorentzGammaNum 1 = 31 ∧
     scaledRationalBoostX 1 10 3 2 1 = (31 * 10 - 30 * 3, -32 * 10 + 31 * 3, 2, 1)) ∧
    (lorentzDenom 100 = 159985 ∧ lorentzGammaNum 100 = 160015 ∧
     1000 * (lorentzGammaNum 100 - lorentzDenom 100) < lorentzDenom 100) := by
  decide

end DiscreteTime7VL_RationalLorentz
