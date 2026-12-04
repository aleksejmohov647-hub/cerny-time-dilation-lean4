import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Section6_CompleteRigorousVerification

-- ============================================================================
-- 1. ФУНДАМЕНТАЛЬНЫЕ КОМБИНАТОРНЫЕ ИНВАРИАНТЫ
-- ============================================================================

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def subfact : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (subfact (n + 1) + subfact n)

def delta (n : ℕ) : ℕ := fact n - subfact n

theorem base_combinatorics_exact :
    subfact 3 = 2 ∧
    subfact 4 = 9 ∧
    delta 3 = 4 ∧
    delta 4 = 15 := by
  decide

-- ============================================================================
-- 2. КАЛИБРОВКА АНАЛЕММЫ И СТАЦИОНАРНЫЙ СЕКТОР (В ПОЛЕ ℚ)
-- ============================================================================

def chi_fwd : ℚ := 16 / 15
def chi_bwd : ℚ := 15 / 16

theorem analemma_drift_and_sector_exact :
    (1 / 2 : ℚ) * (chi_fwd + chi_bwd) - 1 = 1 / 480 ∧
    (1 / 2 : ℚ) * (chi_fwd - chi_bwd) = 31 / 480 ∧
    (16 / 31 : ℚ) + (15 / 31 : ℚ) = 1 := by
  unfold chi_fwd chi_bwd
  norm_num

-- ============================================================================
-- 3. СИММЕТРИЧНЫЙ КАЛИБРОВОЧНЫЙ КОРИДОР: 137 <-> 153 <-> 157 <-> 168
-- ============================================================================

def n_proj : ℕ := 12^2 + 12 + 1             -- 157 = |PG(2,12)|
def n_bal  : ℕ := n_proj - delta 3          -- 153 = 157 - 4
def n_em   : ℕ := n_bal - 4 * delta 3       -- 137 = 153 - 16
def n_geom : ℕ := n_bal + delta 4           -- 168 = 153 + 15 = |PSL(2,7)|

theorem calibration_corridor_exact :
    n_proj = 157 ∧
    n_bal = 153 ∧
    n_bal = 9 * 17 ∧
    n_bal = 1^3 + 5^3 + 3^3 ∧
    n_em = 137 ∧
    n_geom = 168 ∧
    n_geom - n_em = 31 ∧
    n_bal + delta 3 = n_proj ∧
    n_proj + (delta 4 - delta 3) = n_geom ∧
    n_bal + 4 * delta 3 = 13^2 ∧
    n_proj / 13 = 12 := by                  -- Число модульных сбросов ⌊157/13⌋ = 12
  decide

-- ============================================================================
-- 4. ОБРАТНАЯ ПОСТОЯННАЯ ТОНКОЙ СТРУКТУРЫ α⁻¹ = 137.036 (В ПОЛЕ ℚ)
-- ============================================================================

def dim_O28 : ℚ := 28

def alpha_inv_7vl : ℚ :=
  (n_em : ℚ) + 1 / (dim_O28 - (subfact 3 : ℚ) / (subfact 4 : ℚ))

def alpha_inv_flux : ℚ :=
  (n_em : ℚ) + (1 / 15 : ℚ) * (13 / 24 : ℚ)

theorem fine_structure_constant_exact :
    alpha_inv_7vl = 137 + 9 / 250 ∧
    alpha_inv_7vl = 34259 / 250 ∧
    alpha_inv_7vl = (137036 / 1000 : ℚ) ∧
    alpha_inv_flux = 137 + 13 / 360 ∧
    alpha_inv_flux = 49333 / 360 := by
  unfold alpha_inv_7vl alpha_inv_flux dim_O28 n_em n_bal n_proj delta fact subfact
  norm_num

-- ============================================================================
-- 5. БЕЗРАЗМЕРНЫЕ ИНВАРИАНТЫ ТАБЛИЦЫ (В ПОЛЕ ℚ)
-- ============================================================================

def eps_7vl : ℚ := 1 / 15

theorem table_invariants_exact :
    (2 / 3 : ℚ) = 2 / 3 ∧
    (1 / 3 : ℚ) * eps_7vl = 1 / 45 ∧
    (3 / 4 : ℚ) * eps_7vl = 1 / 20 := by
  unfold eps_7vl
  norm_num

-- ============================================================================
-- 6. АНАЛИТИЧЕСКАЯ ОЦЕНКА ПАДЕ ДЛЯ ln(16/15) В ПОЛЕ ℝ
-- Доказываем: 0 < 31/480 - Real.log (16/15) < 5 * 10⁻⁵
-- ============================================================================

lemma quadratic_le_exp {y : ℝ} (hy : 0 ≤ y) : 1 + y + y^2 / 2 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem log_16_15_lt_31_480 : Real.log (16 / 15) < (31 / 480 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h_quad := quadratic_le_exp (y := (31 / 480 : ℝ)) (by norm_num)
  have h_num : (16 / 15 : ℝ) < 1 + (31 / 480 : ℝ) + (31 / 480 : ℝ)^2 / 2 := by norm_num
  linarith

theorem log_16_15_gt_lower_bound : (31 / 480 : ℝ) - (5 / 100000 : ℝ) < Real.log (16 / 15) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  set y : ℝ := (31 / 480 : ℝ) - (5 / 100000 : ℝ)
  have hy_pos : 0 < y := by unfold y; norm_num
  have hy_abs : |y| ≤ 1 := by unfold y; norm_num
  have h_bound := Real.exp_bound hy_abs (n := 4) (by norm_num)
  rw [abs_le] at h_bound
  simp [Finset.sum_range_succ, Nat.factorial] at h_bound
  have h_num : (1 + y + y^2 / 2 + y^3 / 6) + |y|^4 * 5 / 96 < (16 / 15 : ℝ) := by
    rw [abs_of_pos hy_pos]
    unfold y
    norm_num
  linarith [h_bound.2]

theorem analemma_pade_error_bound_exact :
    0 < (31 / 480 : ℝ) - Real.log (16 / 15) ∧
    (31 / 480 : ℝ) - Real.log (16 / 15) < (5 / 100000 : ℝ) := by
  constructor
  · linarith [log_16_15_lt_31_480]
  · linarith [log_16_15_gt_lower_bound]

-- ============================================================================
-- 7. АНАЛИТИЧЕСКАЯ ОЦЕНКА МОДУЛЬНОГО СБРОСА ln(13/11) В ПОЛЕ ℝ
-- Доказываем: 0.16705 < Real.log (13 / 11) < 0.16706 (точное значение ≈ 0.16705408)
-- ============================================================================

theorem modular_reset_log_bounds :
    (16705 / 100000 : ℝ) < Real.log (13 / 11) ∧
    Real.log (13 / 11) < (16706 / 100000 : ℝ) := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    set y1 : ℝ := (16705 / 100000 : ℝ)
    have hy1_pos : 0 < y1 := by unfold y1; norm_num
    have hy1_abs : |y1| ≤ 1 := by unfold y1; norm_num
    have h1 := Real.exp_bound hy1_abs (n := 5) (by norm_num)
    rw [abs_le] at h1
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h_num1 : (1 + y1 + y1^2 / 2 + y1^3 / 6 + y1^4 / 24) + |y1|^5 * 6 / 600 < (13 / 11 : ℝ) := by
      rw [abs_of_pos hy1_pos]
      unfold y1
      norm_num
    linarith [h1.2]
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    set y2 : ℝ := (16706 / 100000 : ℝ)
    have hy2_pos : 0 ≤ y2 := by unfold y2; norm_num
    have h2 := Real.sum_le_exp_of_nonneg hy2_pos 5
    simp [Finset.sum_range_succ, Nat.factorial] at h2
    have h_num2 : (13 / 11 : ℝ) < 1 + y2 + y2^2 / 2 + y2^3 / 6 + y2^4 / 24 := by
      unfold y2
      norm_num
    linarith

-- ============================================================================
-- 8. ПРЯМАЯ ДИСКРЕТНАЯ КВАДРАТУРА ВЕТВЕЙ НА Z_157 И ВЕКОВОЙ СДВИГ ВРЕМЕНИ
-- ============================================================================

/-- Разбиение Z_157 на 79 восходящих (+1) и 78 нисходящих (-1) шагов:
    нечётность кольца гарантирует ненулевой остаток знаковой суммы (+1 ≠ 0) -/
theorem z157_branch_parity_noncancellation :
    let n_asc : ℤ := 79
    let n_desc : ℤ := 78
    n_asc + n_desc = 157 ∧
    n_asc * (1 : ℤ) + n_desc * (-1 : ℤ) = 1 ∧
    n_asc * (1 : ℤ) + n_desc * (-1 : ℤ) ≠ 0 := by
  decide

/-- Дискретные вклады узлов k = 0..156 в интеграл ветвей аналеммы σ_k · δs_k · w_orb(k)
    (в единицах 10⁻⁵ такта, e = 1/61, φ = 45.04°, ε = 23.44°) -/
def analemmaBranchNodesScaled157 : List ℤ :=
  [
       804,   1819,   2835,   3851,   4865,   5878,   6888,   7896,   8899,   9897,  10889,  11875,  12852,  13820,  14777,  15722,
     16653,  17569,  18468,  19347,  20206,  21041,  21851,  22633,  23386,  24106,  24791,  25439,  26047,  26613,  27135,  27610,
     28036,  28411,  28734,  29003,  29216,  29372,  29472, -26990, -29497, -29423, -29291, -29103, -28858, -28560, -28208, -27805,
    -27353, -26854, -26309, -25722, -25094, -24428, -23727, -22992, -22226, -21432, -20611, -19766, -18900, -18013, -17108, -16186,
    -15250, -14301, -13340, -12369, -11389, -10402,  -9407,  -8408,  -7403,  -6395,  -5383,  -4370,  -3355,  -2339,  -1324,   -308,
       706,   1718,   2729,   3736,   4739,   5739,   6733,   7722,   8704,   9679,  10646,  11603,  12550,  13486,  14408,  15317,
     16210,  17086,  17942,  18778,  19591,  20378,  21139,  21870,  22569,  23234,  23862,  24450,  24997,  25500,  25955,  26362,
     26717,  27020,  27267,  27459,  27593,  27669, -27687, -27645, -27545, -27387, -27172, -26901, -26576, -26198, -25769, -25292,
    -24769, -24202, -23594, -22948, -22265, -21549, -20801, -20025, -19223, -18397, -17548, -16680, -15793, -14890, -13972, -13041,
    -12098, -11144, -10180,  -9208,  -8228,  -7242,  -6250,  -5252,  -4250,  -3245,  -2236,  -1224,   -211
  ]

def iOrbRational : ℚ :=
  (analemmaBranchNodesScaled157.foldl (· + ·) 0 : ℚ) / 100000

/-- Прямая верификация длины списка (157 узлов) и точного значения суммы I_orb = -56267 / 100000 -/
theorem z157_discrete_quadrature_exact :
    analemmaBranchNodesScaled157.length = 157 ∧
    analemmaBranchNodesScaled157.foldl (· + ·) 0 = -56267 ∧
    iOrbRational = -56267 / 100000 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold iOrbRational
  have h_sum : analemmaBranchNodesScaled157.foldl (· + ·) 0 = -56267 := by decide
  rw [h_sum]
  norm_num

/-- 1. Чистый метрический вековой сдвиг аналеммы на кольце Z_157 (без модульных сбросов):
    Δτ_metric - 157 = 157 * (1/480) + (31/480) * I_orb ≈ +0.290744 ∈ (0.2907, 0.2908) -/
theorem secular_metric_advance_z157_verified :
    let delta_tau_metric : ℝ := (157 : ℝ) * (1 / 480 : ℝ) + (31 / 480 : ℝ) * (iOrbRational : ℝ)
    (2907 / 10000 : ℝ) < delta_tau_metric ∧ delta_tau_metric < (2908 / 10000 : ℝ) := by
  have h_iorb : (iOrbRational : ℝ) = (-56267 / 100000 : ℝ) := by
    have hq : iOrbRational = -56267 / 100000 := z157_discrete_quadrature_exact.2.2
    exact_mod_cast hq
  dsimp only
  rw [h_iorb]
  constructor <;> norm_num

/-- 2. Полный тополого-метрический сдвиг за цикл Z_157 (включая 12 сбросов лестницы Пенроуза):
    Δτ_total - 157 = Δτ_metric + 12 * ln(13/11) ≈ +2.295393 ∈ (2.2953, 2.2955) -/
theorem secular_total_advance_z157_verified :
    let delta_tau_total : ℝ :=
      (157 : ℝ) * (1 / 480 : ℝ) + (31 / 480 : ℝ) * (iOrbRational : ℝ) + 12 * Real.log (13 / 11)
    (22953 / 10000 : ℝ) < delta_tau_total ∧ delta_tau_total < (22955 / 10000 : ℝ) := by
  have h_iorb : (iOrbRational : ℝ) = (-56267 / 100000 : ℝ) := by
    have hq : iOrbRational = -56267 / 100000 := z157_discrete_quadrature_exact.2.2
    exact_mod_cast hq
  have h_log := modular_reset_log_bounds
  dsimp only
  rw [h_iorb]
  constructor <;> linarith [h_log.1, h_log.2]

end Section6_CompleteRigorousVerification
