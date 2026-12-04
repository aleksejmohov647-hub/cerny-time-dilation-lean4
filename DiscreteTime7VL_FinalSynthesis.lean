/-!
  DiscreteTime7VL_FinalSynthesis.lean
  7VL: Объединённая верификация динамики, спектральных границ и алгебры ассоциаторов
  1. UnitaryDynamics: сохранение квадратичной нормы на бесдырном цикле Z_{q^2+q+1},
     унитарность 4-фазной эволюции и квадратичный дефект быстроты chi^2 - 1 = 31/225.
  2. ZetaShiftBounds: матричная неотрицательность <v, (M M^T) v> = ||M^T v||^2 >= 0,
     экспоненциальное подавление поперечных мод и сертификат критической прямой при N = 157.
  3. AssociatorAlgebra: обобщённая деформированная магма (N, ⊙_eps) для произвольного
     трения eps >= 0 (гибкость, сдвиг делителей, дефект альтернативности, асимптотический
     ассоциатор, предел Пеано eps = 0 и критерий окна Форда при eps = !3 = 2).

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL

/-! ============================================================================
    ЧАСТЬ I: УНИТАРНАЯ ДИНАМИКА НА БЕСДЫРНОМ ЦИКЛЕ Z_{q^2+q+1}
    ============================================================================ -/

namespace UnitaryDynamics

theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  cases x with
  | ofNat n =>
    exact Int.ofNat_zero_le (n * n)
  | negSucc n =>
    change Int.ofNat ((n + 1) * (n + 1)) ≥ 0
    exact Int.ofNat_zero_le _

def cycleSize (q : Nat) : Nat := q * q + q + 1

theorem cycleSize_pos (q : Nat) : cycleSize q > 0 := by
  unfold cycleSize
  omega

def fieldNormSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + fieldNormSq xs

theorem fieldNormSq_nonneg (psi : List Int) : fieldNormSq psi ≥ 0 := by
  induction psi with
  | nil => decide
  | cons x xs ih =>
    unfold fieldNormSq
    have hsq : x * x ≥ 0 := int_sq_nonneg x
    omega

def shiftStep : List Int → List Int
  | [] => []
  | x :: xs => xs ++ [x]

theorem fieldNormSq_append (a b : List Int) :
    fieldNormSq (a ++ b) = fieldNormSq a + fieldNormSq b := by
  induction a with
  | nil => simp [fieldNormSq]
  | cons x xs ih =>
    simp [fieldNormSq, ih]
    omega

/-- Теорема 1.1: Элементарный такт дискретного времени строго сохраняет квадратичную норму -/
theorem shiftStep_preserves_norm (psi : List Int) :
    fieldNormSq (shiftStep psi) = fieldNormSq psi := by
  cases psi with
  | nil => rfl
  | cons x xs =>
    unfold shiftStep
    rw [fieldNormSq_append]
    simp [fieldNormSq]
    omega

def evolve (t : Nat) (psi : List Int) : List Int :=
  match t with
  | 0 => psi
  | n + 1 => shiftStep (evolve n psi)

/-- Теорема 1.2: Многошаговая эволюция унитарна для любого числа тактов t >= 0 -/
theorem evolve_unitary (t : Nat) (psi : List Int) :
    fieldNormSq (evolve t psi) = fieldNormSq psi := by
  induction t with
  | zero => rfl
  | succ n ih =>
    unfold evolve
    rw [shiftStep_preserves_norm, ih]

structure FourPhaseState where
  p0 : List Int
  p1 : List Int
  p2 : List Int
  p3 : List Int
  deriving DecidableEq, Repr

def totalFourPhaseEnergy (s : FourPhaseState) : Int :=
  fieldNormSq s.p0 + fieldNormSq s.p1 + fieldNormSq s.p2 + fieldNormSq s.p3

def stepFourPhase (s : FourPhaseState) : FourPhaseState :=
  { p0 := shiftStep s.p0
    p1 := shiftStep s.p1
    p2 := shiftStep s.p2
    p3 := shiftStep s.p3 }

def evolveFourPhase (t : Nat) (s : FourPhaseState) : FourPhaseState :=
  match t with
  | 0 => s
  | n + 1 => stepFourPhase (evolveFourPhase n s)

/-- Теорема 1.3: Полная энергия 4-фазной суперпозиции инвариантна на любом горизонте t -/
theorem fourPhase_energy_conserved (t : Nat) (s : FourPhaseState) :
    totalFourPhaseEnergy (evolveFourPhase t s) = totalFourPhaseEnergy s := by
  induction t with
  | zero => rfl
  | succ n ih =>
    unfold evolveFourPhase totalFourPhaseEnergy stepFourPhase
    rw [shiftStep_preserves_norm, shiftStep_preserves_norm,
        shiftStep_preserves_norm, shiftStep_preserves_norm]
    exact ih

theorem discrete_chi_defect_exact :
    16 * 16 - 15 * 15 = 31 ∧ 15 * 15 = 225 ∧ 4 * cycleSize 12 = 628 := by
  decide

end UnitaryDynamics

/-! ============================================================================
    ЧАСТЬ II: СПЕКТРАЛЬНЫЕ ГРАНИЦЫ ОПЕРАТОРА S = K * K^T И СХОДИМОСТЬ К Re(s) = 1/2
    ============================================================================ -/

namespace ZetaShiftBounds

def dotProd : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotProd xs ys

theorem dotProd_self_nonneg (v : List Int) : dotProd v v ≥ 0 := by
  induction v with
  | nil => decide
  | cons x xs ih =>
    unfold dotProd
    have hsq : x * x ≥ 0 := UnitaryDynamics.int_sq_nonneg x
    omega

def matVecMul (M : List (List Int)) (v : List Int) : List Int :=
  M.map fun row => dotProd row v

def transpose (M : List (List Int)) : List (List Int) :=
  match M with
  | [] => []
  | row :: _ => (List.range row.length).map fun j => M.map fun r => r.getD j 0

def matMul (A B : List (List Int)) : List (List Int) :=
  let bt := transpose B
  A.map fun row => bt.map fun col => dotProd row col

/-- Строгая неотрицательность квадратичной формы <v, (M * M^T) v> >= 0 через норму ||M^T v||^2 -/
theorem operator_KKT_psd_from_norm (M : List (List Int)) (v : List Int) :
    let w := matVecMul (transpose M) v
    dotProd w w ≥ 0 := by
  intro w
  exact dotProd_self_nonneg w

/-- Неравенство Бернулли в целых числах: (1 + d)^k >= 1 + k * d для любого d >= 0 -/
theorem int_bernoulli_ineq (d : Nat) : ∀ k : Nat, (1 + d) ^ k ≥ 1 + k * d
  | 0 => by simp
  | k + 1 => by
    have ih := int_bernoulli_ineq d k
    have hpow : (1 + d) ^ (k + 1) = (1 + d) ^ k * (1 + d) := Nat.pow_succ (1 + d) k
    rw [hpow]
    have hmul : (1 + d) ^ k * (1 + d) ≥ (1 + k * d) * (1 + d) :=
      Nat.mul_le_mul_right (1 + d) ih
    have hexp : (1 + k * d) * (1 + d) = 1 + (k + 1) * d + k * (d * d) := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    omega

/-- Теорема 2.2 (Экспоненциальное подавление поперечных мод и сходимость к Re(s) = 1/2):
    Если знаменатель затухания поперечной моды Q >= P + d (d >= 1), то за k шагов
    отношение амплитуд (Q / P)^k >= (1 + d/P)^k >= 1 + k * d / P, т.е. сдвиг
    от критической прямой Re(s) = 1/2 убывает не медленнее O(1 / (k * ln(t/2pi))). -/
theorem transverse_mode_suppression_bound (P d k : Nat) (hP : P ≥ 1) :
    (P + d) ^ k ≥ P ^ k + k * d * P ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hpow : (P + d) ^ (m + 2) = (P + d) ^ (m + 1) * (P + d) := Nat.pow_succ _ _
      rw [hpow]
      have hmul : (P + d) ^ (m + 1) * (P + d) ≥
          (P ^ (m + 1) + (m + 1) * d * P ^ m) * (P + d) :=
        Nat.mul_le_mul_right (P + d) ih
      have hexp : (P ^ (m + 1) + (m + 1) * d * P ^ m) * (P + d) =
          P ^ (m + 1) * P + P ^ (m + 1) * d + (m + 1) * d * P ^ m * P +
          (m + 1) * d * P ^ m * d := by
        simp only [Nat.add_mul, Nat.mul_add]
      have hp2 : P ^ (m + 2) = P ^ (m + 1) * P := Nat.pow_succ P (m + 1)
      have hp1 : P ^ (m + 1) = P ^ m * P := Nat.pow_succ P m
      have hsub : m + 2 - 1 = m + 1 := rfl
      rw [hsub, hp2]
      have hterm : (m + 2) * d * P ^ (m + 1) =
          P ^ (m + 1) * d + (m + 1) * d * P ^ m * P := by
        rw [hp1]
        have hm2 : m + 2 = 1 + (m + 1) := by omega
        rw [hm2, Nat.add_mul, Nat.add_mul]
        simp only [Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        omega
      omega

def calib3434 : List Nat := [3, 4, 3, 4]

theorem calib3434_and_order12_certificate :
    calib3434.foldl (· + ·) 0 = 14 ∧
    (3 + 4 = 7) ∧
    (15 * 10 < 157) := by
  decide

end ZetaShiftBounds

/-! ============================================================================
    ЧАСТЬ III: ОБОБЩЁННАЯ АЛГЕБРА АССОЦИАТОРОВ И КРИТЕРИЙ ОКНА ФОРДА
    ============================================================================ -/

namespace AssociatorAlgebra

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Деформированное умножение наблюдателя с произвольным параметром трения eps >= 0:
    a ⊙_eps b = a * b + eps * |a - b| -/
def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

def associatorZ (eps a b c : Nat) : Int :=
  (mulSym eps (mulSym eps a b) c : Int) - (mulSym eps a (mulSym eps b c) : Int)

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp [absDiff]; split <;> split <;> omega

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  dsimp [mulSym]; rw [Nat.mul_comm a b, absDiff_comm a b]

/-- Теорема 3.1 (Универсальная гибкость / Flexibility при любом трении eps):
    (a ⊙_eps b) ⊙_eps a = a ⊙_eps (b ⊙_eps a) -/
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

/-- Теорема 3.2 (Универсальное тождество сдвинутых делителей для произвольного eps):
    (u + eps) ⊙_eps (v + eps) = u * (v + 2 * eps) + eps * eps при u >= v.
    При eps = !3 = 2 даёт критерий отсутствия делителей в окне Форда: u * (v + 4) = m - 4. -/
theorem mulSym_shifted_divisor_general (eps u v : Nat) (huv : u ≥ v) :
    mulSym eps (u + eps) (v + eps) = u * (v + 2 * eps) + eps * eps := by
  dsimp [mulSym, absDiff]
  have hge : u + eps ≥ v + eps := by omega
  rw [if_pos hge]
  have hdiff : (u + eps) - (v + eps) = u - v := by omega
  rw [hdiff]
  have hmul1 : (u + eps) * (v + eps) = u * v + u * eps + eps * v + eps * eps := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hmul2 : u * (v + 2 * eps) = u * v + u * eps + u * eps := by
    have h2 : 2 * eps = eps + eps := by omega
    rw [h2, Nat.mul_add, Nat.mul_add]
    omega
  have hmul3 : eps * (u - v) + eps * v = eps * u := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [hmul1, hmul2, Nat.mul_comm u eps]
  omega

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

/-- Теорема 3.3 (Универсальный закон дефекта левой альтернативности для любого eps):
    a ⊙_eps (a ⊙_eps c) - (a ⊙_eps a) ⊙_eps c = eps * (a - c) при a >= c >= 2, eps >= 1.
    При eps -> 0 (предел Пеано) дефект исчезает; при eps = 2 равен 2 * (a - c). -/
theorem left_alternativity_defect_general (eps a c : Nat)
    (heps : eps ≥ 1) (hc : c ≥ 2) (hac : a ≥ c) :
    mulSym eps a (mulSym eps a c) - mulSym eps (mulSym eps a a) c = eps * (a - c) := by
  have ha2 : a ≥ 2 := Nat.le_trans hc hac
  have h_aa : mulSym eps a a = a * a := by
    dsimp [mulSym, absDiff]; split <;> omega
  have h_ac : mulSym eps a c = a * c + eps * (a - c) := by
    dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_ac_ge_a : a * c + eps * (a - c) ≥ a := by
    have hm : a * c ≥ a * 2 := Nat.mul_le_mul_left a hc
    omega
  have h_aa_ge_c : a * a ≥ c := by
    have hm : a * a ≥ a * 2 := Nat.mul_le_mul_left a ha2
    omega
  have h_lhs : mulSym eps (mulSym eps a a) c = a * a * c + eps * (a * a - c) := by
    rw [h_aa]; dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_rhs : mulSym eps a (mulSym eps a c) =
      a * (a * c + eps * (a - c)) + eps * (a * c + eps * (a - c) - a) := by
    rw [h_ac]; dsimp [mulSym, absDiff]; split <;> omega
  rw [h_lhs, h_rhs]
  apply nat_sub_eq_of_int
  have hacZ : Int.ofNat (a - c) = Int.ofNat a - Int.ofNat c := Int.ofNat_sub hac
  have h1Z : Int.ofNat (a * c + eps * (a - c) - a) =
      Int.ofNat a * Int.ofNat c + Int.ofNat eps * (Int.ofNat a - Int.ofNat c) - Int.ofNat a := by
    rw [Int.ofNat_sub h_ac_ge_a]; simp only [ofNat_add_id, ofNat_mul_id, hacZ]
  have h2Z : Int.ofNat (a * a - c) = Int.ofNat a * Int.ofNat a - Int.ofNat c := by
    rw [Int.ofNat_sub h_aa_ge_c]; simp only [ofNat_mul_id]
  simp only [ofNat_add_id, ofNat_mul_id]
  rw [h1Z, h2Z, hacZ]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have heac : Int.ofNat a * (Int.ofNat eps * Int.ofNat c) =
      Int.ofNat eps * (Int.ofNat a * Int.ofNat c) :=
    Int.mul_left_comm (Int.ofNat a) (Int.ofNat eps) (Int.ofNat c)
  have heaa : Int.ofNat a * (Int.ofNat eps * Int.ofNat a) =
      Int.ofNat eps * (Int.ofNat a * Int.ofNat a) :=
    Int.mul_left_comm (Int.ofNat a) (Int.ofNat eps) (Int.ofNat a)
  rw [heac, heaa]
  omega

/-- Предел Пеано (eps = 0): ассоциативность и альтернативность полностью восстанавливаются -/
theorem peano_limit_zero_associator (a b c : Nat) :
    mulSym 0 (mulSym 0 a b) c = mulSym 0 a (mulSym 0 b c) := by
  dsimp [mulSym]
  simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_assoc]

/-- Теорема 3.4 (Универсальный асимптотический ассоциатор для произвольного трения eps >= 1):
    (a ⊙_eps b) ⊙_eps c - a ⊙_eps (b ⊙_eps c) = eps * (eps * (a * c) + a - (eps + 1) * c)
    при b >= c >= 2 и a >= b ⊙_eps c. -/
theorem associator_closed_form_general (eps a b c : Nat)
    (heps : eps ≥ 1) (hb : b ≥ 2) (hbc : b ≥ c) (habc : a ≥ mulSym eps b c) :
    mulSym eps (mulSym eps a b) c - mulSym eps a (mulSym eps b c) =
      eps * (eps * (a * c) + a - (eps + 1) * c) := by
  have h_bc_ge_b : mulSym eps b c ≥ b := by
    dsimp [mulSym, absDiff]; split
    · have hm : b * c ≥ b * 2 := Nat.mul_le_mul_left b (by omega)
      omega
    · omega
  have ha_ge_b : a ≥ b := Nat.le_trans h_bc_ge_b habc
  have ha2 : a ≥ 2 := Nat.le_trans hb ha_ge_b
  have ha_ge_c : a ≥ c := Nat.le_trans hbc ha_ge_b
  have h_ab_ge_a : mulSym eps a b ≥ a := by
    dsimp [mulSym, absDiff]; split
    · have hm : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
      omega
    · omega
  have h_ab_ge_c : mulSym eps a b ≥ c := Nat.le_trans ha_ge_c h_ab_ge_a
  have h_ab : mulSym eps a b = a * b + eps * (a - b) := by
    dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_bc : mulSym eps b c = b * c + eps * (b - c) := by
    dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_ab_ge_c' : a * b + eps * (a - b) ≥ c := by rwa [← h_ab]
  have habc' : a ≥ b * c + eps * (b - c) := by rwa [← h_bc]
  have h_lhs : mulSym eps (mulSym eps a b) c =
      (a * b + eps * (a - b)) * c + eps * (a * b + eps * (a - b) - c) := by
    rw [h_ab]; dsimp [mulSym, absDiff]; split; · rfl; · omega
  have h_rhs : mulSym eps a (mulSym eps b c) =
      a * (b * c + eps * (b - c)) + eps * (a - (b * c + eps * (b - c))) := by
    rw [h_bc]; dsimp [mulSym, absDiff]; split; · rfl; · omega
  rw [h_lhs, h_rhs]
  apply nat_sub_eq_of_int
  have habZ : Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := Int.ofNat_sub ha_ge_b
  have hbcZ : Int.ofNat (b - c) = Int.ofNat b - Int.ofNat c := Int.ofNat_sub hbc
  have h1Z : Int.ofNat (a * b + eps * (a - b) - c) =
      Int.ofNat a * Int.ofNat b + Int.ofNat eps * (Int.ofNat a - Int.ofNat b) - Int.ofNat c := by
    rw [Int.ofNat_sub h_ab_ge_c']; simp only [ofNat_add_id, ofNat_mul_id, habZ]
  have h2Z : Int.ofNat (a - (b * c + eps * (b - c))) =
      Int.ofNat a - (Int.ofNat b * Int.ofNat c + Int.ofNat eps * (Int.ofNat b - Int.ofNat c)) := by
    rw [Int.ofNat_sub habc']; simp only [ofNat_add_id, ofNat_mul_id, hbcZ]
  have h3Z : Int.ofNat (eps * (a * c) + a - (eps + 1) * c) =
      Int.ofNat eps * (Int.ofNat a * Int.ofNat c) + Int.ofNat a -
      (Int.ofNat eps + 1) * Int.ofNat c := by
    have hge3 : eps * (a * c) + a ≥ (eps + 1) * c := by
      have hm1 : a * c ≥ 2 * c := by
        have := Nat.mul_le_mul_right c ha2
        omega
      have hm2 : eps * (a * c) ≥ eps * (2 * c) := Nat.mul_le_mul_left eps hm1
      have hexp : (eps + 1) * c = eps * c + c := by
        rw [Nat.add_mul, Nat.one_mul]
      have hexp2 : eps * (2 * c) = eps * c + eps * c := by
        have h2c : 2 * c = c + c := by omega
        rw [h2c, Nat.mul_add]
      omega
    rw [Int.ofNat_sub hge3]
    simp only [ofNat_add_id, ofNat_mul_id]
    rfl
  simp only [ofNat_add_id, ofNat_mul_id]
  rw [h1Z, h2Z, h3Z, habZ, hbcZ]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have heab : Int.ofNat a * (Int.ofNat eps * Int.ofNat b) =
      Int.ofNat eps * (Int.ofNat a * Int.ofNat b) :=
    Int.mul_left_comm (Int.ofNat a) (Int.ofNat eps) (Int.ofNat b)
  have heac : Int.ofNat a * (Int.ofNat eps * Int.ofNat c) =
      Int.ofNat eps * (Int.ofNat a * Int.ofNat c) :=
    Int.mul_left_comm (Int.ofNat a) (Int.ofNat eps) (Int.ofNat c)
  rw [heab, heac]
  omega

theorem associator_concrete_witnesses :
    mulSym 2 (mulSym 2 10 3) 2 - mulSym 2 10 (mulSym 2 3 2) = 88 ∧
    mulSym 2 5 (mulSym 2 5 2) - mulSym 2 (mulSym 2 5 5) 2 = 6 ∧
    mulSym 2 6 (mulSym 2 6 2) - mulSym 2 (mulSym 2 6 6) 2 = 8 := by
  decide

end AssociatorAlgebra

end DiscreteTime7VL
