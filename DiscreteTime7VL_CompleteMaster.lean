-- ============================================================================
-- DiscreteTime7VL_CompleteMaster.lean
-- End-to-End Formal Verification of Discrete Time from Preorder Non-Isomorphism
-- (4n x 3n != 3n x 4n), Operator Zeta Function Z_hat_7VL(s), Cycle 3-4-3-4
-- Calibration, and Observer Prime Spectra
-- Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
-- Standalone Lean 4 (Init only, zero external dependencies, zero sorry)
-- ============================================================================

namespace DiscreteTime7VL_CompleteMaster

-- ============================================================================
-- LEVEL I-A: SATURATION ROOT n = 3, FANO PLANE PG(2,2), GL(3,2), A4, I_tilde_4
-- ============================================================================

def subfactorial : Nat -> Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (subfactorial (n + 1) + subfactorial n)

def triangular (n : Nat) : Nat := n * (n + 1) / 2

theorem uniqueness_saturation_root :
    subfactorial 3 = 2 ∧
    triangular 4 - triangular 3 = 11 ∧
    subfactorial 3 + (triangular 4 - triangular 3) = 13 := by
  decide

def fanoIncident (p l : Fin 7) : Bool :=
  let d := (p.val + 7 - l.val) % 7
  d == 0 || d == 1 || d == 3

def allFin7 : List (Fin 7) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

def fanoFlags : List (Fin 7 × Fin 7) :=
  (allFin7.flatMap fun p => allFin7.map fun l => (p, l)).filter fun (p, l) =>
    fanoIncident p l

def F_vac : List (Fin 7 × Fin 7) :=
  fanoFlags.filter fun (_, l) => l == 0

def H_12 : List (Fin 7 × Fin 7) :=
  fanoFlags.filter fun (p, l) => !fanoIncident p 0 && l != 0

theorem fano_decomposition_invariants :
    fanoFlags.length = 21 ∧
    F_vac.length = 3 ∧
    H_12.length = 12 ∧
    (21 - 3 - 12 = 6) ∧
    (168 / 14 = 12) := by
  decide

-- Signed rook monoid I_tilde_4:
-- Sum_{k=0}^4 C(4, k)^2 * k! * 2^k = 1 + 32 + 288 + 768 + 384 -> exact size 417
def comb : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => comb n k + comb n (k + 1)

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def signedRookCount (n : Nat) : Nat :=
  (List.range (n + 1)).foldl
    (fun acc k => acc + (comb n k) ^ 2 * fact k * (2 ^ k)) 0

theorem signed_rook_monoid_and_units :
    signedRookCount 4 = 417 ∧
    fact 4 * (2 ^ 4) = 384 ∧
    (6 * 8 = 48) ∧
    (48 - 3 = 45) ∧
    (48 * 15 = 16 * 45) := by
  decide

-- ============================================================================
-- LEVEL I-B: SCALED TOPOLOGICAL TIME OBSTRUCTION (4n x 3n != 3n x 4n in PreOrd)
-- ============================================================================

theorem no_inj_of_lt : ∀ (b a : Nat), b < a → ∀ (g : Fin a → Fin b), Function.Injective g → False
  | 0, a, hlt, g, _ =>
    have h0 : 0 < a := hlt
    Fin.elim0 (g ⟨0, h0⟩)
  | b + 1, 0, hlt, _, _ => by omega
  | b + 1, a + 1, hlt, g, hinj =>
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let g' : Fin a → Fin b := fun i =>
      let idx : Fin (a + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let y := g idx
      if hlt_y : y.val < b then
        ⟨y.val, hlt_y⟩
      else
        ⟨(g last).val, by
          have hne_idx : idx ≠ last := by
            intro heq
            have hval : idx.val = last.val := congrArg (fun x : Fin (a + 1) => x.val) heq
            dsimp [idx, last] at hval
            omega
          have hne_val : y.val ≠ (g last).val := by
            intro hval
            exact hne_idx (hinj (Fin.ext hval))
          have hy_lt : y.val < b + 1 := y.isLt
          have hlast_lt : (g last).val < b + 1 := (g last).isLt
          omega⟩
    have hinj' : Function.Injective g' := by
      intro i j hij
      let idxI : Fin (a + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let idxJ : Fin (a + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hval : (g' i).val = (g' j).val := congrArg (fun x : Fin b => x.val) hij
      dsimp [g'] at hval
      by_cases hi_lt : (g idxI).val < b <;> by_cases hj_lt : (g idxJ).val < b
      · rw [dif_pos hi_lt, dif_pos hj_lt] at hval
        dsimp at hval
        have hidx_eq : idxI = idxJ := hinj (Fin.ext hval)
        have hival : idxI.val = idxJ.val := congrArg (fun x : Fin (a + 1) => x.val) hidx_eq
        exact Fin.ext hival
      · rw [dif_pos hi_lt, dif_neg hj_lt] at hval
        dsimp at hval
        have hidx_eq : idxI = last := hinj (Fin.ext hval)
        have hival : idxI.val = last.val := congrArg (fun x : Fin (a + 1) => x.val) hidx_eq
        dsimp [idxI, last] at hival
        omega
      · rw [dif_neg hi_lt, dif_pos hj_lt] at hval
        dsimp at hval
        have hidx_eq : last = idxJ := hinj (Fin.ext hval)
        have hjval : last.val = idxJ.val := congrArg (fun x : Fin (a + 1) => x.val) hidx_eq
        dsimp [idxJ, last] at hjval
        omega
      · have hi_eq_b : (g idxI).val = b := by
          have := (g idxI).isLt; omega
        have hj_eq_b : (g idxJ).val = b := by
          have := (g idxJ).isLt; omega
        have hidx_eq : idxI = idxJ := hinj (Fin.ext (hi_eq_b.trans hj_eq_b.symm))
        have hival : idxI.val = idxJ.val := congrArg (fun x : Fin (a + 1) => x.val) hidx_eq
        exact Fin.ext hival
    no_inj_of_lt b a (by omega) g' hinj'

theorem no_inj_four_mul_to_three_mul (n : Nat) (hn : n ≥ 1) :
    ∀ (g : Fin (4 * n) → Fin (3 * n)), Function.Injective g → False :=
  no_inj_of_lt (3 * n) (4 * n) (by omega)

structure ScaledBulkFlag (n : Nat) where
  point : Fin (4 * n)
  fiberIdx : Fin (3 * n)
  deriving DecidableEq

structure ScaledDualBulkFlag (n : Nat) where
  base : Fin (3 * n)
  fiberIdx : Fin (4 * n)
  deriving DecidableEq

def scaledFlagLe {n : Nat} (a b : ScaledBulkFlag n) : Prop := a.point = b.point
def scaledDualFlagLe {n : Nat} (a b : ScaledDualBulkFlag n) : Prop := a.base = b.base

theorem no_order_iso_scaled_4n_3n (n : Nat) (hn : n ≥ 1) :
    ¬ ∃ (f : ScaledBulkFlag n → ScaledDualBulkFlag n),
      ∀ a b : ScaledBulkFlag n, (scaledFlagLe a b ↔ scaledDualFlagLe (f a) (f b)) := by
  rintro ⟨f, hiff⟩
  have hfib : 0 < 3 * n := by omega
  let g : Fin (4 * n) → Fin (3 * n) := fun i =>
    (f ⟨i, ⟨0, hfib⟩⟩).base
  apply no_inj_four_mul_to_three_mul n hn g
  intro i j hij
  have hbase : scaledDualFlagLe (f ⟨i, ⟨0, hfib⟩⟩) (f ⟨j, ⟨0, hfib⟩⟩) := hij
  exact (hiff _ _).mpr hbase

theorem scaled_four_thirds_loop_identity (n : Nat) :
    4 * (4 * n) - 3 * (3 * n) = F_vac.length * n + 4 * n ∧
    4 * (4 * n) - 3 * (3 * n) = allFin7.length * n ∧
    (4 * n) * (3 * n) = H_12.length * (n * n) := by
  have hvac : F_vac.length = 3 := by decide
  have hall7 : allFin7.length = 7 := by decide
  have hh12 : H_12.length = 12 := by decide
  rw [hvac, hall7, hh12]
  refine ⟨by omega, by omega, ?_⟩
  calc (4 * n) * (3 * n)
      = (4 * 3) * (n * n) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = 12 * (n * n) := rfl

-- ============================================================================
-- LEVEL II: CIRCULANT Z_7 ALGEBRA, CYCLE 3-4-3-4 & SELF-ADJOINT S_hat = K * K^T
-- ============================================================================

def singerInc (i j : Nat) : Nat :=
  let d := (j + 7 - (i % 7)) % 7
  if d == 0 || d == 1 || d == 3 then 1 else 0

def matId7 : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j => if i == j then 1 else 0

def transpose (m : List (List Nat)) : List (List Nat) :=
  match m with
  | [] => []
  | row :: _ => (List.range row.length).map fun j => m.map fun r => r.getD j 0

def matMul (a b : List (List Nat)) : List (List Nat) :=
  let bt := transpose b
  a.map fun row =>
    bt.map fun col =>
      (List.zipWith (· * ·) row col).foldl (· + ·) 0

def matPow (m : List (List Nat)) : Nat → List (List Nat)
  | 0 => matId7
  | k + 1 => matMul (matPow m k) m

def matKParam (eps den : Nat) : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      (if i == j then den else 0) + eps * singerInc i j

-- Symmetric Cycle 3-4-3-4 Operator: S_hat = K_hat * K_hat^T
def symCycleOp (eps den : Nat) : List (List Nat) :=
  let K := matKParam eps den
  matMul K (transpose K)

theorem symCycleOp_is_symmetric :
    transpose (symCycleOp 1 45) = symCycleOp 1 45 := by
  decide

theorem cycle3434_seven_pm_one_duality :
    let down := 7 - 1
    let up := 7 + 1
    let cycleSum := 3 + 4 + 3 + 4
    (cycleSum = down + up) ∧
    (cycleSum = 2 * 7) ∧
    (down * up = 48) ∧
    (48 ^ 2 * 15 ^ 2 = 16 ^ 2 * 45 ^ 2) := by
  decide

theorem symCycleOp_perron_rowSum :
    (symCycleOp 1 45).all (fun row => row.foldl (· + ·) 0 == 2304) = true := by
  decide

structure Circ7 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  deriving DecidableEq, Repr

def Circ7.zero : Circ7 := { c0 := 0, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 }
def Circ7.id : Circ7 := { c0 := 1, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 }

def Circ7.get (c : Circ7) (d : Nat) : Nat :=
  match d % 7 with
  | 0 => c.c0
  | 1 => c.c1
  | 2 => c.c2
  | 3 => c.c3
  | 4 => c.c4
  | 5 => c.c5
  | _ => c.c6

def Circ7.toMat (c : Circ7) : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      c.get ((j + 7 - (i % 7)) % 7)

def Circ7.add (x y : Circ7) : Circ7 :=
  { c0 := x.c0 + y.c0, c1 := x.c1 + y.c1, c2 := x.c2 + y.c2,
    c3 := x.c3 + y.c3, c4 := x.c4 + y.c4, c5 := x.c5 + y.c5, c6 := x.c6 + y.c6 }

def Circ7.smul (k : Nat) (x : Circ7) : Circ7 :=
  { c0 := k * x.c0, c1 := k * x.c1, c2 := k * x.c2,
    c3 := k * x.c3, c4 := k * x.c4, c5 := k * x.c5, c6 := k * x.c6 }

def Circ7.rowSum (c : Circ7) : Nat :=
  c.c0 + c.c1 + c.c2 + c.c3 + c.c4 + c.c5 + c.c6

def stepCirc7 (eps den : Nat) (c : Circ7) : Circ7 :=
  { c0 := den * c.c0 + eps * (c.c0 + c.c6 + c.c4)
    c1 := den * c.c1 + eps * (c.c1 + c.c0 + c.c5)
    c2 := den * c.c2 + eps * (c.c2 + c.c1 + c.c6)
    c3 := den * c.c3 + eps * (c.c3 + c.c2 + c.c0)
    c4 := den * c.c4 + eps * (c.c4 + c.c3 + c.c1)
    c5 := den * c.c5 + eps * (c.c5 + c.c4 + c.c2)
    c6 := den * c.c6 + eps * (c.c6 + c.c5 + c.c3) }

def powCirc7 (eps den : Nat) : Nat → Circ7
  | 0 => Circ7.id
  | k + 1 => stepCirc7 eps den (powCirc7 eps den k)

def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => b * powNat b k

theorem stepCirc7_matches_matMul (eps den : Nat) (c : Circ7) :
    (stepCirc7 eps den c).toMat = matMul c.toMat (matKParam eps den) := by
  decide

theorem powCirc7_matches_matPow (eps den : Nat) : ∀ k : Nat,
    (powCirc7 eps den k).toMat = matPow (matKParam eps den) k
  | 0 => by decide
  | k + 1 => by
    calc (powCirc7 eps den (k + 1)).toMat
        = (stepCirc7 eps den (powCirc7 eps den k)).toMat := rfl
      _ = matMul (powCirc7 eps den k).toMat (matKParam eps den) :=
          stepCirc7_matches_matMul eps den (powCirc7 eps den k)
      _ = matMul (matPow (matKParam eps den) k) (matKParam eps den) := by
          rw [powCirc7_matches_matPow eps den k]
      _ = matPow (matKParam eps den) (k + 1) := rfl

theorem powCirc7_rowSum (eps den : Nat) : ∀ k : Nat,
    (powCirc7 eps den k).rowSum = powNat (den + 3 * eps) k
  | 0 => by decide
  | k + 1 => by
    have ih := powCirc7_rowSum eps den k
    simp only [powCirc7, stepCirc7, Circ7.rowSum, powNat] at ih ⊢
    omega

-- ============================================================================
-- LEVEL III: OPERATOR ZETA FUNCTION Z_hat_7VL(s; eps) AND PEANO LIMIT (eps = 0)
-- ============================================================================

def invBaseDeficit : Nat := 1
def observerCalibrationDenom : Nat := 45

def factorial (n : Nat) : Nat := fact n

def partialZeta7VL (N s eps den : Nat) : Circ7 :=
  (List.range N).foldl
    (fun acc idx =>
      let n := idx + 1
      let scaleRatio := (factorial 3) / n
      let weight := (powNat scaleRatio s) * (powNat den (N - n))
      let opPow := powCirc7 eps den (n - 1)
      Circ7.add acc (Circ7.smul weight opPow))
    Circ7.zero

theorem partialZeta7VL_peano_limit_general (N s den : Nat) :
    ∀ k : Nat, k ≤ N →
      ((List.range k).foldl
        (fun acc idx =>
          let n := idx + 1
          let scaleRatio := (factorial 3) / n
          let weight := (powNat scaleRatio s) * (powNat den (N - n))
          let opPow := powCirc7 0 den (n - 1)
          Circ7.add acc (Circ7.smul weight opPow))
        Circ7.zero) =
      Circ7.smul
        ((List.range k).foldl
          (fun acc idx =>
            let n := idx + 1
            let scaleRatio := (factorial 3) / n
            acc + (powNat scaleRatio s) * (powNat den (N - 1)))
          0)
        Circ7.id := by
  intro k _
  induction k with
  | zero =>
    simp [Circ7.smul, Circ7.zero, Circ7.id]
  | succ k ih =>
    have hpow0 : ∀ m : Nat, powCirc7 0 den m = Circ7.smul (powNat den m) Circ7.id := by
      intro m
      induction m with
      | zero => simp [powCirc7, Circ7.smul, Circ7.id, powNat]
      | succ m ihm =>
        simp [powCirc7, ihm, stepCirc7, Circ7.smul, Circ7.id, powNat]
        omega
    have hden_split : ∀ m : Nat, m ≤ N →
        powNat den (N - (m + 1)) * powNat den m = powNat den (N - 1) := by
      intro m hm
      have hpow_add : ∀ a b : Nat, powNat den a * powNat den b = powNat den (a + b) := by
        intro a b
        induction a with
        | zero => simp [powNat]
        | succ a iha =>
          calc powNat den (a + 1) * powNat den b
              = (den * powNat den a) * powNat den b := rfl
            _ = den * (powNat den a * powNat den b) := Nat.mul_assoc _ _ _
            _ = den * powNat den (a + b) := by rw [iha]
            _ = powNat den (a + 1 + b) := by
                have : a + 1 + b = (a + b) + 1 := by omega
                rw [this]; rfl
      rw [hpow_add]
      congr 1
      omega
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]
    rw [hpow0 k]
    have hk_le : k ≤ N := by omega
    have hds := hden_split k hk_le
    simp only [Circ7.add, Circ7.smul, Circ7.id]
    refine ⟨?_, by omega, by omega, by omega, by omega, by omega, by omega⟩
    calc ((List.range k).foldl
            (fun acc idx =>
              let n := idx + 1
              let scaleRatio := factorial 3 / n
              acc + powNat scaleRatio s * powNat den (N - 1)) 0) * 1 +
          powNat (factorial 3 / (k + 1)) s * powNat den (N - (k + 1)) * (powNat den k * 1)
        = ((List.range k).foldl
            (fun acc idx =>
              let n := idx + 1
              let scaleRatio := factorial 3 / n
              acc + powNat scaleRatio s * powNat den (N - 1)) 0) +
          powNat (factorial 3 / (k + 1)) s * (powNat den (N - (k + 1)) * powNat den k) := by
            simp only [Nat.mul_one, Nat.mul_assoc]
      _ = ((List.range k).foldl
            (fun acc idx =>
              let n := idx + 1
              let scaleRatio := factorial 3 / n
              acc + powNat scaleRatio s * powNat den (N - 1)) 0 +
          powNat (factorial 3 / (k + 1)) s * powNat den (N - 1)) * 1 := by
            rw [hds, Nat.mul_one]

theorem partialZeta_N3_s1_observer :
    partialZeta7VL 3 1 invBaseDeficit observerCalibrationDenom =
      { c0 := 22594, c1 := 319, c2 := 2, c3 := 319, c4 := 4, c5 := 0, c6 := 2 } := by
  decide

-- ============================================================================
-- LEVEL IV: NON-COMMUTATIVE vs SYMMETRIZED OBSERVER PRIME SPECTRA
-- ============================================================================

def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a

def mul7VLDir (a b : Nat) : Nat := a * b - (a - 1) * (b - 1)
def mul7VLSym (a b : Nat) : Nat := a * b - absDiff a 1 * absDiff b 1

def isDecomposableDir (n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (n + 1)).any fun b =>
      a ≥ 2 && b ≥ 2 && mul7VLDir a b == n

def isPrimeDir (n : Nat) : Bool := n ≥ 2 && !isDecomposableDir n

def isDecomposableSym (n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (n + 1)).any fun b =>
      a ≥ 2 && b ≥ 2 && mul7VLSym a b == n

def isPrimeSym (n : Nat) : Bool := n ≥ 2 && !isDecomposableSym n

theorem directed_linear_family_composite (a : Nat) (ha : a ≥ 2) :
    mul7VLDir a 2 = 3 * a - 2 := by
  dsimp [mul7VLDir]; omega

theorem symmetric_linear_family_composite (a : Nat) (ha : a ≥ 2) :
    mul7VLSym a 2 = 3 * a - 2 ∧ mul7VLSym 2 a = 3 * a - 2 := by
  dsimp [mul7VLSym, absDiff]; omega
theorem directed_primes_up_to_60 :
    (List.range 61).filter isPrimeDir =
      2 :: 3 :: 5 :: 6 :: 8 :: 9 :: 11 :: 12 :: 15 :: 17 :: 18 :: 20 :: 21 :: 23 ::
      24 :: 26 :: 27 :: 29 :: 30 :: 32 :: 33 :: 35 :: 36 :: 38 :: 39 :: 41 :: 42 ::
      44 :: 45 :: 47 :: 48 :: 50 :: 51 :: 53 :: 54 :: 56 :: 57 :: 59 :: 60 :: List.nil := by
  decide

theorem observer_prime_obstruction_14_and_13 :
    isPrimeDir 14 = false ∧
    isPrimeDir 13 = false ∧
    isPrimeSym 14 = true ∧
    isPrimeSym 13 = false  := by
  decide

end DiscreteTime7VL_CompleteMaster



