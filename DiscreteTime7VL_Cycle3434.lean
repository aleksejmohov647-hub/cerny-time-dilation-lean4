namespace DiscreteTime7VL_Cycle3434

/-! ### Cycle 3-4-3-4 Calibration, (7 ± 1) Bridge & Self-Adjoint Operator K * K^T
    Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
    Standalone Lean 4 (Init only, zero external dependencies, zero sorry) -/

def singerInc (i j : Nat) : Nat :=
  let d := (j + 7 - (i % 7)) % 7
  if d == 0 || d == 1 || d == 3 then 1 else 0

def matKParam (eps den : Nat) : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      (if i == j then den else 0) + eps * singerInc i j

def transpose (m : List (List Nat)) : List (List Nat) :=
  match m with
  | [] => []
  | row :: _ => (List.range row.length).map fun j => m.map fun r => r.getD j 0

def matMul (a b : List (List Nat)) : List (List Nat) :=
  let bt := transpose b
  a.map fun row =>
    bt.map fun col =>
      (List.zipWith (· * ·) row col).foldl (· + ·) 0

/-- Symmetric Cycle 3-4-3-4 Operator: S_hat = K_hat * K_hat^T -/
def symCycleOp (eps den : Nat) : List (List Nat) :=
  let K := matKParam eps den
  matMul K (transpose K)

/-- Theorem 1: Cycle 3-4-3-4 restores exact matrix symmetry (K * K^T)^T = K * K^T,
    collapsing the spectral phase split between transverse branches j = 3 and j = 4. -/
theorem symCycleOp_is_symmetric :
    transpose (symCycleOp 1 45) = symCycleOp 1 45 := by
  decide

/-- Theorem 2: Exact Duality between Cycle (3-4-3-4) and Corridor (7 ± 1):
    - Additive closure: 3 + 4 + 3 + 4 = (7 - 1) + (7 + 1) = 6 + 8 = 14 = 2 * 7
    - Multiplicative closure: (7 - 1) * (7 + 1) = 6 * 8 = 48 = |U(I_tilde_4)|
    - Squared Perron irreversibility: 48^2 * 15^2 = 16^2 * 45^2 (chi^2 = 256 / 225). -/
theorem cycle3434_seven_pm_one_duality :
    let down := 7 - 1
    let up := 7 + 1
    let cycleSum := 3 + 4 + 3 + 4
    (cycleSum = down + up) ∧
    (cycleSum = 2 * 7) ∧
    (down * up = 48) ∧
    (48 ^ 2 * 15 ^ 2 = 16 ^ 2 * 45 ^ 2) := by
  decide

/-- Theorem 3: Every row sum of S_hat = K * K^T equals 48^2 = 2304,
    preserving the macroscopic time arrow chi^2 = (16/15)^2 > 1. -/
theorem symCycleOp_perron_rowSum :
    (symCycleOp 1 45).all (fun row => row.foldl (· + ·) 0 == 2304) = true := by
  decide

end DiscreteTime7VL_Cycle3434
