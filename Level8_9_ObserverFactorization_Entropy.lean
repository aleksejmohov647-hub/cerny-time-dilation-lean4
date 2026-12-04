namespace Level8_ObserverFactorizationBranching

open Level0_Difference Level3_ObserverArithmetic

def obsFactorPairs (m : Nat) : List (Nat × Nat) :=
  (List.range (m + 1)).flatMap fun a =>
    (List.range (a + 1)).filterMap fun b =>
      if a ≥ 2 && b ≥ 2 && obsMul a b == m then some (a, b) else none

theorem observer_factorization_paradoxes :
    (obsFactorPairs 16 = (5, 2) :: (4, 4) :: []) ∧
    (isAtomBool 2 = true ∧ isAtomBool 3 = true ∧ isAtomBool 10 = true) ∧
    (obsMul 2 10 = 28 ∧ obsMul 2 (obsMul 2 3) = 28) ∧
    (obsFactorPairs 14 = (4, 3) :: [] ∧ obsMul (obsMul 2 2) 3 = 14) ∧
    (((List.range 59).map (· + 2)).filter (fun m => (obsFactorPairs m).length == 0)).length = 28 ∧
    (((List.range 59).map (· + 2)).filter (fun m => (obsFactorPairs m).length == 1)).length = 28 ∧
    (((List.range 59).map (· + 2)).filter (fun m => (obsFactorPairs m).length ≥ 2) =
      16 :: 28 :: 52 :: []) := by
  decide

end Level8_ObserverFactorizationBranching


namespace Level9_PregeometricInformationEntropy

open Level6_TamariK4AndPregeometricTime

def leafDepths : AssocTree → List Nat
  | .leaf => 0 :: []
  | .node L R =>
    (leafDepths L).map (· + 1) ++ (leafDepths R).map (· + 1)

def memoryCost (t : AssocTree) : Nat :=
  (leafDepths t).foldl (· + ·) 0

def stackDepth : AssocTree → Nat
  | .leaf => 0
  | .node L R => 1 + Nat.max (stackDepth L) (stackDepth R)

def balancedCenterK4 : AssocTree :=
  .node (.node .leaf .leaf) (.node .leaf .leaf)

theorem k4_information_profile_dynamics :
    (memoryCost pastOriginK4 = 9 ∧ stackDepth pastOriginK4 = 3) ∧
    (memoryCost futureSinkK4 = 9 ∧ stackDepth futureSinkK4 = 3) ∧
    (memoryCost balancedCenterK4 = 8 ∧ stackDepth balancedCenterK4 = 2) ∧
    (∀ e ∈ k4Edges, leafDepths e.1 ≠ leafDepths e.2) ∧
    ((k4Edges.filter fun e => memoryCost e.2 < memoryCost e.1).length = 6) ∧
    ((k4Edges.filter fun e => memoryCost e.2 > memoryCost e.1).length = 6) ∧
    ((k4Edges.filter fun e => memoryCost e.2 == memoryCost e.1).length = 9) := by
  decide

end Level9_PregeometricInformationEntropy
