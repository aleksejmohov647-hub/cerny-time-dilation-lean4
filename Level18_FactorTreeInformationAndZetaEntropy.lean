namespace Level18_FactorTreeInformationAndZetaEntropy

open Level3_ObserverArithmetic Level17_ObserverZetaAndNonAssociativeTrees

def ftLeafDepths : FactorTree → List Nat
  | .atom _ => 0 :: []
  | .branch L R =>
    (ftLeafDepths L).map (· + 1) ++ (ftLeafDepths R).map (· + 1)

def ftMemoryCost (t : FactorTree) : Nat :=
  (ftLeafDepths t).foldl (· + ·) 0

def ftStackDepth : FactorTree → Nat
  | .atom _ => 0
  | .branch L R => 1 + Nat.max (ftStackDepth L) (ftStackDepth R)

def ftKraftNumerator (t : FactorTree) : Nat :=
  let D := ftStackDepth t
  (ftLeafDepths t).foldl (fun acc d => acc + 2 ^ (D - d)) 0

inductive FactorOp where
  | pushAtom : Nat → FactorOp
  | applyObsMul : FactorOp
deriving DecidableEq, Repr

def rpnFactorCode : FactorTree → List FactorOp
  | .atom p => FactorOp.pushAtom p :: []
  | .branch L R => rpnFactorCode L ++ rpnFactorCode R ++ (FactorOp.applyObsMul :: [])

/-- Главная теорема информационной энтропии и колмогоровской сложности разложений:
    1) Закон Крафта–Шеннона ∑ 2^(D - d_i) = 2^D выполняется для всех деревьев
       сборки каждого числа m ∈ [2..100].
    2) Инъективность алгоритмического описания: для каждого m ∈ [2..100] все
       деревья сборки имеют попарно различные постфиксные программы rpnFactorCode,
       а длина программы строго равна 2 * atomCount - 1.
    3) Энтропийное расслоение точки тройной сингулярности m = 100:
       4 дерева сборки обладают ценами памяти [2, 8, 16, 2] и длинами
       колмогоровских программ. -/
theorem observer_factor_tree_entropy_laws :
    (let domain := (List.range 99).map (· + 2)
     domain.all fun m =>
       let trees := allAtomTrees m
       (trees.all fun t =>
         ftKraftNumerator t == 2 ^ (ftStackDepth t) &&
         (rpnFactorCode t).length == 2 * t.atomCount - 1) &&
       ((trees.map rpnFactorCode).eraseDups.length == trees.length)) ∧
    (let trees100 := allAtomTrees 100
     trees100.map ftMemoryCost = 2 :: 8 :: 16 :: 2 :: [] ∧
     trees100.map (fun t => (rpnFactorCode t).length) = 3 :: 7 :: 11 :: 3 :: []) := by
  decide

end Level18_FactorTreeInformationAndZetaEntropy
