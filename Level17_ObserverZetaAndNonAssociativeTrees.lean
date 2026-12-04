namespace Level17_ObserverZetaAndNonAssociativeTrees

open Level0_Difference Level3_ObserverArithmetic Level8_ObserverFactorizationBranching

/-- Строгая монотонность ⊙₂ при a, b ≥ 2:
    произведение строго больше каждого из сомножителей (гарантия конечности
    любого дерева разложения и отсутствия петель факторизации). -/
theorem obsMul_strict_growth (a b : Nat) (ha : a ≥ 2) (hb : b ≥ 2) :
    obsMul a b > a ∧ obsMul a b > b := by
  change mulSym 2 a b > a ∧ mulSym 2 a b > b
  dsimp [mulSym, absDiff]
  split <;> constructor <;> nlinarith

/-- Полное атомарное дерево факторизации в неассоциативной магме (ℕ, ⊙₂). -/
inductive FactorTree where
  | atom : Nat → FactorTree
  | branch : FactorTree → FactorTree → FactorTree
deriving DecidableEq, Repr

def FactorTree.eval : FactorTree → Nat
  | .atom p => p
  | .branch L R => obsMul L.eval R.eval

def FactorTree.atomCount : FactorTree → Nat
  | .atom _ => 1
  | .branch L R => L.atomCount + R.atomCount

/-- Рекурсивный поиск всех упорядоченных (L.eval ≥ R.eval) атомарных деревьев числа m. -/
def allAtomTreesAux : Nat → Nat → List FactorTree
  | 0, _ => []
  | fuel + 1, m =>
    if isAtomBool m then [.atom m]
    else
      (obsFactorPairs m).flatMap fun (a, b) =>
        (allAtomTreesAux fuel a).flatMap fun tA =>
          (allAtomTreesAux fuel b).map fun tB =>
            .branch tA tB

def allAtomTrees (m : Nat) : List FactorTree :=
  allAtomTreesAux 10 m

/-- Главная теорема спектральной теории и дзета-ветвления в (ℕ, ⊙₂):
    1) Спектр кратности бинарных разложений r₂(m) на [2..100]:
       46 атомов (r₂=0), 47 однозначных (r₂=1), 6 двойных (r₂=2), и ровно 1 тройная
       точка бифуркации (r₂=3) — число 100.
    2) Первая тройная сингулярность (100): 100 = 2 ⊙₂ 46 = 4 ⊙₂ 22 = 10 ⊙₂ 10.
    3) Неассоциативный спектр полных атомарных деревьев числа 100:
       существует ровно 4 полных дерева разложения с числом атомов {2, 2, 4, 6}
       (одно число одновременно имеет длину разложения 2, 4 и 6!). -/
theorem observer_zeta_branching_spectrum :
    let domain := (List.range 99).map (· + 2)
    let r0 := domain.filter (fun m => (obsFactorPairs m).length == 0)
    let r1 := domain.filter (fun m => (obsFactorPairs m).length == 1)
    let r2 := domain.filter (fun m => (obsFactorPairs m).length == 2)
    let r3 := domain.filter (fun m => (obsFactorPairs m).length == 3)
    (r0.length = 46 ∧ r1.length = 47 ∧ r2.length = 6 ∧ r3 = 100 :: []) ∧
    (obsFactorPairs 100 = (46, 2) :: (22, 4) :: (10, 10) :: []) ∧
    (let trees100 := allAtomTrees 100
     trees100.length = 4 ∧
     trees100.all (fun t => t.eval == 100) ∧
     trees100.map FactorTree.atomCount = 2 :: 4 :: 6 :: 2 :: []) := by
  decide

end Level17_ObserverZetaAndNonAssociativeTrees
