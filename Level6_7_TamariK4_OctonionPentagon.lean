namespace Level6_TamariK4AndPregeometricTime

open Level0_Difference Level2_OctonionsAndTamariTime

inductive AssocTree where
  | leaf : AssocTree
  | node : AssocTree → AssocTree → AssocTree
deriving DecidableEq, Repr

def catalanTrees : Nat → List AssocTree
  | 0 => .leaf :: []
  | n + 1 =>
    (List.range (n + 1)).flatMap fun k =>
      (catalanTrees k).flatMap fun L =>
        (catalanTrees (n - k)).map fun R =>
          .node L R

def tamariStep : AssocTree → List AssocTree
  | .leaf => []
  | .node L R =>
    let rootMove := match L with
      | .node X Y => (.node X (.node Y R)) :: []
      | .leaf => []
    let leftMoves := (tamariStep L).map fun L' => .node L' R
    let rightMoves := (tamariStep R).map fun R' => .node L R'
    rootMove ++ leftMoves ++ rightMoves

def k4States : List AssocTree := catalanTrees 3

def k4Edges : List (AssocTree × AssocTree) :=
  k4States.flatMap fun u => (tamariStep u).map fun v => (u, v)

def reachableFuture (u : AssocTree) : List AssocTree :=
  let s1 := tamariStep u
  let s2 := s1.flatMap tamariStep
  let s3 := s2.flatMap tamariStep
  let s4 := s3.flatMap tamariStep
  (s1 ++ s2 ++ s3 ++ s4).eraseDups

def pastOriginK4 : AssocTree :=
  .node (.node (.node .leaf .leaf) .leaf) .leaf

def futureSinkK4 : AssocTree :=
  .node .leaf (.node .leaf (.node .leaf .leaf))

theorem tamari_k4_pregeometric_time_arrow :
    (k4States.length = 14) ∧
    (k4Edges.length = 21) ∧
    (∀ u ∈ k4States, u ∉ reachableFuture u) ∧
    (∀ u ∈ k4States, ∀ v ∈ reachableFuture u, u ∉ reachableFuture v) ∧
    (futureSinkK4 ∈ reachableFuture pastOriginK4) ∧
    (∃ mid2 ∈ tamariStep pastOriginK4,
      futureSinkK4 ∈ tamariStep mid2) ∧
    (∃ m1 ∈ tamariStep pastOriginK4, ∃ m2 ∈ tamariStep m1,
      futureSinkK4 ∈ tamariStep m2) := by
  decide

end Level6_TamariK4AndPregeometricTime


namespace Level7_OctonionPentagonCocycle

open Level0_Difference Level2_OctonionsAndTamariTime

abbrev OctVec := Fin 8 → Int

def octZero : OctVec := fun _ => 0

def octBasisVec (i : OctBasis) : OctVec :=
  fun k => if k == i then 1 else 0

def octAdd (u v : OctVec) : OctVec :=
  fun k => u k + v k

def octSub (u v : OctVec) : OctVec :=
  fun k => u k - v k

def octMulVec (u v : OctVec) : OctVec :=
  fun k =>
    (List.finRange 8).foldl (fun acc i =>
      (List.finRange 8).foldl (fun acc2 j =>
        let (s, idx) := octMulBasis i j
        if idx == k then acc2 + u i * v j * s else acc2) acc) 0

def octAssocVec (u v w : OctVec) : OctVec :=
  octSub (octMulVec (octMulVec u v) w) (octMulVec u (octMulVec v w))

def imagBasis7 : List OctBasis :=
  (1 : OctBasis) :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: []

def octEq (u v : OctVec) : Bool :=
  (List.finRange 8).all fun k => u k == v k

theorem octonion_maclane_pentagon_cocycle :
    let quads := imagBasis7.flatMap fun i =>
      imagBasis7.flatMap fun j =>
        imagBasis7.flatMap fun k =>
          imagBasis7.map fun l => (i, j, k, l)
    (quads.length = 2401) ∧
    (quads.all fun (i, j, k, l) =>
      let a := octBasisVec i
      let b := octBasisVec j
      let c := octBasisVec k
      let d := octBasisVec l
      let path2 := octAdd (octAssocVec (octMulVec a b) c d)
                          (octAssocVec a b (octMulVec c d))
      let path3 := octAdd (octAdd (octMulVec (octAssocVec a b c) d)
                                  (octAssocVec a (octMulVec b c) d))
                          (octMulVec a (octAssocVec b c d))
      octEq path2 path3) ∧
    ((quads.filter fun (i, j, k, l) =>
      let a := octBasisVec i
      let b := octBasisVec j
      let c := octBasisVec k
      let d := octBasisVec l
      let totalDefect := octAdd (octAssocVec (octMulVec a b) c d)
                                (octAssocVec a b (octMulVec c d))
      !octEq totalDefect octZero).length = 1764) := by
  decide

end Level7_OctonionPentagonCocycle
