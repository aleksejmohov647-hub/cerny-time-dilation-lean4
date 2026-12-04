namespace Level2_OctonionsAndTamariTime

open Level0_Difference Level1_FanoLogic

abbrev OctBasis := Fin stateSpaceCard

def octMulBasis (i j : OctBasis) : Int × OctBasis :=
  if i.val == 0 then (1, j)
  else if j.val == 0 then (1, i)
  else if i == j then (-1, 0)
  else
    let a := i.val - 1
    let b := j.val - 1
    let c := ((a + 1) ^^^ (b + 1)) - 1
    let sgn : Int :=
      if (b == (a + 1) % 7) || (b == (a + 3) % 7) || (a == (b + 2) % 7) then 1 else -1
    (sgn, ⟨c + 1, by omega⟩)

def octMulSigned (x y : Int × OctBasis) : Int × OctBasis :=
  let (s, k) := octMulBasis x.2 y.2
  (x.1 * y.1 * s, k)

def octAssociator (i j k : OctBasis) : Int × OctBasis :=
  let lhs := octMulSigned (octMulBasis i j) (1, k)
  let rhs := octMulSigned (1, i) (octMulBasis j k)
  (lhs.1 - rhs.1, lhs.2)

theorem four_counting_systems_and_sedenion_collapse :
    let hurwitzDims := (List.range hurwitzSystemCount).map (fun k => 2 ^ k)
    let e2 : OctBasis := 2
    let e3 : OctBasis := 3
    let e6 : OctBasis := 6
    let e7 : OctBasis := 7
    let p1a := octMulBasis e3 e6
    let p1b := octMulBasis e7 e2
    let p2a := octMulSigned (-1, e7) (1, e3)
    let p2b := octMulSigned (-1, e2) (1, e6)
    (hurwitzDims = 1 :: 2 :: 4 :: 8 :: []) ∧
    (hurwitzDims.length = 4) ∧
    (∀ i j : OctBasis, (octMulBasis i j).1 ≠ 0) ∧
    (p1a.2 = p1b.2 ∧ p1a.1 + p1b.1 = 0) ∧
    (p2a.2 = p2b.2 ∧ p2a.1 + p2b.1 = 0) := by
  decide

def allNonAssocTriples : List (OctBasis × OctBasis × OctBasis) :=
  let im : List OctBasis := (1 : OctBasis) :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: []
  im.flatMap fun i => im.flatMap fun j => im.filterMap fun k =>
    if (octAssociator i j k).1 != 0 then some (i, j, k) else none

theorem tamari_associator_orientation :
    (allNonAssocTriples.length = 168) ∧
    (allNonAssocTriples.length = psl27Elements.length) ∧
    (∀ t ∈ allNonAssocTriples,
      let (i, j, k) := t
      let asc := octAssociator i j k
      (asc.1 = 2 ∨ asc.1 = -2) ∧
      (octAssociator k j i).1 = - asc.1 ∧
      (octAssociator k j i).2 = asc.2) := by
  decide

end Level2_OctonionsAndTamariTime
