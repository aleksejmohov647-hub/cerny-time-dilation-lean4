def popcount5 (m : Fin 32) : Nat :=
  ((m.val &&& 1) >>> 0) + ((m.val &&& 2) >>> 1) + ((m.val &&& 4) >>> 2) +
  ((m.val &&& 8) >>> 3) + ((m.val &&& 16) >>> 4)

abbrev SpinMonomial := CInt × Fin 32

def wittRaise (k : Fin 5) (m : Fin 32) : Option SpinMonomial :=
  if ((m.val >>> k.val) &&& 1) == 1 then none
  else
    let s := jwSign m k.val
    let m' : Fin 32 := ⟨m.val ||| (1 <<< k.val), by
      have hm := m.isLt
      fin_cases k <;> simp <;> omega⟩
    some ((s, 0), m')

def wittLower (k : Fin 5) (m : Fin 32) : Option SpinMonomial :=
  if ((m.val >>> k.val) &&& 1) == 0 then none
  else
    let s := jwSign m k.val
    let m' : Fin 32 := ⟨m.val ^^^ (1 <<< k.val), by
      have hm := m.isLt
      fin_cases k <;> simp <;> omega⟩
    some ((s, 0), m')

def spinorStates16 : List (Fin 32) :=
  (List.finRange 32).filter fun m => popcount5 m % 2 == 0

def actBivector (a b : Fin 5) (m : Fin 32) : Option SpinMonomial :=
  if a == b then
    if ((m.val >>> a.val) &&& 1) == 1 then some ((1, 0), m) else none
  else
    match wittLower b m with
    | none => none
    | some (z1, m1) =>
      match wittRaise a m1 with
      | none => none
      | some (z2, m2) => some (cMul z1 z2, m2)

def pointSectorIndices : List (Fin 5) :=
  (List.finRange 5).filter fun k => k.val < observerPointFiberDim

def lineSectorIndices : List (Fin 5) :=
  (List.finRange 5).filter fun k =>
    observerPointFiberDim ≤ k.val && k.val < observerPointFiberDim + observerLineFiberDim

def su3OrbitDim (m : Fin 32) : Nat :=
  let imgs := pointSectorIndices.flatMap fun a =>
    pointSectorIndices.filterMap fun b =>
      (actBivector a b m).map (fun x => x.2)
  (m :: imgs).eraseDups.length

def su2OrbitDim (m : Fin 32) : Nat :=
  let imgs := lineSectorIndices.flatMap fun c =>
    lineSectorIndices.filterMap fun d =>
      (actBivector c d m).map (fun x => x.2)
  (m :: imgs).eraseDups.length

def tracelessGrading (alpha beta : Int) (m : Fin 32) : Int :=
  let qPt : Int := (((m.val &&& 1) >>> 0) + ((m.val &&& 2) >>> 1) + ((m.val &&& 4) >>> 2) : Nat)
  let qLn : Int := (((m.val &&& 8) >>> 3) + ((m.val &&& 16) >>> 4) : Nat)
  alpha * qPt + beta * qLn

theorem hypothesis_clifford10_intertwiner_and_spinor_multiplet :
    (∀ A : Fin 10, ∀ row col : Fin 32,
      let (zOct, targetOct) := gammaOctAction A col
      let lhs := cMul (getU row targetOct) zOct
      let (zWittInv, srcWitt) := gammaWittAction A row
      let rhs := cMul (cConj zWittInv) (getU srcWitt col)
      lhs = rhs) ∧
    (spinorStates16.filter fun m => su3OrbitDim m == 3 && su2OrbitDim m == 2 && tracelessGrading (-2) 3 m == 1).length = 6 ∧
    (spinorStates16.filter fun m => su3OrbitDim m == 3 && su2OrbitDim m == 1 && tracelessGrading (-2) 3 m == -4).length = 3 ∧
    (spinorStates16.filter fun m => su3OrbitDim m == 3 && su2OrbitDim m == 1 && tracelessGrading (-2) 3 m == 2).length = 3 ∧
    (spinorStates16.filter fun m => su3OrbitDim m == 1 && su2OrbitDim m == 2 && tracelessGrading (-2) 3 m == -3).length = 2 ∧
    (spinorStates16.filter fun m => su3OrbitDim m == 1 && su2OrbitDim m == 1 && tracelessGrading (-2) 3 m == 6).length = 1 ∧
    (spinorStates16.filter fun m => su3OrbitDim m == 1 && su2OrbitDim m == 1 && tracelessGrading (-2) 3 m == 0).length = 1 := by
  decide

end PhysicsSandbox

theorem chronogenesis_v27_foundational_kernel :
    (∀ {α : Type} (obs : α → α → Level0_Difference.Bit),
      ¬ ∃ s : α, ∀ x : α, obs s x = !(obs x x)) ∧
    (∀ n : Nat, n ≥ 3 →
      (Level0_Difference.delta (n + 1) - Level0_Difference.delta n =
       Level0_Difference.channelCapacity n ↔ n = Level0_Difference.saturationDim)) ∧
    (Level0_Difference.derivedFrictionQuantum = 2 ∧
     Nat.Prime Level0_Difference.derivedFrictionQuantum) ∧
    (∀ p : Level1_FanoLogic.FanoPt,
      p ∉ Level1_FanoLogic.polarLineOfPoint p) ∧
    (∃ a b c : Level1_FanoLogic.FanoLattice,
      a.meet (b.join c) ≠ (a.meet b).join (a.meet c)) ∧
    (Level2_OctonionsAndTamariTime.allNonAssocTriples.length = 168) ∧
    (∀ eps : Nat, eps ≥ 1 →
      (Level3_ObserverArithmetic.mulSym eps eps eps = 4 ↔ eps = 2)) ∧
    (∀ a b c : Nat, b ≥ 2 → a ≥ b → b ≥ c →
      Level3_ObserverArithmetic.obsMul b c ≥ a →
      Level3_ObserverArithmetic.obsMul (Level3_ObserverArithmetic.obsMul a b) c + 2 * (b - c) =
      Level3_ObserverArithmetic.obsMul a (Level3_ObserverArithmetic.obsMul b c) + 2 * (a - b) * (2 * c + 3)) ∧
    (∀ q d : Nat, 1 ≤ q → 1 ≤ d → d ≤ q * q + q →
      ∃ x y : Nat, Level4_UniversalCover.inBlockA q x ∧
        Level4_UniversalCover.inBlockB q y ∧
        (x + y) % Level4_UniversalCover.modN q = d) ∧
    (Level5_E8GolayAndMagicSquare.e8Roots.length = 240) ∧
    (Level5_E8GolayAndMagicSquare.golay24WeightSpectrum.foldl (· + ·) 0 = 4096) ∧
    (Level6_TamariK4AndPregeometricTime.k4States.length = 14 ∧
     Level6_TamariK4AndPregeometricTime.k4Edges.length = 21 ∧
     ∀ u ∈ Level6_TamariK4AndPregeometricTime.k4States,
       ∀ v ∈ Level6_TamariK4AndPregeometricTime.reachableFuture u,
         u ∉ Level6_TamariK4AndPregeometricTime.reachableFuture v) ∧
    Level7_OctonionPentagonCocycle.octonion_maclane_pentagon_cocycle.2.1 ∧
    (Level8_ObserverFactorizationBranching.obsFactorPairs 16 = (5, 2) :: (4, 4) :: [] ∧
     Level3_ObserverArithmetic.obsMul 2 10 = 28 ∧
     Level3_ObserverArithmetic.obsMul 2 (Level3_ObserverArithmetic.obsMul 2 3) = 28) ∧
    (∀ e ∈ Level6_TamariK4AndPregeometricTime.k4Edges,
      Level9_PregeometricInformationEntropy.leafDepths e.1 ≠
      Level9_PregeometricInformationEntropy.leafDepths e.2) := by
  refine ⟨fun obs => Level0_Difference.cantor_diagonal_observer_split obs,
          Level0_Difference.structural_minimality_of_n3.2.2.2,
          Level0_Difference.structural_minimality_of_n3.2.2.1,
          Level1_FanoLogic.observer_object_inversion_duality.2.2,
          Level1_FanoLogic.fano_orthomodular_quantum_logic.2.2.2.2.2,
          Level2_OctonionsAndTamariTime.tamari_associator_orientation.1,
          Level3_ObserverArithmetic.unique_friction_quantum_threshold.1,
          Level3_ObserverArithmetic.associator_closed_form_ordered,
          Level4_UniversalCover.universal_zero_hole_cover,
          Level5_E8GolayAndMagicSquare.e8_root_system_240_closed.1,
          Level5_E8GolayAndMagicSquare.golay24_exact_spectrum.1,
          ⟨Level6_TamariK4AndPregeometricTime.tamari_k4_pregeometric_time_arrow.1,
           Level6_TamariK4AndPregeometricTime.tamari_k4_pregeometric_time_arrow.2.1,
           Level6_TamariK4AndPregeometricTime.tamari_k4_pregeometric_time_arrow.2.2.2.1⟩,
          Level7_OctonionPentagonCocycle.octonion_maclane_pentagon_cocycle.2.1,
          ⟨Level8_ObserverFactorizationBranching.observer_factorization_paradoxes.1,
           Level8_ObserverFactorizationBranching.observer_factorization_paradoxes.2.2.1.1,
           Level8_ObserverFactorizationBranching.observer_factorization_paradoxes.2.2.1.2⟩,
          Level9_PregeometricInformationEntropy.k4_information_profile_dynamics.2.2.2.1⟩

end ChronogenesisCoreV27
