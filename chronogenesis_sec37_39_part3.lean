    stNode.t_obs = stL.t_obs + stR.t_obs + 1 ∧
    stNode.t_env = (stL.t_env * stR.t_env + frobeniusClock q 1) % projMod q ∧
    stNode.t_sys ≤ stNode.t_obs ∧
    stNode.t_obs < 2 ^ stNode.t_sys := by
  dsimp only [CatTree.triChrono, CatTree.height, CatTree.internalTicks]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold CatTree.projTrace CatTree.eval obsMul frobeniusClock
    simp only [Nat.mul_one]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  · exact catTree_height_le_internalTicks (CatTree.node l r)
  · exact catTree_internalTicks_lt_two_pow_height (CatTree.node l r)

def midyOrbitSix (q : Nat) : List Nat :=
  (List.range 6).map (fun m => ((q + 1) ^ m) % projMod q)

theorem seven_plus_minus_one_architecture :
    (7 - 1 = 6) ∧
    (midyOrbitSix 2 = [1, 3, 2, 6, 4, 5]) ∧
    ((midyOrbitSix 2).eraseDups.length = 6) ∧
    (((2 + 1) ^ 6) % projMod 2 = 1) ∧
    (projMod 2 = 7) ∧
    (7 + 1 = 8) ∧
    (2 ^ 3 = 8) ∧
    ((reachableProjResidues 2 7).length = 7) ∧
    ((reachableProjResidues 2 8).length = 7) ∧
    (reachableProjResidues 2 8 = reachableProjResidues 2 7) := by
  decide

theorem fano_stationary_for_all_k_ge_8 (k : Nat) (hk : 8 ≤ k) :
    SameResidueSet (reachableProjResidues 2 k) (reachableProjResidues 2 7) := by
  have h78 : reachableProjResidues 2 8 = reachableProjResidues 2 7 := by decide
  apply attractor_stationary_from_fixed_point 2 7
  intro r
  rw [h78]
  exact hk
