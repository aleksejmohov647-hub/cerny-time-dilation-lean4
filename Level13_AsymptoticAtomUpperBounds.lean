namespace Level13_AsymptoticAtomUpperBounds

open Level0_Difference Level3_ObserverArithmetic

/-- Решето Наблюдателя в (ℕ, ⊙₂):
    Для любого фиксированного v ≥ 0 и любого u ≥ v число m = (v + 4) * u + 4
    строго является ⊙₂-составным: m = (u + 2) ⊙₂ (v + 2), поэтому ¬ IsDeformedAtom m. -/
theorem observer_sieve_progression_composite (v u : Nat) (huv : u ≥ v) :
    ¬ IsDeformedAtom ((v + 4) * u + 4) := by
  intro ⟨_, hatom⟩
  have hmul : obsMul (u + 2) (v + 2) = (v + 4) * u + 4 := by
    rw [unique_friction_quantum_threshold.2 huv]
    rw [Nat.mul_comm u (v + 4)]
  exact hatom (u + 2) (v + 2) (by omega) (by omega) hmul

/-- Следствие 1 (Закон кратных 4): Любое число вида 4 * k при k ≥ 2 (т.е. 8, 12, 16, 20...)
    является ⊙₂-составным: 4 * k = (k + 1) ⊙₂ 2. -/
theorem multiple_of_four_not_atom (k : Nat) (hk : k ≥ 2) :
    ¬ IsDeformedAtom (4 * k) := by
  have h := observer_sieve_progression_composite 0 (k - 1) (by omega)
  have heq : (0 + 4) * (k - 1) + 4 = 4 * k := by omega
  rw [heq] at h
  exact h

/-- Следствие 2 (Прогрессия 5u + 4): Любое число вида 5 * u + 4 при u ≥ 1 (9, 14, 19, 24...)
    является ⊙₂-составным: 5 * u + 4 = (u + 2) ⊙₂ 3. -/
theorem prog_five_plus_four_not_atom (u : Nat) (hu : u ≥ 1) :
    ¬ IsDeformedAtom (5 * u + 4) := by
  have h := observer_sieve_progression_composite 1 u hu
  exact h

/-- Монотонное убывание плотности ⊙₂-атомов на расширяющихся масштабах:
    - [0..100]:  48 атомов (48.0%)
    - [0..500]:  186 атомов (37.2%)
    - [0..2000]: 614 атомов (30.7%) -/
theorem deformed_atoms_asymptotic_decay :
    let c100  := ((List.range 101).filter isAtomBool).length
    let c500  := ((List.range 501).filter isAtomBool).length
    let c2000 := ((List.range 2001).filter isAtomBool).length
    (c100 = 48 ∧ c500 = 186 ∧ c2000 = 614) ∧
    (c500 * 100 < c100 * 500) ∧
    (c2000 * 500 < c500 * 2000) := by
  decide

end Level13_AsymptoticAtomUpperBounds
