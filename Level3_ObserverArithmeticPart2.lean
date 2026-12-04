private theorem mulSym2_of_ge {x y : Nat} (hxy : x ≥ y) :
    mulSym 2 x y = x * y + 2 * (x - y) := by
  dsimp [mulSym, absDiff]; split <;> omega

private theorem mulSym2_of_lt {x y : Nat} (hxy : x < y) :
    mulSym 2 x y = x * y + 2 * (y - x) := by
  dsimp [mulSym, absDiff]; split <;> omega

private theorem mulSym2_ge_left_of_ge {a b : Nat} (hb : b ≥ 2) (hab : a ≥ b) :
    mulSym 2 a b ≥ a := by
  rw [mulSym2_of_ge hab]
  have hmul : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
  omega

private theorem expand_rhs_prod (u d2 c k : Nat) :
    (2 + u + d2) * (2 * c + u * c + 2 * k) =
      4 * c + 4 * (u * c) + u * (u * c) + 2 * (d2 * c) + d2 * (u * c) +
      4 * k + 2 * (u * k) + 2 * (d2 * k) := by
  simp only [Nat.add_mul, Nat.mul_add]
  have t1 : 2 * (2 * c) = 4 * c := (Nat.mul_assoc 2 2 c).symm
  have t2 : u * (2 * c) = 2 * (u * c) := by ac_rfl
  have t3 : d2 * (2 * c) = 2 * (d2 * c) := by ac_rfl
  have t4 : 2 * (2 * k) = 4 * k := (Nat.mul_assoc 2 2 k).symm
  have t5 : u * (2 * k) = 2 * (u * k) := by ac_rfl
  have t6 : d2 * (2 * k) = 2 * (d2 * k) := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6]
  omega

private theorem lhs_canonical (u d2 c k : Nat) (_hbc : 2 + u = c + k) :
    mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c + 2 * c =
      4 * c + 4 * (u * c) + u * (u * c) + 4 * (d2 * c) + d2 * (u * c) +
      2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) := by
  have hab : 2 + u + d2 ≥ 2 + u := by omega
  have hb : 2 + u ≥ 2 := by omega
  have hge_c : 2 + u ≥ c := by omega
  have h_ab_ge_c : mulSym 2 (2 + u + d2) (2 + u) ≥ c :=
    Nat.le_trans hge_c (Nat.le_trans hab (mulSym2_ge_left_of_ge hb hab))
  rw [mulSym2_of_ge h_ab_ge_c, mulSym2_of_ge hab]
  have hsub : 2 + u + d2 - (2 + u) = d2 := by omega
  rw [hsub]
  have h_ab : (2 + u + d2) * (2 + u) + 2 * d2 =
      4 + 4 * u + u * u + 4 * d2 + d2 * u := by
    simp only [Nat.add_mul, Nat.mul_add]
    have hu2 : u * 2 = 2 * u := Nat.mul_comm u 2
    rw [hu2]
    omega
  rw [h_ab]
  have h_abc : (4 + 4 * u + u * u + 4 * d2 + d2 * u) * c =
      4 * c + 4 * (u * c) + u * (u * c) + 4 * (d2 * c) + d2 * (u * c) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [h_abc, Nat.mul_sub_left_distrib]
  omega

theorem associator_closed_form_ordered (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : obsMul b c ≥ a) :
    obsMul (obsMul a b) c + 2 * (b - c) =
      obsMul a (obsMul b c) + 2 * (a - b) * (2 * c + 3) := by
  change mulSym 2 (mulSym 2 a b) c + 2 * (b - c) =
    mulSym 2 a (mulSym 2 b c) + 2 * (a - b) * (2 * c + 3)
  change mulSym 2 b c ≥ a at hcone
  have h_rhs_le : mulSym 2 a (mulSym 2 b c) + 2 * a =
      a * mulSym 2 b c + 2 * mulSym 2 b c := by
    have h1 : mulSym 2 a (mulSym 2 b c) =
        a * mulSym 2 b c + 2 * (mulSym 2 b c - a) := by
      by_cases heq : a = mulSym 2 b c
      · subst heq; rw [mulSym2_of_ge (Nat.le_refl _)]
      · have hlt : a < mulSym 2 b c := by omega
        rw [mulSym2_of_lt hlt]
    rw [h1, Nat.mul_sub_left_distrib]
    omega
  have ⟨u, hu⟩ : ∃ u, b = 2 + u := ⟨b - 2, by omega⟩
  subst hu
  have ⟨d2, hd2⟩ : ∃ d2, a = 2 + u + d2 := ⟨a - (2 + u), by omega⟩
  subst hd2
  have ⟨k, hck⟩ : ∃ k, 2 + u = c + k := ⟨2 + u - c, by omega⟩
  have hsub_bc : 2 + u - c = k := by omega
  have hsub_ab : 2 + u + d2 - (2 + u) = d2 := by omega
  have h_bc_val : mulSym 2 (2 + u) c = 2 * c + u * c + 2 * k := by
    rw [mulSym2_of_ge (by omega : 2 + u ≥ c), hsub_bc]
    simp only [Nat.add_mul]
  rw [hsub_bc, hsub_ab]
  suffices h_eq :
      (mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c + 2 * c) + 2 * k + 2 * (2 + u + d2) =
      (mulSym 2 (2 + u + d2) (mulSym 2 (2 + u) c) + 2 * (2 + u + d2)) +
      2 * d2 * (2 * c + 3) + 2 * c by
    omega
  rw [lhs_canonical u d2 c k hck, h_rhs_le, h_bc_val, expand_rhs_prod u d2 c k]
  have hu_ck : 2 * u + u * u = u * c + u * k := by
    calc 2 * u + u * u = u * 2 + u * u := by rw [Nat.mul_comm 2 u]
      _ = u * (2 + u) := (Nat.mul_add u 2 u).symm
      _ = u * (c + k) := by rw [hck]
      _ = u * c + u * k := Nat.mul_add u c k
  have hd2_ck : 2 * d2 + d2 * u = d2 * c + d2 * k := by
    calc 2 * d2 + d2 * u = d2 * 2 + d2 * u := by rw [Nat.mul_comm 2 d2]
      _ = d2 * (2 + u) := (Nat.mul_add d2 2 u).symm
      _ = d2 * (c + k) := by rw [hck]
      _ = d2 * c + d2 * k := Nat.mul_add d2 c k
  have h_target : 2 * d2 * (2 * c + 3) = 4 * (d2 * c) + 6 * d2 := by
    calc 2 * d2 * (2 * c + 3) = 2 * d2 * (2 * c) + 2 * d2 * 3 := Nat.mul_add _ _ _
      _ = 4 * (d2 * c) + 6 * d2 := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have h_sum1 : 2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) =
      8 + 4 * u + 2 * (2 * u + u * u) + 4 * d2 + 2 * (2 * d2 + d2 * u) := by
    simp only [Nat.mul_add]; omega
  rw [h_target, h_sum1, hu_ck, hd2_ck]
  simp only [Nat.mul_add]
  omega

theorem left_alternativity_defect (a c : Nat)
    (ha : a ≥ 2) (hac : a ≥ c) (hcone : obsMul a c ≥ a) :
    obsMul a (obsMul a c) - obsMul (obsMul a a) c = 2 * (a - c) := by
  have h := associator_closed_form_ordered a a c ha (Nat.le_refl a) hac hcone
  simp only [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h
  omega

theorem obsMul_paradoxes :
    (∀ n : Nat, n ≥ 1 → obsMul 1 n = 3 * n - 2) ∧
    (obsMul (obsMul 2 2) 3 = 14) ∧
    (obsMul 2 (obsMul 2 3) = 28) ∧
    (obsMul (obsMul 2 2) 3 ≠ obsMul 2 (obsMul 2 3)) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro n hn
  change mulSym 2 1 n = 3 * n - 2
  dsimp [mulSym, absDiff]
  split <;> omega

def IsStdPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsDeformedAtom (m : Nat) : Prop :=
  m ≥ 2 ∧ ∀ a b : Nat, a ≥ 2 → b ≥ 2 → obsMul a b ≠ m

theorem shifted_prime_is_deformed_atom {p : Nat} (hp : IsStdPrime p) (hp7 : p ≥ 7) :
    IsDeformedAtom (p + 4) := by
  refine ⟨by omega, ?_⟩
  suffices hge : ∀ a b : Nat, a ≥ 2 → b ≥ 2 → a ≥ b → obsMul a b ≠ p + 4 by
    intro a b ha hb
    by_cases hab : a ≥ b
    · exact hge a b ha hb hab
    · change mulSym 2 a b ≠ p + 4
      rw [mulSym_comm]
      exact hge b a hb ha (Nat.le_of_not_ge hab)
  intro a b ha hb hab h_eq
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v + 2 := ⟨b - 2, by omega⟩
  have huv : u ≥ v := by omega
  rw [unique_friction_quantum_threshold.2 huv] at h_eq
  have hp_prod : u * (v + 4) = p := by omega
  have h_dvd : u ∣ p := ⟨v + 4, hp_prod.symm⟩
  rcases hp.2 u h_dvd with hu1 | hup
  · rw [hu1, Nat.one_mul] at hp_prod
    rw [hu1] at huv
    omega
  · rw [hup] at hp_prod
    have hp_pos : 0 < p := by omega
    have h4_lt : 1 < v + 4 := by omega
    have h_lt : p * 1 < p * (v + 4) := Nat.mul_lt_mul_of_pos_left h4_lt hp_pos
    rw [Nat.mul_one, hp_prod] at h_lt
    exact Nat.lt_irrefl p h_lt

def isAtomBool (m : Nat) : Bool :=
  if m < 2 then false
  else if m < 4 then true
  else if m == 4 then false
  else
    let target := m - 4
    let us := List.range (target / 4 + 1)
    !(us.any fun u =>
        u ≥ 1 && (List.range (u + 1)).any fun v => u * (v + 4) == target)

theorem deformed_atoms_up_to_100 :
    (obsMul 2 5 = 16 ∧ obsMul 4 4 = 16) ∧
    ((List.range 101).filter isAtomBool).length = 48 := by
  decide

end Level3_ObserverArithmetic
