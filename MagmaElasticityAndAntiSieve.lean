/-
  MagmaElasticityAndAntiSieve.lean
  Часть III: Эластичность факторизации, числа Ферма, анти-решето (ε² + 2p),
  двойственная теорема (ε² + p) и асимптотическая нижняя оценка π_ε(N)
-/

import MagmaAssociatorAndElasticity

namespace ShiftedMagma.Paradoxes

-- ----------------------------------------------------------------------------
-- Эластичность факторизации и числа Ферма в (M, ∘₂)
-- ----------------------------------------------------------------------------

theorem two_is_atom : IsAtom 2 2 := isAtomBool_sound 2 2 (by decide)

def towerTree : Nat → AssocTree
  | 0 => .leaf 2
  | k + 1 => .node (towerTree k) (towerTree k)

theorem towerTree_leafCount (k : Nat) : (towerTree k).leafCount = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [towerTree, AssocTree.leafCount, ih, Nat.pow_succ]; omega

theorem towerTree_allAtoms (k : Nat) : (towerTree k).allAtoms 2 := by
  induction k with
  | zero => exact two_is_atom
  | succ k ih => exact ⟨ih, ih⟩

theorem towerTree_eval (k : Nat) : (towerTree k).eval 2 = 2 ^ (2 ^ k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp [towerTree, AssocTree.eval, ih]
    unfold magMul absDiff
    rw [if_pos (Nat.le_refl _), Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    rw [← Nat.pow_add]
    congr 1
    simp [Nat.pow_succ]
    omega

theorem tower_long_decomposition (k : Nat) :
    IsAtomicDecomp 2 (2 ^ (2 ^ k)) (towerTree k) :=
  ⟨towerTree_eval k, towerTree_allAtoms k⟩

theorem short_pair_identity (m : Nat) (hm : m ≥ 1) :
    magMul 2 (2 ^ m + 1) 2 = 2 ^ (m + 2) := by
  have hge : 2 ^ m + 1 ≥ 2 := by
    have : 2 ^ m ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hm
    omega
  rw [magMul_of_ge hge]
  have hsub : 2 ^ m + 1 - 2 = 2 ^ m - 1 := by omega
  rw [hsub]
  have h1 : (2 ^ m + 1) * 2 = 2 * 2 ^ m + 2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ m) 2]
  have h2 : 2 * (2 ^ m - 1) = 2 * 2 ^ m - 2 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hpow_ge : 2 * 2 ^ m ≥ 2 := by
    have : 2 ^ m ≥ 1 := Nat.one_le_two_pow
    omega
  rw [h1, h2]
  have hsum : 2 * 2 ^ m + 2 + (2 * 2 ^ m - 2) = 4 * 2 ^ m := by omega
  rw [hsum]
  calc 4 * 2 ^ m = 2 ^ 2 * 2 ^ m := rfl
    _ = 2 ^ (2 + m) := (Nat.pow_add 2 2 m).symm
    _ = 2 ^ (m + 2) := by rw [Nat.add_comm 2 m]

theorem fermats_elasticity_certificate :
    IsAtomicDecomp 2 16 (.node (.leaf 5) (.leaf 2)) ∧
    IsAtomicDecomp 2 16 (towerTree 2) ∧
    IsAtomicDecomp 2 256 (.node (.leaf 17) (.leaf 2)) ∧
    IsAtomicDecomp 2 256 (towerTree 3) ∧
    IsAtomicDecomp 2 65536 (.node (.leaf 257) (.leaf 2)) ∧
    IsAtomicDecomp 2 65536 (towerTree 4) ∧
    IsAtomicDecomp 2 4294967296 (.node (.leaf 65537) (.leaf 2)) ∧
    IsAtomicDecomp 2 4294967296 (towerTree 5) := by
  have h5 : IsAtom 2 5 := isAtomBool_sound 2 5 (by decide)
  have h17 : IsAtom 2 17 := isAtomBool_sound 2 17 (by decide)
  have h257 : IsAtom 2 257 := isAtomBool_sound 2 257 (by decide)
  have h65537 : IsAtom 2 65537 := isAtomBool_sound 2 65537 (by decide)
  refine ⟨⟨by decide, ⟨h5, two_is_atom⟩⟩,
          tower_long_decomposition 2,
          ⟨by decide, ⟨h17, two_is_atom⟩⟩,
          tower_long_decomposition 3,
          ⟨by decide, ⟨h257, two_is_atom⟩⟩,
          tower_long_decomposition 4,
          ⟨by decide, ⟨h65537, two_is_atom⟩⟩,
          tower_long_decomposition 5⟩

-- ----------------------------------------------------------------------------
-- Анти-решето (ε² + 2p), двойственная теорема (ε² + p) и плотность π_ε(N)
-- ----------------------------------------------------------------------------

/-- Предикат простого числа на Nat. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

/-- 1. Двойственная теорема: если p — простое число и p ≥ ε + 2,
    то сдвинутый элемент n = ε² + p всегда является атомом в (M, ∘_ε). -/
theorem prime_shift_atom_theorem (eps p : Nat) (heps : eps ≥ 1)
    (hp_prime : IsPrimeNat p) (hp_ge : p ≥ eps + 2) :
    IsAtom eps (eps * eps + p) := by
  rcases hp_prime with ⟨hp2, hp_nodvd⟩
  apply isAtomBool_sound
  unfold isAtomBool
  have hn_ge2 : ¬ (eps * eps + p < 2) := by omega
  rw [if_neg hn_ge2]
  dsimp only
  have hn_gt_sq : ¬ (eps * eps + p ≤ eps * eps) := by omega
  rw [if_neg hn_gt_sq]
  apply checkDiv_gen_complete eps (eps * eps + p)
    (eps * eps + p - eps * eps) rfl (eps * eps + p) (eps + 2) (by omega)
  intro d hd_ge hd_sq hmod
  have hm_eq : eps * eps + p - eps * eps = p := by omega
  rw [hm_eq] at hmod
  have hd_le_p : d ≤ p := by
    by_cases hq0 : p / d = 0
    · have := Nat.div_add_mod p d
      rw [hq0, hmod, Nat.mul_zero, Nat.zero_add] at this
      have hrem := Nat.mod_lt p (by omega : 0 < d)
      omega
    · have hq1 : p / d ≥ 1 := by omega
      have := Nat.div_add_mod p d
      have hmul : 1 * d ≤ (p / d) * d := Nat.mul_le_mul_right d hq1
      omega
  by_cases hdp : d = p
  · subst hdp
    have h1 : p * p ≥ (eps + 2) * p := Nat.mul_le_mul_right p hp_ge
    have h2 : (eps + 2) * p = eps * p + 2 * p := Nat.add_mul eps 2 p
    have h3 : eps * p + 2 * p = p + 2 * eps * p - (eps * p - p) := by
      have : 2 * eps * p = eps * p + eps * p := by
        calc 2 * eps * p = (2 * eps) * p := Nat.mul_assoc 2 eps p
          _ = (eps + eps) * p := by congr 1; omega
          _ = eps * p + eps * p := Nat.add_mul eps eps p
      have : eps * p ≥ 1 * p := Nat.mul_le_mul_right p heps
      omega
    omega
  · exact hp_nodvd d (by omega) (by omega) hmod

/-- Вспомогательная лемма: если d делит 2*p, где p — нечётное простое, то d ∈ {1, 2, p, 2*p}. -/
private theorem dvd_two_mul_prime (p d : Nat) (hp_odd : p % 2 = 1)
    (hp_prime : ∀ k : Nat, 2 ≤ k → k < p → p % k ≠ 0)
    (hd0 : 0 < d) (hdvd : (2 * p) % d = 0) :
    d = 1 ∨ d = 2 ∨ d = p ∨ d = 2 * p := by
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hd2 : d = 2
  · exact Or.inr (Or.inl hd2)
  by_cases hdp : d = p
  · exact Or.inr (Or.inr (Or.inl hdp))
  by_cases hd2p : d = 2 * p
  · exact Or.inr (Or.inr (Or.inr hd2p))
  exfalso
  have hp_ge3 : p ≥ 3 := by
    have : p ≠ 0 := by omega
    have : p ≠ 1 := by omega
    have : p ≠ 2 := by omega
    omega
  let q := (2 * p) / d
  have hqd : q * d = 2 * p := by
    have := Nat.div_add_mod (2 * p) d
    rw [hdvd, Nat.add_zero, Nat.mul_comm] at this
    exact this
  have hq_ge2 : q ≥ 2 := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.zero_mul] at hqd; omega
    by_cases hq1 : q = 1
    · rw [hq1, Nat.one_mul] at hqd; exact hd2p hqd
    omega
  have hd_ge3 : d ≥ 3 := by omega
  have hlt_cases : d < p ∨ q < p := by
    by_cases h1 : d < p
    · exact Or.inl h1
    · right
      by_cases h2 : q < p
      · exact h2
      · have hprod : q * d ≥ p * p := Nat.mul_le_mul (by omega) (by omega)
        have hp_sq : p * p ≥ 3 * p := Nat.mul_le_mul_right p hp_ge3
        omega
  have h_no_small_dvd : ∀ k : Nat, 3 ≤ k → k < p → (2 * p) % k ≠ 0 := by
    intro k hk3 hkp hmodk
    by_cases hk_even : k % 2 = 0
    · let m := k / 2
      have hm_eq : 2 * m = k := by
        have := Nat.div_add_mod k 2
        omega
      have hm_ge2 : m ≥ 2 := by omega
      have hm_lt_p : m < p := by omega
      have hm_dvd_p : p % m = 0 := by
        let r := (2 * p) / k
        have hrk : r * k = 2 * p := by
          have := Nat.div_add_mod (2 * p) k
          rw [hmodk, Nat.add_zero, Nat.mul_comm] at this
          exact this
        have hrm : 2 * (r * m) = 2 * p := by
          calc 2 * (r * m) = r * (2 * m) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = r * k := by rw [hm_eq]
            _ = 2 * p := hrk
        have hp_rm : p = r * m := by omega
        rw [hp_rm, Nat.mul_mod_left]
      exact hp_prime m hm_ge2 hm_lt_p hm_dvd_p
    · let s := (2 * p) / k
      have hsk : s * k = 2 * p := by
        have := Nat.div_add_mod (2 * p) k
        rw [hmodk, Nat.add_zero, Nat.mul_comm] at this
        exact this
      have hs_even : s % 2 = 0 := by
        by_cases hs_odd : s % 2 = 1
        · have h_odd_prod : (s * k) % 2 = 1 := by
            rw [Nat.mul_mod, hs_odd, (by omega : k % 2 = 1)]
          omega
        · omega
      let t := s / 2
      have ht_eq : 2 * t = s := by
        have := Nat.div_add_mod s 2
        omega
      have hp_tk : p = t * k := by
        have : 2 * (t * k) = 2 * p := by
          calc 2 * (t * k) = (2 * t) * k := (Nat.mul_assoc 2 t k).symm
            _ = s * k := by rw [ht_eq]
            _ = 2 * p := hsk
        omega
      have hk_dvd_p : p % k = 0 := by
        rw [hp_tk, Nat.mul_mod_left]
      exact hp_prime k (by omega) hkp hk_dvd_p
  rcases hlt_cases with hdp_lt | hqp_lt
  · exact h_no_small_dvd d hd_ge3 hdp_lt hdvd
  · have hq_ge3 : q ≥ 3 := by
      by_cases hq2 : q = 2
      · rw [hq2] at hqd; exact hdp (by omega)
      omega
    have hq_dvd : (2 * p) % q = 0 := by
      rw [← hqd, Nat.mul_mod_right]
    exact h_no_small_dvd q hq_ge3 hqp_lt hq_dvd

/-- 2. Анти-решето: n = ε² + 2p является атомом при любом простом p > 2ε + 1,
    хотя классический сдвиг n - ε² = 2p — чётное составное число! -/
theorem even_shift_atom_paradox (eps p : Nat) (heps : eps ≥ 2) (hp_odd : p % 2 = 1)
    (hp_gt : p > 2 * eps + 1)
    (hp_prime : ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0) :
    IsAtom eps (eps * eps + 2 * p) := by
  apply isAtomBool_sound
  unfold isAtomBool
  have hn_ge2 : ¬ (eps * eps + 2 * p < 2) := by omega
  rw [if_neg hn_ge2]
  dsimp only
  have hn_gt_sq : ¬ (eps * eps + 2 * p ≤ eps * eps) := by omega
  rw [if_neg hn_gt_sq]
  apply checkDiv_gen_complete eps (eps * eps + 2 * p)
    (eps * eps + 2 * p - eps * eps) rfl (eps * eps + 2 * p) (eps + 2) (by omega)
  intro d hd_ge hd_sq hmod
  have hm_eq : eps * eps + 2 * p - eps * eps = 2 * p := by omega
  rw [hm_eq] at hmod
  have h_bound : d * d ≤ 2 * p + 2 * eps * d := by omega
  have hcases := dvd_two_mul_prime p d hp_odd hp_prime (by omega) hmod
  rcases hcases with rfl | rfl | rfl | rfl
  · omega
  · omega
  · have h1 : p * p ≥ (2 * eps + 2) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (2 * eps + 2) * p = 2 * p + 2 * eps * p := by
      calc (2 * eps + 2) * p = (2 * eps) * p + 2 * p := Nat.add_mul (2 * eps) 2 p
        _ = 2 * eps * p + 2 * p := rfl
        _ = 2 * p + 2 * eps * p := Nat.add_comm _ _
    omega
  · have h1 : (2 * p) * (2 * p) ≥ (2 * p) * (4 * eps + 4) :=
      Nat.mul_le_mul_left (2 * p) (by omega)
    have h2 : (2 * p) * (4 * eps + 4) = 2 * (2 * p) + 2 * eps * (2 * p) + 2 * (2 * p) := by
      calc (2 * p) * (4 * eps + 4)
          = (2 * p) * (4 * eps) + (2 * p) * 4 := Nat.mul_add _ _ _
        _ = 2 * eps * (2 * p) + 4 * (2 * p) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]; omega
        _ = 2 * (2 * p) + 2 * eps * (2 * p) + 2 * (2 * p) := by omega
    omega

-- ----------------------------------------------------------------------------
-- 3. Асимптотическая нижняя оценка функции распределения атомов π_ε(N)
-- ----------------------------------------------------------------------------

/-- Функция подсчёта атомов магмы (M, ∘_ε) на отрезке [0, N]. -/
def countAtoms (eps N : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => countAtoms eps n + if isAtomBool eps (n + 1) then 1 else 0

/-- Непересечение по чётности двух ветвей {ε² + p} и {ε² + 2q} для нечётных p, q. -/
theorem disjoint_prime_branches_injective (eps p q : Nat)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) :
    eps * eps + p ≠ eps * eps + 2 * q := by
  omega

/-- Монотонность счётчика атомов по верхней границе N. -/
theorem countAtoms_mono (eps : Nat) : ∀ {a b : Nat}, a ≤ b → countAtoms eps a ≤ countAtoms eps b
  | a, 0, h => by
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | a, b + 1, h => by
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have hle : a ≤ b := by omega
      have ih := countAtoms_mono eps hle
      unfold countAtoms
      omega

/-- Каждый отдельный атом n ≤ N гарантированно увеличивает счётчик атомов. -/
theorem countAtoms_step_of_atom (eps n : Nat) (hn : n ≥ 1) (hatom : IsAtom eps n) :
    countAtoms eps (n - 1) + 1 ≤ countAtoms eps n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hbool : isAtomBool eps (k + 1) = true := isAtomBool_complete eps (k + 1) hatom
  unfold countAtoms
  simp [hbool]

/-- Вклад обеих ветвей в функцию распределения атомов π_ε(N). -/
theorem two_branch_atom_pair_contribution (eps p q N : Nat)
    (heps : eps ≥ 2)
    (hp_prime : IsPrimeNat p) (hp_ge : p ≥ eps + 2)
    (hq_prime : IsPrimeNat q) (hq_odd : q % 2 = 1) (hq_gt : q > 2 * eps + 1)
    (hlt : eps * eps + p < eps * eps + 2 * q)
    (hN : eps * eps + 2 * q ≤ N) :
    countAtoms eps (eps * eps) + 2 ≤ countAtoms eps N := by
  have hatom1 : IsAtom eps (eps * eps + p) :=
    prime_shift_atom_theorem eps p (by omega) hp_prime hp_ge
  have hatom2 : IsAtom eps (eps * eps + 2 * q) :=
    even_shift_atom_paradox eps q heps hq_odd hq_gt hq_prime.2
  have h1 : eps * eps ≤ (eps * eps + p) - 1 := by omega
  have h2 : eps * eps + p ≤ (eps * eps + 2 * q) - 1 := by omega
  have c1 := countAtoms_mono eps h1
  have s1 := countAtoms_step_of_atom eps (eps * eps + p) (by omega) hatom1
  have c2 := countAtoms_mono eps h2
  have s2 := countAtoms_step_of_atom eps (eps * eps + 2 * q) (by omega) hatom2
  have c3 := countAtoms_mono eps hN
  omega

example : IsAtom 2 5 := by decide
example : IsAtom 2 17 := by decide
example : IsAtom 3 14 := by decide
example : IsAtom 3 23 := by decide
example : ¬ IsAtom 3 9 := by decide

end ShiftedMagma.Paradoxes
