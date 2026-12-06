    (∀ x : Nat, x < 3 → frobeniusClock 1 x = x) ∧
    reachableProjResidues 1 0 = [1] ∧
    reachableProjResidues 1 1 = [2] ∧
    reachableProjResidues 1 2 = [0] ∧
    reachableProjResidues 1 3 = [0, 1] ∧
    reachableProjResidues 1 4 = [0, 1, 2] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [frobeniusClock, projMod, Nat.one_mul]
    exact Nat.mod_eq_of_lt hx
  · decide
  · decide
  · decide
  · decide
  · decide

/-!
### 38. Хронометрия операдной динамики: Собственное время, логарифмическое сжатие
    и горизонт когерентности часов
-/

/-! #### 38.1. Соотношение координатного и собственного времени дерева Каталана -/

theorem catTree_height_le_internalTicks (t : CatTree) :
    t.height ≤ t.internalTicks := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [CatTree.height, CatTree.internalTicks]
    omega

theorem catTree_leaves_le_two_pow_height (t : CatTree) :
    t.leaves ≤ 2 ^ t.height := by
  induction t with
  | leaf =>
    simp [CatTree.leaves, CatTree.height]
  | node l r ihl ihr =>
    simp only [CatTree.leaves, CatTree.height]
    have hl : 2 ^ l.height ≤ 2 ^ (max l.height r.height) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hr : 2 ^ r.height ≤ 2 ^ (max l.height r.height) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (max l.height r.height + 1) =
                2 ^ (max l.height r.height) + 2 ^ (max l.height r.height) := by
      rw [Nat.pow_succ]
      omega
    omega

theorem catTree_internalTicks_lt_two_pow_height (t : CatTree) :
    t.internalTicks < 2 ^ t.height := by
  have h1 := catTree_internalTicks_eq_leaves_sub_one t
  have h2 := catTree_leaves_le_two_pow_height t
  omega

/-! #### 38.2. Эталонный параллельный хронометр `balancedTree d` -/

def balancedTree : Nat → CatTree
  | 0 => .leaf
  | d + 1 => .node (balancedTree d) (balancedTree d)

theorem balancedTree_height : ∀ d : Nat, (balancedTree d).height = d
  | 0 => rfl
  | d + 1 => by
    simp only [balancedTree, CatTree.height, balancedTree_height d]
    omega

theorem balancedTree_leaves : ∀ d : Nat, (balancedTree d).leaves = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [balancedTree, CatTree.leaves, balancedTree_leaves d, Nat.pow_succ]
    omega

theorem balancedTree_chronometric_saturation (d : Nat) :
    (balancedTree d).leaves = 2 ^ (balancedTree d).height ∧
    (balancedTree d).internalTicks + 1 = 2 ^ d := by
  rw [balancedTree_height, balancedTree_leaves]
  exact ⟨rfl, catTree_internalTicks_eq_leaves_sub_one (balancedTree d)⟩

/-! #### 38.3. Ограниченность информационной ёмкости и потолок когерентности часов -/

theorem strictly_increasing_ge_index :
    ∀ (xs : List Nat) (i : Nat),
      (∀ a b : Nat, a < b → b < xs.length → xs.getD a 0 < xs.getD b 0) →
      i < xs.length →
      i ≤ xs.getD i 0
  | [], _, _, hi => by simp at hi
  | x :: xs', 0, _, _ => by
    simp only [List.getD_cons_zero]
    omega
  | x :: xs', i + 1, hinc, hi => by
    simp only [List.getD_cons_succ]
    have hrec : i ≤ xs'.getD i 0 := by
      apply strictly_increasing_ge_index xs' i
      · intro a b hab hb
        have hstep := hinc (a + 1) (b + 1) (by omega) (by simp at hi ⊢; omega)
        simpa only [List.getD_cons_succ] using hstep
      · simp at hi ⊢; omega
    have h01 : x < xs'.getD 0 0 := by
      have hstep := hinc 0 1 (by omega) (by simp at hi ⊢; omega)
      simpa only [List.getD_cons_zero, List.getD_cons_succ] using hstep
    have h0i : xs'.getD 0 0 ≤ xs'.getD i 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact Nat.le_refl _
      · have hstep := hinc 1 (i + 1) (by omega) (by simp at hi ⊢; omega)
        simp only [List.getD_cons_succ] at hstep
        omega
    omega

theorem chronometric_coherence_ceiling (q M : Nat) (hq : 1 ≤ q)
    (f : Nat → Nat)
    (hbound : ∀ k : Nat, k ≤ M → f k ≤ projMod q)
    (hinc : ∀ a b : Nat, a < b → b ≤ M → f a < f b) :
    M ≤ projMod q := by
  let xs := (List.range (M + 1)).map f
  have hlen : xs.length = M + 1 := by simp [xs]
  have hget : ∀ k : Nat, k ≤ M → xs.getD k 0 = f k := by
    intro k hk
    simp only [xs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : k < M + 1),
               Option.map_some, Option.getD_some]
  have hM_le : M ≤ xs.getD M 0 := by
    apply strictly_increasing_ge_index xs M
    · intro a b hab hb
      rw [hlen] at hb
      rw [hget a (by omega), hget b (by omega)]
      exact hinc a b hab (by omega)
    · rw [hlen]; omega
  rw [hget M (Nat.le_refl M)] at hM_le
  have hfM := hbound M (Nat.le_refl M)
  omega

/-!
### 39. Триада времён (t_sys, t_obs, t_env) и архитектура коридора 7 ± 1 (6 — 7 — 8)
-/

structure TriChronoState where
  t_sys : Nat
  t_obs : Nat
  t_env : Nat
  deriving Repr, DecidableEq

def CatTree.triChrono (q : Nat) (t : CatTree) : TriChronoState where
  t_sys := t.height
  t_obs := t.internalTicks
  t_env := t.projTrace q

theorem triChrono_coupling_laws (q : Nat) (l r : CatTree) :
    let stL := l.triChrono q
    let stR := r.triChrono q
    let stNode := (CatTree.node l r).triChrono q
    stNode.t_sys = max stL.t_sys stR.t_sys + 1 ∧
