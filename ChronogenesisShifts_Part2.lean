/-! ### 20 & 22. Двумерный символьный нормализатор ℕ[ε, x] и невырожденный спектр C₆ = 132 -/

abbrev Poly1 := List Nat

def poly1Trim : Poly1 → Poly1
  | [] => []
  | c :: cs =>
    match poly1Trim cs with
    | [] => if c == 0 then [] else [c]
    | ts => c :: ts

def poly1Add : Poly1 → Poly1 → Poly1
  | [], ys => poly1Trim ys
  | xs, [] => poly1Trim xs
  | x :: xs, y :: ys => poly1Trim ((x + y) :: poly1Add xs ys)

def poly1Scale (k : Nat) : Poly1 → Poly1
  | [] => []
  | x :: xs => poly1Trim ((k * x) :: poly1Scale k xs)

def poly1Mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | x :: xs, ys => poly1Add (poly1Scale x ys) (poly1Trim (0 :: poly1Mul xs ys))

def Poly1.evalAt (v : Nat) : Poly1 → Nat
  | [] => 0
  | c :: cs => c + v * Poly1.evalAt v cs

abbrev Poly2 := List Poly1

def poly2Trim : Poly2 → Poly2
  | [] => []
  | p :: ps =>
    let pt := poly1Trim p
    match poly2Trim ps with
    | [] => if pt == [] then [] else [pt]
    | ts => pt :: ts

def poly2Add : Poly2 → Poly2 → Poly2
  | [], ys => poly2Trim ys
  | xs, [] => poly2Trim xs
  | x :: xs, y :: ys => poly2Trim (poly1Add x y :: poly2Add xs ys)

def poly2Scale (k : Poly1) : Poly2 → Poly2
  | [] => []
  | x :: xs => poly2Trim (poly1Mul k x :: poly2Scale k xs)

def poly2Mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | x :: xs, ys => poly2Add (poly2Scale x ys) (poly2Trim ([] :: poly2Mul xs ys))

def Poly2.evalAt (eps x : Nat) : Poly2 → Nat
  | [] => 0
  | p :: ps => p.evalAt eps + x * Poly2.evalAt eps x ps

def CatTree.toPoly2 : CatTree → Poly2
  | .leaf => [[], [1]]
  | .node l r => poly2Add [[0, 1]] (poly2Mul l.toPoly2 r.toPoly2)

theorem poly1Trim_evalAt (v : Nat) : ∀ (p : Poly1),
    (poly1Trim p).evalAt v = p.evalAt v
  | [] => rfl
  | c :: cs => by
    simp only [poly1Trim]
    have ih := poly1Trim_evalAt v cs
    split
    · rename_i heq
      rw [heq] at ih
      simp only [Poly1.evalAt] at ih ⊢
      split
      · rename_i hc0
        have hc : c = 0 := beq_iff_eq.mp hc0
        subst hc; simp [Poly1.evalAt]; omega
      · simp [Poly1.evalAt]; omega
    · simp only [Poly1.evalAt]
      rw [ih]

theorem poly1Add_evalAt (v : Nat) : ∀ (p q : Poly1),
    (poly1Add p q).evalAt v = p.evalAt v + q.evalAt v
  | [], ys => by simp [poly1Add, poly1Trim_evalAt, Poly1.evalAt]
  | x :: xs, [] => by simp [poly1Add, poly1Trim_evalAt, Poly1.evalAt]
  | x :: xs, y :: ys => by
    simp only [poly1Add]
    rw [poly1Trim_evalAt]
    simp only [Poly1.evalAt]
    rw [poly1Add_evalAt v xs ys]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

theorem poly1Scale_evalAt (v k : Nat) : ∀ (p : Poly1),
    (poly1Scale k p).evalAt v = k * p.evalAt v
  | [] => by simp [poly1Scale, Poly1.evalAt]
  | x :: xs => by
    simp only [poly1Scale]
    rw [poly1Trim_evalAt]
    simp only [Poly1.evalAt]
    rw [poly1Scale_evalAt v k xs]
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]
    omega

theorem poly1Mul_evalAt (v : Nat) : ∀ (p q : Poly1),
    (poly1Mul p q).evalAt v = p.evalAt v * q.evalAt v
  | [], _ => by simp [poly1Mul, Poly1.evalAt]
  | x :: xs, ys => by
    simp only [poly1Mul]
    rw [poly1Add_evalAt, poly1Scale_evalAt, poly1Trim_evalAt]
    simp only [Poly1.evalAt]
    rw [poly1Mul_evalAt v xs ys]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
    omega

theorem poly2Trim_evalAt (eps x : Nat) : ∀ (p : Poly2),
    (poly2Trim p).evalAt eps x = p.evalAt eps x
  | [] => rfl
  | c :: cs => by
    simp only [poly2Trim]
    have ih := poly2Trim_evalAt eps x cs
    split
    · rename_i heq
      rw [heq] at ih
      simp only [Poly2.evalAt] at ih ⊢
      split
      · rename_i hc0
        have hc : poly1Trim c = [] := beq_iff_eq.mp hc0
        have hc_eval : c.evalAt eps = 0 := by
          rw [← poly1Trim_evalAt eps c, hc]; rfl
        simp [Poly2.evalAt, hc_eval]; omega
      · simp [Poly2.evalAt, poly1Trim_evalAt]; omega
    · simp only [Poly2.evalAt]
      rw [poly1Trim_evalAt, ih]

theorem poly2Add_evalAt (eps x : Nat) : ∀ (p q : Poly2),
    (poly2Add p q).evalAt eps x = p.evalAt eps x + q.evalAt eps x
  | [], ys => by simp [poly2Add, poly2Trim_evalAt, Poly2.evalAt]
  | a :: xs, [] => by simp [poly2Add, poly2Trim_evalAt, Poly2.evalAt]
  | a :: xs, b :: ys => by
    simp only [poly2Add]
    rw [poly2Trim_evalAt]
    simp only [Poly2.evalAt]
    rw [poly1Add_evalAt, poly2Add_evalAt eps x xs ys]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

theorem poly2Scale_evalAt (eps x : Nat) (k : Poly1) : ∀ (p : Poly2),
    (poly2Scale k p).evalAt eps x = k.evalAt eps * p.evalAt eps x
  | [] => by simp [poly2Scale, Poly2.evalAt]
  | a :: xs => by
    simp only [poly2Scale]
    rw [poly2Trim_evalAt]
    simp only [Poly2.evalAt]
    rw [poly1Mul_evalAt, poly2Scale_evalAt eps x k xs]
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]
    omega

theorem poly2Mul_evalAt (eps x : Nat) : ∀ (p q : Poly2),
    (poly2Mul p q).evalAt eps x = p.evalAt eps x * q.evalAt eps x
  | [], _ => by simp [poly2Mul, Poly2.evalAt]
  | a :: xs, ys => by
    simp only [poly2Mul]
    rw [poly2Add_evalAt, poly2Scale_evalAt, poly2Trim_evalAt]
    simp only [Poly2.evalAt]
    rw [poly2Mul_evalAt eps x xs ys]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
    omega

theorem toPoly2_evalAt_eq_eval (eps x : Nat) (t : CatTree) :
    t.toPoly2.evalAt eps x = t.eval eps x := by
  induction t with
  | leaf =>
    simp [CatTree.toPoly2, Poly2.evalAt, Poly1.evalAt, CatTree.eval]
  | node l r ihl ihr =>
    simp only [CatTree.toPoly2, CatTree.eval, obsMul]
    rw [poly2Add_evalAt, poly2Mul_evalAt, ihl, ihr]
    simp [Poly2.evalAt, Poly1.evalAt]
    omega

theorem degree7_nondegenerate_spectrum_exact :
    let trees7 := allCatTrees 6
    let polys7 := trees7.map CatTree.toPoly2
    let uniq   := polys7.eraseDups
    let mults  := uniq.map (fun p => polys7.count p)
    trees7.length = 132 ∧
    uniq.length = 11 ∧
    mults.foldl (· + ·) 0 = 132 ∧
    mults.count 4 = 3 ∧
    mults.count 8 = 3 ∧
    mults.count 16 = 4 ∧
    mults.count 32 = 1 ∧
    (3 * 4 + 3 * 8 + 4 * 16 + 1 * 32 = 132) := by
  decide

/-! ### 23–25. Оператор ветвления и проективный резонанс по модулю N(q) -/

def CatTree.branchAll : CatTree → List CatTree
  | .leaf => [.node .leaf .leaf]
  | .node l r =>
    (l.branchAll.map (fun l' => .node l' r)) ++
    (r.branchAll.map (fun r' => .node l r'))

theorem branchAll_length_eq_leaves (t : CatTree) :
    t.branchAll.length = t.leaves := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [CatTree.branchAll, CatTree.leaves, List.length_append, List.length_map]
    rw [ihl, ihr]

def CatTree.projTrace (q : Nat) (t : CatTree) : Nat :=
  t.eval q q % projMod q

theorem degree6_projTrace_spectrum_157_and_183 :
    let tr12 := (allCatTrees 5).map (CatTree.projTrace 12)
    let tr13 := (allCatTrees 5).map (CatTree.projTrace 13)
    tr12.eraseDups.length = 4 ∧
    tr12.count 0 = 24 ∧ tr12.count 12 = 4 ∧ tr12.count 144 = 4 ∧ tr12.count 156 = 10 ∧
    tr13.eraseDups.length = 4 ∧
    tr13.count 0 = 24 ∧ tr13.count 13 = 4 ∧ tr13.count 169 = 4 ∧ tr13.count 182 = 10 := by
  decide

theorem degree7_projTrace_spectrum_157_and_183 :
    let tr12 := (allCatTrees 6).map (CatTree.projTrace 12)
    let tr13 := (allCatTrees 6).map (CatTree.projTrace 13)
    tr12.eraseDups.length = 5 ∧
    tr12.count 0 = 28 ∧ tr12.count 1 = 4 ∧ tr12.count 12 = 68 ∧
    tr12.count 13 = 24 ∧ tr12.count 156 = 8 ∧
    tr13.eraseDups.length = 5 ∧
    tr13.count 0 = 28 ∧ tr13.count 1 = 4 ∧ tr13.count 13 = 68 ∧
    tr13.count 14 = 24 ∧ tr13.count 182 = 8 ∧
    (tr13.filter (fun r => r % 3 == 0)).length = 28 := by
  decide

/-! ### 26–27. Общая алгебраическая теорема коллапса (∀ q ≥ 1) и уровень n = 8 (C₇ = 429) -/

theorem projMod_q_sq_plus_q (q : Nat) (hq : 1 ≤ q) :
    (q * q + q) % projMod q = projMod q - 1 := by
  have hN : 3 ≤ projMod q := by unfold projMod; omega
  have hrel : q * q + q = 0 * projMod q + (projMod q - 1) := by
    unfold projMod; omega
  rw [hrel, Nat.zero_mul, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem projTrace_universal_orbit_laws (q : Nat) (hq : 1 ≤ q) :
    let t2 := CatTree.node .leaf .leaf
    let t3 := CatTree.node t2 .leaf
    let t4 := CatTree.node t3 .leaf
    t2.projTrace q = projMod q - 1 ∧
    t3.projTrace q = 0 ∧
    t4.projTrace q = q % projMod q := by
  dsimp only [CatTree.projTrace, CatTree.eval, obsMul]
  have hN : 3 ≤ projMod q := by unfold projMod; omega
  have h2 : (q * q + q) % projMod q = projMod q - 1 := projMod_q_sq_plus_q q hq
  refine ⟨h2, ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, h2]
    have hmul : (projMod q - 1) * (q % projMod q) % projMod q =
                ((projMod q - 1) * q) % projMod q := by rw [← Nat.mul_mod]
    rw [hmul]
    have hsplit : (((projMod q - 1) * q) % projMod q + q % projMod q) % projMod q =
                  ((projMod q - 1) * q + q) % projMod q := by rw [← Nat.add_mod]
    rw [hsplit]
    have hexp : (projMod q - 1) * q + q = q * projMod q := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : projMod q ≠ 0) with ⟨m, hm⟩
      rw [hm]; simp only [Nat.succ_sub_one, Nat.add_mul, Nat.one_mul]; omega
    rw [hexp, Nat.mul_mod_left]
  · have h3 : (((q * q + q) * q + q) % projMod q) = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, h2]
      have hmul : (projMod q - 1) * (q % projMod q) % projMod q =
                  ((projMod q - 1) * q) % projMod q := by rw [← Nat.mul_mod]
      rw [hmul]
      have hsplit : (((projMod q - 1) * q) % projMod q + q % projMod q) % projMod q =
                    ((projMod q - 1) * q + q) % projMod q := by rw [← Nat.add_mod]
      rw [hsplit]
      have hexp : (projMod q - 1) * q + q = q * projMod q := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : projMod q ≠ 0) with ⟨m, hm⟩
        rw [hm]; simp only [Nat.succ_sub_one, Nat.add_mul, Nat.one_mul]; omega
      rw [hexp, Nat.mul_mod_left]
    rw [Nat.add_mod, Nat.mul_mod, h3, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]

/-! ### 28–29. Числа Веддерберна — Этерингтона (A001190) и быстрый нормализатор (до n = 9) -/

def wedderburnEtherington : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let N := n + 2
    let half := N / 2
    let pairsSum := (List.range half).foldl (fun acc idx =>
      let i := idx + 1
      if 2 * i < N then
        acc + wedderburnEtherington i * wedderburnEtherington (N - i)
      else
        acc) 0
    if N % 2 == 0 then
      let wHalf := wedderburnEtherington half
      pairsSum + (wHalf * (wHalf + 1)) / 2
    else
      pairsSum
termination_by n => n

def lexListLt (a b : List Nat) : Bool :=
  match a, b with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then lexListLt xs ys else x < y

def poly2Lt : Poly2 → Poly2 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then poly2Lt xs ys else lexListLt x y

def mergeBy {α : Type} (lt : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if lt y x then y :: mergeBy lt (x :: xs) ys
    else x :: mergeBy lt xs (y :: ys)

def sortBy {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | [x] => [x]
  | xs =>
    let mid := xs.length / 2
    mergeBy lt (sortBy lt (xs.take mid)) (sortBy lt (xs.drop mid))
termination_by xs => xs.length

def groupCountsAux {α : Type} [DecidableEq α] (curr : α) (cnt : Nat) : List α → List (α × Nat)
  | [] => [(curr, cnt)]
  | x :: xs =>
    if x == curr then groupCountsAux curr (cnt + 1) xs
    else (curr, cnt) :: groupCountsAux x 1 xs

def fastFrequencies {α : Type} [DecidableEq α] (lt : α → α → Bool) (xs : List α) : List (α × Nat) :=
  match sortBy lt xs with
  | [] => []
  | y :: ys => groupCountsAux y 1 ys

def orbitCountFast (k : Nat) : Nat :=
  (fastFrequencies poly2Lt ((allCatTrees k).map CatTree.toPoly2)).length

theorem nondegenerate_orbits_eq_wedderburn_etherington :
    (List.range 8).map (fun k => orbitCountFast k) =
    (List.range 8).map (fun k => wedderburnEtherington (k + 1)) ∧
    orbitCountFast 0 = 1 ∧
    orbitCountFast 1 = 1 ∧
    orbitCountFast 2 = 1 ∧
    orbitCountFast 3 = 2 ∧
    orbitCountFast 4 = 3 ∧
    orbitCountFast 5 = 6 ∧
    orbitCountFast 6 = 11 ∧
    orbitCountFast 7 = 23 ∧
    wedderburnEtherington 9 = 46 := by
  decide

theorem degree9_catalan_1430_fast_verification :
    let trees9 := allCatTrees 8
    let orbits9 := fastFrequencies poly2Lt (trees9.map CatTree.toPoly2)
    let tr12 := fastFrequencies (· < ·) (trees9.map (CatTree.projTrace 12))
    let tr13 := fastFrequencies (· < ·) (trees9.map (CatTree.projTrace 13))
    trees9.length = 1430 ∧
    orbits9.length = 46 ∧
    tr12.length = 11 ∧
    tr13.length = 11 := by
  decide

/-! ### 30. Теорема зеркальной симметрии и коммутативной редукции магмы -/

def CatTree.mirror : CatTree → CatTree
  | .leaf => .leaf
  | .node l r => .node r.mirror l.mirror

theorem catTree_mirror_involutive (t : CatTree) :
    t.mirror.mirror = t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [CatTree.mirror, ihl, ihr]

theorem obsMul_comm (eps a b : Nat) :
    obsMul eps a b = obsMul eps b a := by
  unfold obsMul
  rw [Nat.mul_comm]

theorem catTree_mirror_eval_eq (eps x : Nat) (t : CatTree) :
    t.mirror.eval eps x = t.eval eps x := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [CatTree.mirror, CatTree.eval]
    rw [ihl, ihr, obsMul_comm]

theorem poly1Mul_comm (p q : Poly1) :
    ∀ v : Nat, (poly1Mul p q).evalAt v = (poly1Mul q p).evalAt v := by
  intro v
  rw [poly1Mul_evalAt, poly1Mul_evalAt, Nat.mul_comm]

theorem poly2Mul_comm_eval (p q : Poly2) (eps x : Nat) :
    (poly2Mul p q).evalAt eps x = (poly2Mul q p).evalAt eps x := by
  rw [poly2Mul_evalAt, poly2Mul_evalAt, Nat.mul_comm]

theorem catTree_swap_subtrees_eval (eps x : Nat) (l r : CatTree) :
    (CatTree.node l r).eval eps x = (CatTree.node r l).eval eps x := by
  simp only [CatTree.eval]
  exact obsMul_comm eps (l.eval eps x) (r.eval eps x)

/-! ### 31. Рекуррентная динамика достижимых проективных остатков `R_n` по модулю `N(q)` -/

def reachableProjResidues (q : Nat) : Nat → List Nat
  | 0 => [q % projMod q]
  | k + 1 =>
    let N := projMod q
    let raw := (List.range (k + 1)).flatMap fun i =>
      (reachableProjResidues q i).flatMap fun a =>
        (reachableProjResidues q (k - i)).map fun b =>
          (a * b + q) % N
    (fastFrequencies (· < ·) raw).map Prod.fst
termination_by k => k

theorem projResidues_level_counts_1_to_9 :
    (List.range 9).map (fun k => (reachableProjResidues 12 k).length) =
      [1, 1, 1, 2, 3, 4, 5, 7, 11] ∧
    (List.range 9).map (fun k => (reachableProjResidues 13 k).length) =
      [1, 1, 1, 2, 3, 4, 5, 7, 11] := by
  decide

/-! ### 32. Универсальные теоремы в бесконечности (для ∀ n ∈ ℕ и ∀ t : CatTree) -/

theorem projTrace_lt_projMod (q : Nat) (hq : 1 ≤ q) (t : CatTree) :
    t.projTrace q < projMod q := by
  unfold CatTree.projTrace
  have hN : 0 < projMod q := by unfold projMod; omega
  exact Nat.mod_lt _ hN

theorem catTree_invariant_attractor (q : Nat) (S : Nat → Prop)
    (hbase : S (q % projMod q))
    (hstep : ∀ a b, S a → S b → S ((a * b + q) % projMod q)) :
    ∀ t : CatTree, S (t.projTrace q) := by
  intro t
  induction t with
  | leaf =>
    simpa [CatTree.projTrace, CatTree.eval] using hbase
  | node l r ihl ihr =>
    unfold CatTree.projTrace CatTree.eval obsMul
    have hmod : (l.eval q q * r.eval q q + q) % projMod q =
        ((l.projTrace q) * (r.projTrace q) + q) % projMod q := by
      unfold CatTree.projTrace
      rw [Nat.add_mod, Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmod]
    exact hstep _ _ ihl ihr

theorem zero_generates_base_step (q : Nat) :
    (0 * 0 + q) % projMod q = q % projMod q := by
  simp

theorem catTree_node_leaves_split (l r : CatTree) :
    1 ≤ l.leaves ∧ 1 ≤ r.leaves ∧ (CatTree.node l r).leaves = l.leaves + r.leaves := by
  have hl : 1 ≤ l.leaves := by
    cases l <;> simp [CatTree.leaves] <;> omega
  have hr : 1 ≤ r.leaves := by
    cases r <;> simp [CatTree.leaves] <;> omega
  exact ⟨hl, hr, rfl⟩

theorem reachableProjResidues_bounded (q : Nat) (hq : 1 ≤ q) :
    ∀ (k : Nat) (r : Nat), r ∈ reachableProjResidues q k → r < projMod q := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r hr
    have hN : 0 < projMod q := by unfold projMod; omega
    cases k with
    | zero =>
      simp only [reachableProjResidues, List.mem_singleton] at hr
      subst hr
      exact Nat.mod_lt q hN
    | succ m =>
      simp only [reachableProjResidues] at hr
      have hsub : ∀ {α : Type} [DecidableEq α] (lt : α → α → Bool) (xs : List α) (p : α × Nat),
          p ∈ fastFrequencies lt xs → p.1 ∈ xs := by
        intro α _ lt xs p hp
        unfold fastFrequencies at hp
        have hsort_mem : ∀ (ys : List α) (x : α), x ∈ sortBy lt ys → x ∈ ys := by
          intro ys
          induction ys using Nat.strong_induction_on with
          | h ys ihs =>
            intro x hx
            cases ys with
            | nil => simp [sortBy] at hx
            | cons a tl =>
              cases tl with
              | nil => simp [sortBy] at hx; exact hx
              | cons b tl2 =>
                simp only [sortBy] at hx
                have hmerge : ∀ (u v : List α) (z : α), z ∈ mergeBy lt u v → z ∈ u ∨ z ∈ v := by
                  intro u
                  induction u with
                  | nil => intro v z hz; simp [mergeBy] at hz; exact Or.inr hz
                  | cons u1 us ihu =>
                    intro v
                    induction v with
                    | nil => intro z hz; simp [mergeBy] at hz; exact Or.inl hz
                    | cons v1 vs ihv =>
                      intro z hz
                      simp only [mergeBy] at hz
                      split at hz
                      · simp only [List.mem_cons] at hz
                        rcases hz with rfl | hz'
                        · exact Or.inr (List.mem_cons_self _ _)
                        · rcases ihv z hz' with h1 | h2
                          · exact Or.inl h1
                          · exact Or.inr (List.mem_cons_of_mem _ h2)
                      · simp only [List.mem_cons] at hz
                        rcases hz with rfl | hz'
                        · exact Or.inl (List.mem_cons_self _ _)
                        · rcases ihu (v1 :: vs) z hz' with h1 | h2
                          · exact Or.inl h1
                          · exact Or.inr h2
                rcases hmerge _ _ x hx with h1 | h2
                · have hlen1 : ((a :: b :: tl2).take ((a :: b :: tl2).length / 2)).length < (a :: b :: tl2).length := by
                    simp; omega
                  exact List.mem_of_mem_take (ihs _ hlen1 x h1)
                · have hlen2 : ((a :: b :: tl2).drop ((a :: b :: tl2).length / 2)).length < (a :: b :: tl2).length := by
                    simp; omega
                  exact List.mem_of_mem_drop (ihs _ hlen2 x h2)
        have hgrp : ∀ (ys : List α) (c : α) (cnt : Nat) (q : α × Nat),
            q ∈ groupCountsAux c cnt ys → q.1 = c ∨ q.1 ∈ ys := by
          intro ys
          induction ys with
          | nil =>
            intro c cnt q hq
            simp only [groupCountsAux, List.mem_singleton] at hq
            subst hq; exact Or.inl rfl
          | cons y ys' ihy =>
            intro c cnt q hq
            simp only [groupCountsAux] at hq
            split at hq
            · rcases ihy c (cnt + 1) q hq with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_cons_of_mem _ h2)
            · simp only [List.mem_cons] at hq
              rcases hq with rfl | hq'
              · exact Or.inl rfl
              · rcases ihy y 1 q hq' with h1 | h2
                · exact Or.inr (h1 ▸ List.mem_cons_self _ _)
                · exact Or.inr (List.mem_cons_of_mem _ h2)
        cases hsb : sortBy lt xs with
        | nil => rw [hsb] at hp; simp at hp
        | cons y ys =>
          rw [hsb] at hp
          rcases hgrp ys y 1 p hp with h1 | h2
          · apply hsort_mem xs p.1
            rw [hsb, h1]; exact List.mem_cons_self _ _
          · apply hsort_mem xs p.1
            rw [hsb]; exact List.mem_cons_of_mem _ h2
      rw [List.mem_map] at hr
      obtain ⟨pair, hpair, rfl⟩ := hr
      have hraw := hsub (· < ·) _ pair hpair
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hraw
      obtain ⟨i, hi, a, ha, b, hb, heq⟩ := hraw
      rw [← heq]
      exact Nat.mod_lt _ hN

/-! ### 33. Итоговый сквозной сертификат архитектуры Chronogenesis -/

theorem chronogenesis_complete_certificate :
    projMod 12 = 157 ∧ projMod 13 = 183 ∧
    projMod 12 % 3 = 1 ∧ projMod 13 % 3 = 0 ∧
    (12 * 12 * 12) % 157 = 1 ∧
    (13 * 13 * 13) % 157 = 156 ∧
    ((13 * 13 * 13) * (13 * 13 * 13)) % 157 = 1 ∧
    (allCatTrees 2).length = 2 ∧
    (allCatTrees 3).length = 5 ∧
    (allCatTrees 4).length = 14 ∧
    (allCatTrees 5).length = 42 ∧
    (allCatTrees 6).length = 132 ∧
    (allCatTrees 7).length = 429 ∧
    (allCatTrees 8).length = 1430 := by
  decide

end ChronogenesisShifts
