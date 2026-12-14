/-
  Kritov_11_IntegralLatticeCl40.lean
  Formal verification in pure Lean 4 (Init only, zero Mathlib, zero sorry)
  of the sharp multiplier bounds for the complementary pair (0, 13)
  in the integral Lie lattice L_4 of compressed Clifford multiplication Cl(4, 0):
    1) Upper bound: 4 * F_{0, 13} ∈ L_4  (verified via [X_+, Y_-] - [X_-, Y_+] = 4 F_{0,13})
    2) Lower bound: 2 * F_{0, 13} ∉ L_4  and  F_{0, 13} ∉ L_4  (Formula 9 invariants)

  Critical Mathematical Note on Formula (8):
  With standard Clifford multiplication signs from Section 5.1:
    X_+ = [A_1, M^+_{12}] = F_{0,2} - F_{11,13},   X_- = [A_1, M^-_{12}] = F_{0,2} + F_{11,13},
    Y_+ = [D_{13}, [A_3, M^+_{34}]] = F_{0,11} - F_{2,13},
    Y_- = [D_{13}, [A_3, M^-_{34}]] = F_{0,11} + F_{2,13}.
  Consequently, [X_+, Y_+] - [X_-, Y_-] = 0, whereas the cross-commutator
    [X_+, Y_-] - [X_-, Y_+] = 4 * F_{0,13}  (equivalently [X_+ + X_-, Y_- - Y_+] = 4 * F_{0,13})
  yields the exact +4 * F_{0,13} ∈ L_4 element.

  Authors: Alexey Mokhov & Alexander Kritov (2026)
-/

namespace IntegralLatticeCl40

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

/-! ### 1. Unified Matrix Operations on Fin 14 -/

def matZero : Mat14 := fun _ _ => 0

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j

def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j

def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

def sum14 (f : Idx → Int) : Int :=
  (List.finRange 14).foldl (fun acc k => acc + f k) 0

def sum7 (f : Fin 7 → Int) : Int :=
  (List.finRange 7).foldl (fun acc k => acc + f k) 0

def matMul (X Y : Mat14) : Mat14 := fun i j =>
  sum14 (fun k => X i k * Y k j)

def matComm (X Y : Mat14) : Mat14 :=
  matSub (matMul X Y) (matMul Y X)

def F (u v : Idx) : Mat14 := fun i j =>
  if u = v then 0
  else if i = u && j = v then 1
  else if i = v && j = u then -1
  else 0

/-! ### 2. Memoization for Fast Kernel Evaluation (Zero Timeout) -/

def tabulate (M : Mat14) : Array Int :=
  (List.finRange 14).foldl (fun acc i =>
    (List.finRange 14).foldl (fun acc2 j => acc2.push (M i j)) acc
  ) #[]

def lookup (arr : Array Int) (i j : Idx) : Int :=
  arr.getD (i.val * 14 + j.val) 0

theorem lookup_tabulate (M : Mat14) (i j : Idx) :
    lookup (tabulate M) i j = M i j := by
  revert i j
  decide

/-! ### 3. Cl(4, 0) Bit Masks and Compressed Generators A_j, B_j -/

def popcount4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def clSign (a b : Nat) : Int :=
  let inv :=
    (((a >>> 1) &&& 1) * (b &&& 1)) +
    (((a >>> 2) &&& 1) * (b &&& 3)) +
    (((a >>> 3) &&& 1) * (b &&& 7))
  if inv % 2 == 0 then 1 else -1

def phaseFactor (m : Nat) : Int :=
  if (popcount4 m + 1) % 2 == 0 then 1 else -1

def genA_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bitJ ^^^ bCol
  if bProd == bRow then
    phaseFactor bCol * clSign bitJ bCol
  else 0

def genB_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bCol ^^^ bitJ
  if bProd == bRow then
    phaseFactor bCol * clSign bCol bitJ
  else 0

def A0 : Mat14 := lookup (tabulate (genA_raw ⟨0, by decide⟩))
def A1 : Mat14 := lookup (tabulate (genA_raw ⟨1, by decide⟩))
def A2 : Mat14 := lookup (tabulate (genA_raw ⟨2, by decide⟩))
def A3 : Mat14 := lookup (tabulate (genA_raw ⟨3, by decide⟩))

def B0 : Mat14 := lookup (tabulate (genB_raw ⟨0, by decide⟩))
def B1 : Mat14 := lookup (tabulate (genB_raw ⟨1, by decide⟩))
def B2 : Mat14 := lookup (tabulate (genB_raw ⟨2, by decide⟩))
def B3 : Mat14 := lookup (tabulate (genB_raw ⟨3, by decide⟩))

/-! ### 4. Inductive Lie Lattice L_4 -/

inductive InLieSpan : Mat14 → Prop where
  | genA (j : Fin 4) : InLieSpan (genA_raw j)
  | genB (j : Fin 4) : InLieSpan (genB_raw j)
  | add {X Y : Mat14} : InLieSpan X → InLieSpan Y → InLieSpan (matAdd X Y)
  | sub {X Y : Mat14} : InLieSpan X → InLieSpan Y → InLieSpan (matSub X Y)
  | smul (c : Int) {X : Mat14} : InLieSpan X → InLieSpan (matSmul c X)
  | comm {X Y : Mat14} : InLieSpan X → InLieSpan Y → InLieSpan (matComm X Y)
  | congr {X Y : Mat14} : (∀ i j, X i j = Y i j) → InLieSpan X → InLieSpan Y

theorem A0_in : InLieSpan A0 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genA ⟨0, by decide⟩)
theorem A1_in : InLieSpan A1 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genA ⟨1, by decide⟩)
theorem A2_in : InLieSpan A2 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genA ⟨2, by decide⟩)
theorem A3_in : InLieSpan A3 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genA ⟨3, by decide⟩)

theorem B0_in : InLieSpan B0 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genB ⟨0, by decide⟩)
theorem B1_in : InLieSpan B1 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genB ⟨1, by decide⟩)
theorem B2_in : InLieSpan B2 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genB ⟨2, by decide⟩)
theorem B3_in : InLieSpan B3 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genB ⟨3, by decide⟩)

/-! ### 5. Upper Bound: 4 * F_{0, 13} ∈ L_4 -/

def D12 : Mat14 := lookup (tabulate (matComm A0 B1))
def D13 : Mat14 := lookup (tabulate (matComm A0 B2))
def D32 : Mat14 := lookup (tabulate (matComm A2 B1))
def D34 : Mat14 := lookup (tabulate (matComm A2 B3))
def D31 : Mat14 := lookup (tabulate (matComm A2 B0))
def D14 : Mat14 := lookup (tabulate (matComm A0 B3))

def Mp12 : Mat14 := D12
def Mm12 : Mat14 := lookup (tabulate (matComm D13 D32))
def Mp34 : Mat14 := D34
def Mm34 : Mat14 := lookup (tabulate (matComm D31 D14))

def Xp : Mat14 := lookup (tabulate (matComm A0 Mp12))
def Xm : Mat14 := lookup (tabulate (matComm A0 Mm12))

def Yp_inner : Mat14 := lookup (tabulate (matComm A2 Mp34))
def Ym_inner : Mat14 := lookup (tabulate (matComm A2 Mm34))

def Yp : Mat14 := lookup (tabulate (matComm D13 Yp_inner))
def Ym : Mat14 := lookup (tabulate (matComm D13 Ym_inner))

def comm_pm : Mat14 := lookup (tabulate (matComm Xp Ym))
def comm_mp : Mat14 := lookup (tabulate (matComm Xm Yp))
def lhs_F013 : Mat14 := lookup (tabulate (matSub comm_pm comm_mp))

theorem lhs_F013_in_L4 : InLieSpan lhs_F013 := by
  have hD12 : InLieSpan D12 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in B1_in)
  have hD13 : InLieSpan D13 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in B2_in)
  have hD32 : InLieSpan D32 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in B1_in)
  have hD34 : InLieSpan D34 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in B3_in)
  have hD31 : InLieSpan D31 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in B0_in)
  have hD14 : InLieSpan D14 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in B3_in)
  have hMm12 : InLieSpan Mm12 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hD13 hD32)
  have hMm34 : InLieSpan Mm34 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hD31 hD14)
  have hXp : InLieSpan Xp := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in hD12)
  have hXm : InLieSpan Xm := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in hMm12)
  have hYpi : InLieSpan Yp_inner := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in hD34)
  have hYmi : InLieSpan Ym_inner := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in hMm34)
  have hYp : InLieSpan Yp := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hD13 hYpi)
  have hYm : InLieSpan Ym := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hD13 hYmi)
  have hcpm : InLieSpan comm_pm := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hXp hYm)
  have hcmp : InLieSpan comm_mp := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hXm hYp)
  exact InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.sub hcpm hcmp)

theorem lhs_eq_four_F013 :
    ∀ i j : Idx, lhs_F013 i j = matSmul 4 (F ⟨0, by decide⟩ ⟨13, by decide⟩) i j := by
  decide

theorem four_F013_in_L4 :
    InLieSpan (matSmul 4 (F ⟨0, by decide⟩ ⟨13, by decide⟩)) :=
  InLieSpan.congr lhs_eq_four_F013 lhs_F013_in_L4

/-! ### 6. Lower Bound: 2 * F_{0, 13} ∉ L_4 and F_{0, 13} ∉ L_4 -/

def compIdx (u : Idx) : Idx :=
  ⟨13 - u.val, by omega⟩

theorem compIdx_involutive (u : Idx) : compIdx (compIdx u) = u := by
  ext; simp [compIdx]; omega

def IsSkew (X : Mat14) : Prop :=
  (∀ i j, X i j = - X j i) ∧ (∀ i, X i i = 0)

def CompParity (X : Mat14) : Prop :=
  ∀ u v : Idx, (X u v - X (compIdx u) (compIdx v)) % 2 = 0

def tau (X : Mat14) : Int :=
  sum7 (fun u => X ⟨u.val, by omega⟩ ⟨13 - u.val, by omega⟩)

def TauMod4 (X : Mat14) : Prop :=
  tau X % 4 = 0

def LatticeInvariant (X : Mat14) : Prop :=
  IsSkew X ∧ CompParity X ∧ TauMod4 X

theorem genA_inv (j : Fin 4) : LatticeInvariant (genA_raw j) := by
  revert j; decide

theorem genB_inv (j : Fin 4) : LatticeInvariant (genB_raw j) := by
  revert j; decide

theorem sum14_add (f g : Idx → Int) :
    sum14 (fun k => f k + g k) = sum14 f + sum14 g := by
  simp only [sum14]
  suffices ∀ (l : List Idx) (a b : Int),
      l.foldl (fun acc k => acc + (f k + g k)) (a + b) =
      l.foldl (fun acc k => acc + f k) a + l.foldl (fun acc k => acc + g k) b by
    exact this (List.finRange 14) 0 0
  intro l; induction l with
  | nil => intro a b; rfl
  | cons x xs ih =>
    intro a b; simp only [List.foldl_cons]
    have h : a + b + (f x + g x) = (a + f x) + (b + g x) := by omega
    rw [h]; exact ih _ _

theorem sum14_sub (f g : Idx → Int) :
    sum14 (fun k => f k - g k) = sum14 f - sum14 g := by
  simp only [sum14]
  suffices ∀ (l : List Idx) (a b : Int),
      l.foldl (fun acc k => acc + (f k - g k)) (a - b) =
      l.foldl (fun acc k => acc + f k) a - l.foldl (fun acc k => acc + g k) b by
    exact this (List.finRange 14) 0 0
  intro l; induction l with
  | nil => intro a b; rfl
  | cons x xs ih =>
    intro a b; simp only [List.foldl_cons]
    have h : a - b + (f x - g x) = (a + f x) - (b + g x) := by omega
    rw [h]; exact ih _ _

theorem sum7_add (f g : Fin 7 → Int) :
    sum7 (fun k => f k + g k) = sum7 f + sum7 g := by
  simp only [sum7]
  suffices ∀ (l : List (Fin 7)) (a b : Int),
      l.foldl (fun acc k => acc + (f k + g k)) (a + b) =
      l.foldl (fun acc k => acc + f k) a + l.foldl (fun acc k => acc + g k) b by
    exact this (List.finRange 7) 0 0
  intro l; induction l with
  | nil => intro a b; rfl
  | cons x xs ih =>
    intro a b; simp only [List.foldl_cons]
    have h : a + b + (f x + g x) = (a + f x) + (b + g x) := by omega
    rw [h]; exact ih _ _

theorem sum7_sub (f g : Fin 7 → Int) :
    sum7 (fun k => f k - g k) = sum7 f - sum7 g := by
  simp only [sum7]
  suffices ∀ (l : List (Fin 7)) (a b : Int),
      l.foldl (fun acc k => acc + (f k - g k)) (a - b) =
      l.foldl (fun acc k => acc + f k) a - l.foldl (fun acc k => acc + g k) b by
    exact this (List.finRange 7) 0 0
  intro l; induction l with
  | nil => intro a b; rfl
  | cons x xs ih =>
    intro a b; simp only [List.foldl_cons]
    have h : a - b + (f x - g x) = (a + f x) - (b + g x) := by omega
    rw [h]; exact ih _ _

theorem sum7_smul (c : Int) (f : Fin 7 → Int) :
    sum7 (fun k => c * f k) = c * sum7 f := by
  simp only [sum7]
  suffices ∀ (l : List (Fin 7)) (a : Int),
      l.foldl (fun acc k => acc + c * f k) (c * a) =
      c * l.foldl (fun acc k => acc + f k) a by
    exact this (List.finRange 7) 0
  intro l; induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a; simp only [List.foldl_cons]
    have h : c * a + c * f x = c * (a + f x) := by rw [Int.mul_add]
    rw [h]; exact ih _

theorem sum14_comp_reindex (f : Idx → Int) :
    sum14 (fun k => f (compIdx k)) = sum14 f := by
  simp only [sum14]
  have h1 : ∀ l : List Idx, l.foldl (fun acc k => acc + f (compIdx k)) 0 =
      (l.map compIdx).foldl (fun acc k => acc + f k) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      suffices ∀ (m : List Idx) (a : Int), m.foldl (fun acc k => acc + f k) a = a + m.foldl (fun acc k => acc + f k) 0 by
        rw [this (xs.map compIdx) (0 + f (compIdx x)), ih, this (xs.map compIdx) (f (compIdx x))]
        omega
      intro m; induction m with
      | nil => intro a; simp
      | cons y ys ihy =>
        intro a; simp only [List.foldl_cons]
        rw [ihy (a + f y), ihy (0 + f y)]; omega
  rw [h1]
  have hmap : (List.finRange 14).map compIdx = (List.finRange 14).reverse := by decide
  rw [hmap]
  suffices ∀ (l : List Idx) (a : Int),
      l.reverse.foldl (fun acc k => acc + f k) a = l.foldl (fun acc k => acc + f k) a by
    exact this (List.finRange 14) 0
  intro l; induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    have hfold_append : ∀ (m : List Idx) (z : Idx) (b : Int),
        (m ++ [z]).foldl (fun acc k => acc + f k) b = m.foldl (fun acc k => acc + f k) b + f z := by
      intro m; induction m with
      | nil => intro z b; simp
      | cons y ys ihm => intro z b; simp only [List.cons_append, List.foldl_cons]; exact ihm z (b + f y)
    simp only [List.reverse_cons, List.foldl_cons]
    rw [hfold_append, ih]
    suffices ∀ (m : List Idx) (b : Int), m.foldl (fun acc k => acc + f k) b = b + m.foldl (fun acc k => acc + f k) 0 by
      rw [this xs (a + f x), this xs a]; omega
    intro m; induction m with
    | nil => intro b; simp
    | cons y ys ihm => intro b; simp only [List.foldl_cons]; rw [ihm (b + f y), ihm (0 + f y)]; omega

theorem add_inv {X Y : Mat14} (hX : LatticeInvariant X) (hY : LatticeInvariant Y) :
    LatticeInvariant (matAdd X Y) := by
  rcases hX with ⟨⟨hXs1, hXs2⟩, hXp, hXt⟩
  rcases hY with ⟨⟨hYs1, hYs2⟩, hYp, hYt⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j; simp only [matAdd]; rw [hXs1 i j, hYs1 i j]; omega
  · intro i; simp only [matAdd]; rw [hXs2 i, hYs2 i]; omega
  · intro u v
    have hu := hXp u v; have hv := hYp u v
    simp only [matAdd] at *; omega
  · simp only [TauMod4, tau, matAdd] at *
    rw [sum7_add]; omega

theorem sub_inv {X Y : Mat14} (hX : LatticeInvariant X) (hY : LatticeInvariant Y) :
    LatticeInvariant (matSub X Y) := by
  rcases hX with ⟨⟨hXs1, hXs2⟩, hXp, hXt⟩
  rcases hY with ⟨⟨hYs1, hYs2⟩, hYp, hYt⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j; simp only [matSub]; rw [hXs1 i j, hYs1 i j]; omega
  · intro i; simp only [matSub]; rw [hXs2 i, hYs2 i]; omega
  · intro u v
    have hu := hXp u v; have hv := hYp u v
    simp only [matSub] at *; omega
  · simp only [TauMod4, tau, matSub] at *
    rw [sum7_sub]; omega

theorem smul_inv (c : Int) {X : Mat14} (hX : LatticeInvariant X) :
    LatticeInvariant (matSmul c X) := by
  rcases hX with ⟨⟨hXs1, hXs2⟩, hXp, hXt⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j; simp only [matSmul]; rw [hXs1 i j]; omega
  · intro i; simp only [matSmul]; rw [hXs2 i]; omega
  · intro u v
    have hu := hXp u v
    simp only [matSmul]
    have hdiff : c * X u v - c * X (compIdx u) (compIdx v) =
        c * (X u v - X (compIdx u) (compIdx v)) := by rw [Int.mul_sub]
    rw [hdiff]; omega
  · simp only [TauMod4, tau, matSmul] at *
    rw [sum7_smul]; omega

theorem comm_skew {X Y : Mat14} (hX : IsSkew X) (hY : IsSkew Y) :
    IsSkew (matComm X Y) := by
  rcases hX with ⟨hXs1, _⟩
  rcases hY with ⟨hYs1, _⟩
  have h1 : ∀ i j, matComm X Y i j = - matComm X Y j i := by
    intro i j
    simp only [matComm, matSub, matMul]
    rw [← sum14_sub, ← sum14_sub]
    have hterm : ∀ k, X i k * Y k j - Y i k * X k j = - (X j k * Y k i - Y j k * X k i) := by
      intro k
      rw [hXs1 i k, hYs1 k j, hYs1 i k, hXs1 k j]
      have p1 : (- X k i) * (- Y j k) = X k i * Y j k := Int.neg_mul_neg _ _
      have p2 : (- Y k i) * (- X j k) = Y k i * X j k := Int.neg_mul_neg _ _
      rw [p1, p2]; omega
    simp only [sum14]
    suffices ∀ (l : List Idx) (a : Int),
        l.foldl (fun acc k => acc + (X i k * Y k j - Y i k * X k j)) (- a) =
        - l.foldl (fun acc k => acc + (X j k * Y k i - Y j k * X k i)) a by
      exact this (List.finRange 14) 0
    intro l; induction l with
    | nil => intro a; rfl
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons]
      have ha : -a + (X i x * Y x j - Y i x * X x j) = - (a + (X j x * Y x i - Y j x * X x i)) := by
        rw [hterm x]; omega
      rw [ha]; exact ih _
  refine ⟨h1, ?_⟩
  intro i
  have hii := h1 i i
  omega

theorem comm_parity {X Y : Mat14} (hXp : CompParity X) (hYp : CompParity Y) :
    CompParity (matComm X Y) := by
  intro u v
  simp only [matComm, matSub, matMul]
  have hmul : (sum14 (fun k => X u k * Y k v) - sum14 (fun k => X (compIdx u) k * Y k (compIdx v))) % 2 = 0 := by
    rw [← sum14_comp_reindex (fun k => X (compIdx u) k * Y k (compIdx v))]
    rw [← sum14_sub]
    simp only [sum14]
    suffices ∀ (l : List Idx) (a : Int), a % 2 = 0 →
        (l.foldl (fun acc k => acc + (X u k * Y k v - X (compIdx u) (compIdx k) * Y (compIdx k) (compIdx v))) a) % 2 = 0 by
      exact this (List.finRange 14) 0 rfl
    intro l; induction l with
    | nil => intro a ha; exact ha
    | cons x xs ih =>
      intro a ha; simp only [List.foldl_cons]
      apply ih
      have hx := hXp u x
      have hy := hYp x v
      have hid : X u x * Y x v - X (compIdx u) (compIdx x) * Y (compIdx x) (compIdx v) =
          (X u x - X (compIdx u) (compIdx x)) * Y x v +
          X (compIdx u) (compIdx x) * (Y x v - Y (compIdx x) (compIdx v)) := by
        rw [Int.sub_mul, Int.mul_sub]; omega
      rw [hid]; omega
  have hmul2 : (sum14 (fun k => Y u k * X k v) - sum14 (fun k => Y (compIdx u) k * X k (compIdx v))) % 2 = 0 := by
    rw [← sum14_comp_reindex (fun k => Y (compIdx u) k * X k (compIdx v))]
    rw [← sum14_sub]
    simp only [sum14]
    suffices ∀ (l : List Idx) (a : Int), a % 2 = 0 →
        (l.foldl (fun acc k => acc + (Y u k * X k v - Y (compIdx u) (compIdx k) * X (compIdx k) (compIdx v))) a) % 2 = 0 by
      exact this (List.finRange 14) 0 rfl
    intro l; induction l with
    | nil => intro a ha; exact ha
    | cons x xs ih =>
      intro a ha; simp only [List.foldl_cons]
      apply ih
      have hy := hYp u x
      have hx := hXp x v
      have hid : Y u x * X x v - Y (compIdx u) (compIdx x) * X (compIdx x) (compIdx v) =
          (Y u x - Y (compIdx u) (compIdx x)) * X x v +
          Y (compIdx u) (compIdx x) * (X x v - X (compIdx x) (compIdx v)) := by
        rw [Int.sub_mul, Int.mul_sub]; omega
      rw [hid]; omega
  omega

/-- 7x7 blocks from Section 5.4:
    Delta_Z(i, j) = Z_{i, j} - Z_{13-i, 13-j}
    Gamma_Z(i, j) = Z_{j, 13-i} - Z_{i, 13-j} -/
def deltaBlock (Z : Mat14) (i j : Fin 7) : Int :=
  Z ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ - Z ⟨13 - i.val, by omega⟩ ⟨13 - j.val, by omega⟩

def gammaBlock (Z : Mat14) (i j : Fin 7) : Int :=
  Z ⟨j.val, by omega⟩ ⟨13 - i.val, by omega⟩ - Z ⟨i.val, by omega⟩ ⟨13 - j.val, by omega⟩

/-- Exact pairwise identity for any pair (i, j) under skew-symmetry of X and Y.
    Every product term is explicitly matched without nonlinear omega matching. -/
theorem pair_block_identity {X Y : Mat14} (hX : IsSkew X) (hY : IsSkew Y) (i j : Fin 7) :
    ((X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * Y ⟨j.val, by omega⟩ ⟨13 - i.val, by omega⟩ -
      Y ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * X ⟨j.val, by omega⟩ ⟨13 - i.val, by omega⟩) +
     (X ⟨i.val, by omega⟩ ⟨13 - j.val, by omega⟩ * Y ⟨13 - j.val, by omega⟩ ⟨13 - i.val, by omega⟩ -
      Y ⟨i.val, by omega⟩ ⟨13 - j.val, by omega⟩ * X ⟨13 - j.val, by omega⟩ ⟨13 - i.val, by omega⟩)) +
    ((X ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ * Y ⟨i.val, by omega⟩ ⟨13 - j.val, by omega⟩ -
      Y ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ * X ⟨i.val, by omega⟩ ⟨13 - j.val, by omega⟩) +
     (X ⟨j.val, by omega⟩ ⟨13 - i.val, by omega⟩ * Y ⟨13 - i.val, by omega⟩ ⟨13 - j.val, by omega⟩ -
      Y ⟨j.val, by omega⟩ ⟨13 - i.val, by omega⟩ * X ⟨13 - i.val, by omega⟩ ⟨13 - j.val, by omega⟩)) =
    deltaBlock X i j * gammaBlock Y i j - deltaBlock Y i j * gammaBlock X i j := by
  rcases hX with ⟨skX, _⟩
  rcases hY with ⟨skY, _⟩
  simp only [deltaBlock, gammaBlock]
  rw [skX ⟨j.val, by omega⟩ ⟨i.val, by omega⟩,
      skY ⟨j.val, by omega⟩ ⟨i.val, by omega⟩,
      skY ⟨13 - j.val, by omega⟩ ⟨13 - i.val, by omega⟩,
      skX ⟨13 - j.val, by omega⟩ ⟨13 - i.val, by omega⟩,
      skX ⟨13 - i.val, by omega⟩ ⟨13 - j.val, by omega⟩,
      skY ⟨13 - i.val, by omega⟩ ⟨13 - j.val, by omega⟩]
  rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega

theorem diag_block_zero {X Y : Mat14} (hX : IsSkew X) (hY : IsSkew Y) (i : Fin 7) :
    (X ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ * Y ⟨i.val, by omega⟩ ⟨13 - i.val, by omega⟩ -
     Y ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ * X ⟨i.val, by omega⟩ ⟨13 - i.val, by omega⟩) +
    (X ⟨i.val, by omega⟩ ⟨13 - i.val, by omega⟩ * Y ⟨13 - i.val, by omega⟩ ⟨13 - i.val, by omega⟩ -
     Y ⟨i.val, by omega⟩ ⟨13 - i.val, by omega⟩ * X ⟨13 - i.val, by omega⟩ ⟨13 - i.val, by omega⟩) = 0 := by
  rcases hX with ⟨_, dX⟩
  rcases hY with ⟨_, dY⟩
  rw [dX, dY, dY, dX]
  simp

theorem tau_comm_block_identity {X Y : Mat14} (hX : IsSkew X) (hY : IsSkew Y) :
    tau (matComm X Y) =
      sum7 (fun i => sum7 (fun j =>
        if i.val < j.val then
          deltaBlock X i j * gammaBlock Y i j - deltaBlock Y i j * gammaBlock X i j
        else 0)) := by
  have h7 : List.finRange 7 =
      [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩] := rfl
  have h14 : List.finRange 14 =
      [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩,
       ⟨7,by decide⟩, ⟨8,by decide⟩, ⟨9,by decide⟩, ⟨10,by decide⟩, ⟨11,by decide⟩, ⟨12,by decide⟩, ⟨13,by decide⟩] := rfl
  simp only [tau, matComm, matSub, matMul, sum7, sum14, h7, h14]
  simp only [List.foldl_cons, List.foldl_nil]
  -- Reduce 7 diagonal terms to 0
  have d0 := diag_block_zero hX hY ⟨0,by decide⟩
  have d1 := diag_block_zero hX hY ⟨1,by decide⟩
  have d2 := diag_block_zero hX hY ⟨2,by decide⟩
  have d3 := diag_block_zero hX hY ⟨3,by decide⟩
  have d4 := diag_block_zero hX hY ⟨4,by decide⟩
  have d5 := diag_block_zero hX hY ⟨5,by decide⟩
  have d6 := diag_block_zero hX hY ⟨6,by decide⟩
  -- Rewrite all 21 upper-triangular pairs (i < j) via pair_block_identity
  have p01 := pair_block_identity hX hY ⟨0,by decide⟩ ⟨1,by decide⟩
  have p02 := pair_block_identity hX hY ⟨0,by decide⟩ ⟨2,by decide⟩
  have p03 := pair_block_identity hX hY ⟨0,by decide⟩ ⟨3,by decide⟩
  have p04 := pair_block_identity hX hY ⟨0,by decide⟩ ⟨4,by decide⟩
  have p05 := pair_block_identity hX hY ⟨0,by decide⟩ ⟨5,by decide⟩
  have p06 := pair_block_identity hX hY ⟨0,by decide⟩ ⟨6,by decide⟩
  have p12 := pair_block_identity hX hY ⟨1,by decide⟩ ⟨2,by decide⟩
  have p13 := pair_block_identity hX hY ⟨1,by decide⟩ ⟨3,by decide⟩
  have p14 := pair_block_identity hX hY ⟨1,by decide⟩ ⟨4,by decide⟩
  have p15 := pair_block_identity hX hY ⟨1,by decide⟩ ⟨5,by decide⟩
  have p16 := pair_block_identity hX hY ⟨1,by decide⟩ ⟨6,by decide⟩
  have p23 := pair_block_identity hX hY ⟨2,by decide⟩ ⟨3,by decide⟩
  have p24 := pair_block_identity hX hY ⟨2,by decide⟩ ⟨4,by decide⟩
  have p25 := pair_block_identity hX hY ⟨2,by decide⟩ ⟨5,by decide⟩
  have p26 := pair_block_identity hX hY ⟨2,by decide⟩ ⟨6,by decide⟩
  have p34 := pair_block_identity hX hY ⟨3,by decide⟩ ⟨4,by decide⟩
  have p35 := pair_block_identity hX hY ⟨3,by decide⟩ ⟨5,by decide⟩
  have p36 := pair_block_identity hX hY ⟨3,by decide⟩ ⟨6,by decide⟩
  have p45 := pair_block_identity hX hY ⟨4,by decide⟩ ⟨5,by decide⟩
  have p46 := pair_block_identity hX hY ⟨4,by decide⟩ ⟨6,by decide⟩
  have p56 := pair_block_identity hX hY ⟨5,by decide⟩ ⟨6,by decide⟩
  -- Every product atom on LHS now appears identically inside d0..d6 and p01..p56,
  -- so LHS - RHS is purely linear in the product atoms and closes by omega.
  omega

theorem delta_even {Z : Mat14} (hZp : CompParity Z) (i j : Fin 7) :
    deltaBlock Z i j % 2 = 0 := by
  have h := hZp ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  simpa [deltaBlock, compIdx] using h

theorem gamma_even {Z : Mat14} (hZp : CompParity Z) (i j : Fin 7) :
    gammaBlock Z i j % 2 = 0 := by
  have h := hZp ⟨j.val, by omega⟩ ⟨13 - i.val, by omega⟩
  have hc1 : compIdx ⟨j.val, by omega⟩ = ⟨13 - j.val, by omega⟩ := rfl
  have hc2 : compIdx ⟨13 - i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
    ext; simp [compIdx]; omega
  rw [hc1, hc2] at h
  simpa [gammaBlock] using h

theorem prod_even_mod4 {a b : Int} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    (a * b) % 4 = 0 := by
  have h1 : a = 2 * (a / 2) := by omega
  have h2 : b = 2 * (b / 2) := by omega
  rw [h1, h2]
  have h3 : (2 * (a / 2)) * (2 * (b / 2)) = 4 * ((a / 2) * (b / 2)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (a / 2) 2 (b / 2), Int.mul_comm (a / 2) 2,
        Int.mul_assoc 2 (a / 2) (b / 2), ← Int.mul_assoc 2 2 _]
    rfl
  rw [h3]; omega

theorem comm_tau_mod4 {X Y : Mat14}
    (hXs : IsSkew X) (hYs : IsSkew Y)
    (hXp : CompParity X) (hYp : CompParity Y) :
    TauMod4 (matComm X Y) := by
  unfold TauMod4
  rw [tau_comm_block_identity hXs hYs]
  have hterm : ∀ i j : Fin 7,
      (if i.val < j.val then
        deltaBlock X i j * gammaBlock Y i j - deltaBlock Y i j * gammaBlock X i j
      else 0) % 4 = 0 := by
    intro i j
    split
    · have h1 := prod_even_mod4 (delta_even hXp i j) (gamma_even hYp i j)
      have h2 := prod_even_mod4 (delta_even hYp i j) (gamma_even hXp i j)
      omega
    · rfl
  simp only [sum7]
  suffices ∀ (l1 : List (Fin 7)) (a : Int), a % 4 = 0 →
      (l1.foldl (fun acc i => acc + (List.finRange 7).foldl (fun acc2 j => acc2 +
        if i.val < j.val then deltaBlock X i j * gammaBlock Y i j - deltaBlock Y i j * gammaBlock X i j else 0) 0) a) % 4 = 0 by
    exact this (List.finRange 7) 0 rfl
  intro l1; induction l1 with
  | nil => intro a ha; exact ha
  | cons x xs ih =>
    intro a ha; simp only [List.foldl_cons]
    apply ih
    suffices ∀ (l2 : List (Fin 7)) (b : Int), b % 4 = 0 →
        (l2.foldl (fun acc2 j => acc2 +
          if x.val < j.val then deltaBlock X x j * gammaBlock Y x j - deltaBlock Y x j * gammaBlock X x j else 0) b) % 4 = 0 by
      have hinner := this (List.finRange 7) 0 rfl
      omega
    intro l2; induction l2 with
    | nil => intro b hb; exact hb
    | cons y ys ihy =>
      intro b hb; simp only [List.foldl_cons]
      apply ihy
      have hy := hterm x y
      omega

theorem comm_inv {X Y : Mat14} (hX : LatticeInvariant X) (hY : LatticeInvariant Y) :
    LatticeInvariant (matComm X Y) := by
  rcases hX with ⟨hXs, hXp, _⟩
  rcases hY with ⟨hYs, hYp, _⟩
  exact ⟨comm_skew hXs hYs, comm_parity hXp hYp, comm_tau_mod4 hXs hYs hXp hYp⟩

theorem inLieSpan_invariant {X : Mat14} (h : InLieSpan X) : LatticeInvariant X := by
  induction h with
  | genA j => exact genA_inv j
  | genB j => exact genB_inv j
  | add _ _ ihX ihY => exact add_inv ihX ihY
  | sub _ _ ihX ihY => exact sub_inv ihX ihY
  | smul c _ ihX => exact smul_inv c ihX
  | comm _ _ ihX ihY => exact comm_inv ihX ihY
  | congr heq _ ihX =>
    rcases ihX with ⟨⟨hXs1, hXs2⟩, hXp, hXt⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j; rw [← heq i j, ← heq j i]; exact hXs1 i j
    · intro i; rw [← heq i i]; exact hXs2 i
    · intro u v; rw [← heq u v, ← heq (compIdx u) (compIdx v)]; exact hXp u v
    · simp only [TauMod4, tau] at *
      have hsum : sum7 (fun u => _ ⟨u.val, _⟩ ⟨13 - u.val, _⟩) =
                  sum7 (fun u => _ ⟨u.val, _⟩ ⟨13 - u.val, _⟩) := by
        congr 1; funext u; exact (heq _ _).symm
      rw [hsum]; exact hXt

theorem two_F013_tau_ne_zero :
    ¬ TauMod4 (matSmul 2 (F ⟨0, by decide⟩ ⟨13, by decide⟩)) := by
  decide

/-- Lower Bound (k = 2): 2 * F_{0, 13} ∉ L_4 -/
theorem two_F013_not_in_L4 :
    ¬ InLieSpan (matSmul 2 (F ⟨0, by decide⟩ ⟨13, by decide⟩)) := by
  intro hIn
  have hInv := inLieSpan_invariant hIn
  exact two_F013_tau_ne_zero hInv.2.2

/-- Lower Bound (k = 1): F_{0, 13} ∉ L_4 (immediate corollary via scaling by 2) -/
theorem F013_not_in_L4 :
    ¬ InLieSpan (F ⟨0, by decide⟩ ⟨13, by decide⟩) := by
  intro hIn
  have h2 : InLieSpan (matSmul 2 (F ⟨0, by decide⟩ ⟨13, by decide⟩)) :=
    InLieSpan.smul 2 hIn
  exact two_F013_not_in_L4 h2

end IntegralLatticeCl40
