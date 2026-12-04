namespace Level4_UniversalCover

def modN (q : Nat) : Nat := q * q + q + 1
def inBlockA (q x : Nat) : Prop := x ≤ q
def inBlockB (q y : Nat) : Prop := ∃ a : Nat, a ≤ q ∧ y = a * (q + 1)

theorem universal_zero_hole_cover (q d : Nat) (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hd2 : d ≤ q * q + q) :
    ∃ x y : Nat, inBlockA q x ∧ inBlockB q y ∧ (x + y) % modN q = d := by
  let a := d / (q + 1)
  let b := d % (q + 1)
  have hq1_pos : 0 < q + 1 := Nat.succ_pos q
  have hb_le : b ≤ q := Nat.le_of_lt_succ (Nat.mod_lt d hq1_pos)
  have ha_le : a ≤ q := by
    have hlt_mul : d < (q + 1) * (q + 1) := by
      have : (q + 1) * (q + 1) = q * q + q + q + 1 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt_mul)
  have hdiv_mod : b + a * (q + 1) = d := by
    have h := Nat.mod_add_div d (q + 1)
    rw [Nat.mul_comm (q + 1) a] at h
    exact h
  have hd_lt_N : d < modN q := by dsimp [modN]; omega
  refine ⟨b, a * (q + 1), hb_le, ⟨a, ha_le, rfl⟩, ?_⟩
  rw [hdiv_mod]
  exact Nat.mod_eq_of_lt hd_lt_N

theorem composite_order12_from_6_and_10 :
    modN 6 = 43 ∧
    modN 10 = 111 ∧
    modN 12 = 157 ∧
    modN 6 + modN 10 + 3 = modN 12 := by
  decide

end Level4_UniversalCover


namespace Level5_E8GolayAndMagicSquare

open Level0_Difference Level1_FanoLogic

def derDim : Nat → Nat
  | 1 => 0
  | 2 => 0
  | 4 => 3
  | 8 => 14
  | _ => 0

def titsMagicDim (d1 d2 : Nat) : Nat :=
  let derJ3 (d : Nat) : Nat :=
    match d with
    | 1 => 3
    | 2 => 8
    | 4 => 21
    | 8 => 52
    | _ => 0
  derDim d1 + derJ3 d2 + (d1 - 1) * (3 * d2 + 2)

theorem freudenthal_tits_magic_square_e8 :
    let dims := 1 :: 2 :: 4 :: 8 :: []
    (dims.map (titsMagicDim 1) = 3 :: 8 :: 21 :: 52 :: []) ∧
    (dims.map (titsMagicDim 2) = 8 :: 16 :: 35 :: 78 :: []) ∧
    (dims.map (titsMagicDim 4) = 21 :: 35 :: 66 :: 133 :: []) ∧
    (dims.map (titsMagicDim 8) = 52 :: 78 :: 133 :: 248 :: []) ∧
    (∀ d1 ∈ dims, ∀ d2 ∈ dims, titsMagicDim d1 d2 = titsMagicDim d2 d1) ∧
    (titsMagicDim 8 8 = 240 + stateSpaceCard) := by
  decide

def fanoLineMasks : List UInt8 :=
  allPolarLines.map fun L =>
    L.foldl (fun acc p => acc ||| (1 <<< p.val.toUInt8)) 0

def popcount8 (x : UInt8) : Nat :=
  (List.range 8).foldl (fun acc i => acc + ((x >>> i.toUInt8) &&& 1).toNat) 0

def hamming8Codewords : List UInt8 :=
  (List.range 256).filterMap fun n =>
    let b : UInt8 := n.toUInt8
    let ortho := fanoLineMasks.all fun m => popcount8 (b &&& m) % 2 == 0
    let evenPar := popcount8 b % 2 == 0
    if ortho && evenPar then some b else none

theorem fano_hamming8_error_autocorrection :
    (hamming8Codewords.length = 16) ∧
    (∀ c1 ∈ hamming8Codewords, ∀ c2 ∈ hamming8Codewords,
      c1 ≠ c2 → 4 ≤ popcount8 (c1 ^^^ c2)) ∧
    (∀ u ∈ hamming8Codewords, ∀ bit : Fin 8,
      let corrupted := u ^^^ ((1 : UInt8) <<< bit.val.toUInt8)
      (hamming8Codewords.filter fun w => popcount8 (corrupted ^^^ w) ≤ 1) = u :: []) := by
  decide
