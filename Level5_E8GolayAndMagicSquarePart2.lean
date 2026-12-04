abbrev PackedRoot8 := UInt64

def packCoord (c : Int) : UInt64 := ((c + 8).toNat.toUInt64) &&& 0xF
def unpackCoord (r : PackedRoot8) (i : Nat) : Int :=
  (((r >>> (i * 4).toUInt64) &&& 0xF).toNat : Int) - 8

def packRoot8 (coords : List Int) : PackedRoot8 :=
  (List.range 8).foldl (fun acc i =>
    acc ||| (packCoord (coords.getD i 0) <<< (i * 4).toUInt64)) 0

def fastDot8 (r1 r2 : PackedRoot8) : Int :=
  (List.range 8).foldl (fun acc i => acc + unpackCoord r1 i * unpackCoord r2 i) 0

def d8Roots : List PackedRoot8 :=
  (List.range 8).flatMap fun i =>
    (List.range 8).flatMap fun j =>
      if i < j then
        ((-2 : Int) :: 2 :: []).flatMap fun si =>
          ((-2 : Int) :: 2 :: []).map fun sj =>
            packRoot8 ((List.range 8).map fun k => if k == i then si else if k == j then sj else 0)
      else []

def spinorRoots : List PackedRoot8 :=
  (List.range 256).filterMap fun mask =>
    let b : UInt8 := mask.toUInt8
    if popcount8 b % 2 == 0 then
      some (packRoot8 ((List.range 8).map fun i => if ((b >>> i.toUInt8) &&& 1) == 1 then -1 else 1))
    else none

def e8Roots : List PackedRoot8 := d8Roots ++ spinorRoots

def fastWeylReflect8 (alpha beta : PackedRoot8) : PackedRoot8 :=
  let k := fastDot8 alpha beta / 4
  packRoot8 ((List.range 8).map fun i => unpackCoord beta i - k * unpackCoord alpha i)

def e8SimpleRoots : List PackedRoot8 :=
  (( 1 :: -1 :: -1 :: -1 :: -1 :: -1 :: -1 :: 1 :: []) ::
   ( 2 ::  2 ::  0 ::  0 ::  0 ::  0 ::  0 :: 0 :: []) ::
   (-2 ::  2 ::  0 ::  0 ::  0 ::  0 ::  0 :: 0 :: []) ::
   ( 0 :: -2 ::  2 ::  0 ::  0 ::  0 ::  0 :: 0 :: []) ::
   ( 0 ::  0 :: -2 ::  2 ::  0 ::  0 ::  0 :: 0 :: []) ::
   ( 0 ::  0 ::  0 :: -2 ::  2 ::  0 ::  0 :: 0 :: []) ::
   ( 0 ::  0 ::  0 ::  0 :: -2 ::  2 ::  0 :: 0 :: []) ::
   ( 0 ::  0 ::  0 ::  0 ::  0 :: -2 ::  2 :: 0 :: []) :: []).map packRoot8

def computedCartanE8 : List (List Int) :=
  e8SimpleRoots.map fun ai => e8SimpleRoots.map fun aj => fastDot8 ai aj / 4

def expectedCartanE8 : List (List Int) :=
  ( 2 ::  0 :: -1 ::  0 ::  0 ::  0 ::  0 ::  0 :: []) ::
  ( 0 ::  2 ::  0 :: -1 ::  0 ::  0 ::  0 ::  0 :: []) ::
  (-1 ::  0 ::  2 :: -1 ::  0 ::  0 ::  0 ::  0 :: []) ::
  ( 0 :: -1 :: -1 ::  2 :: -1 ::  0 ::  0 ::  0 :: []) ::
  ( 0 ::  0 ::  0 :: -1 ::  2 :: -1 ::  0 ::  0 :: []) ::
  ( 0 ::  0 ::  0 ::  0 :: -1 ::  2 :: -1 :: 0 :: []) ::
  ( 0 ::  0 ::  0 ::  0 ::  0 :: -1 ::  2 :: -1 :: []) ::
  ( 0 ::  0 ::  0 ::  0 ::  0 ::  0 :: -1 ::  2 :: []) :: []

theorem e8_root_system_240_closed :
    (e8Roots.length = 240) ∧
    (∀ r ∈ e8Roots, fastDot8 r r = 8) ∧
    (e8SimpleRoots.all fun r => e8Roots.contains r) ∧
    (computedCartanE8 = expectedCartanE8) ∧
    (let rootSet := e8Roots
     rootSet.all fun a => rootSet.all fun b => rootSet.contains (fastWeylReflect8 a b)) := by
  decide

def reverse8 (x : UInt8) : UInt8 :=
  (List.range 8).foldl (fun acc i =>
    acc ||| (((x >>> i.toUInt8) &&& 1) <<< (7 - i).toUInt8)) 0

def golay24WeightSpectrum : Array Nat := Id.run do
  let h8 := hamming8Codewords.toArray
  let h8Star := h8.map reverse8
  let mut hist := Array.replicate 25 0
  for a in h8 do
    for b in h8 do
      for c in h8Star do
        let w := popcount8 (a ^^^ c) + popcount8 (b ^^^ c) + popcount8 (a ^^^ b ^^^ c)
        hist := hist.set! w (hist[w]! + 1)
  return hist

theorem golay24_exact_spectrum :
    let hist := golay24WeightSpectrum
    (hist.foldl (· + ·) 0 = 4096) ∧
    (hist[0]! = 1) ∧
    (hist[8]! = 759) ∧
    (hist[12]! = 2576) ∧
    (hist[16]! = 759) ∧
    (hist[24]! = 1) ∧
    (∀ w : Nat, w < 25 → w ≠ 0 → w ≠ 8 → w ≠ 12 → w ≠ 16 → w ≠ 24 → hist[w]! = 0) := by
  decide

end Level5_E8GolayAndMagicSquare
