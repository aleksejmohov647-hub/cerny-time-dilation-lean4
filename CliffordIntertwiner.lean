abbrev CInt := Int × Int

def cAdd (z1 z2 : CInt) : CInt := (z1.1 + z2.1, z1.2 + z2.2)
def cMul (z1 z2 : CInt) : CInt :=
  (z1.1 * z2.1 - z1.2 * z2.2, z1.1 * z2.2 + z1.2 * z2.1)
def cConj (z : CInt) : CInt := (z.1, -z.2)

def octLeftMulOp (a : FanoPt) (x : OctBasis) : Int × OctBasis :=
  octMulBasis ⟨a.val + 1, by
    have ha := a.isLt
    change a.val < 7 at ha
    change a.val + 1 < 8
    omega⟩ x

def sigmaZSign4 (s : Fin 4) : Int :=
  if s.val == 0 || s.val == 3 then 1 else -1

def octSpinToIdx (o : OctBasis) (s : Fin 4) : Fin 32 :=
  ⟨o.val + 8 * s.val, by
    have ho := o.isLt
    change o.val < 8 at ho
    omega⟩

def idxToOctSpin (i : Fin 32) : OctBasis × Fin 4 :=
  (⟨i.val % 8, by omega⟩, ⟨i.val / 8, by omega⟩)

def gammaOctAction (A : Fin 10) (i : Fin 32) : CInt × Fin 32 :=
  let (o, s) := idxToOctSpin i
  let sz := sigmaZSign4 s
  match A with

  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
    let a : FanoPt := ⟨A.val, by decide⟩
    let (sgn, o') := octLeftMulOp a o
    ((0, sgn * sz), octSpinToIdx o' s)
  | ⟨7, _⟩ =>
    let s' : Fin 4 := ⟨s.val ^^^ 1, by fin_cases s <;> decide⟩
    ((1, 0), octSpinToIdx o s')
  | ⟨8, _⟩ =>
    let s' : Fin 4 := ⟨s.val ^^^ 1, by fin_cases s <;> decide⟩
    let ph : Int := if (s.val &&& 1) == 1 then -1 else 1
    ((0, ph), octSpinToIdx o s')
  | ⟨9, _⟩ =>
    let s' : Fin 4 := ⟨s.val ^^^ 2, by fin_cases s <;> decide⟩
    let ph : Int := if (s.val &&& 1) == 1 then -1 else 1
    ((ph, 0), octSpinToIdx o s')

def jwSign (m : Fin 32) (k : Nat) : Int :=
  let lowerMask := m.val &&& ((1 <<< k) - 1)
  let cnt := ((lowerMask &&& 1) >>> 0) + ((lowerMask &&& 2) >>> 1) +
             ((lowerMask &&& 4) >>> 2) + ((lowerMask &&& 8) >>> 3)
  if cnt % 2 == 0 then 1 else -1

def gammaWittAction (A : Fin 10) (m : Fin 32) : CInt × Fin 32 :=
  let k : Nat := A.val / 2
  let s := jwSign m k
  let m' : Fin 32 := ⟨m.val ^^^ (1 <<< k), by
    have hm := m.isLt
    have hk : k < 5 := by omega
    interval_cases k <;> simp <;> omega⟩
  let bitSet := ((m.val >>> k) &&& 1) == 1
  if A.val % 2 == 0 then
    ((s, 0), m')
  else
    let ph : Int := if bitSet then -s else s
    ((0, ph), m')

def applyMaskOct (mask : Nat) (i : Fin 32) : CInt × Fin 32 :=
  (List.range 10).foldl (fun (accZ, accI) bit =>
    if ((mask >>> bit) &&& 1) == 1 then
      let (z, nextI) := gammaOctAction ⟨bit, by omega⟩ accI
      (cMul accZ z, nextI)
    else (accZ, accI)) ((1, 0), i)

def applyMaskWitt (mask : Nat) (m : Fin 32) : CInt × Fin 32 :=
  (List.range 10).foldl (fun (accZ, accM) bit =>
    if ((mask >>> bit) &&& 1) == 1 then
      let (z, nextM) := gammaWittAction ⟨bit, by omega⟩ accM
      (cMul accZ z, nextM)
    else (accZ, accM)) ((1, 0), m)

def buildIntertwinerMatrix : Array (Array CInt) :=
  let allMasks := List.range 1024
  let pairs := allMasks.map fun mask =>
    let (zW, row) := applyMaskWitt mask 0
    let (zO, col) := applyMaskOct mask 0
    (row, col, cMul zW (cConj zO))
  let initMat := Array.replicate 32 (Array.replicate 32 (0, 0))
  pairs.foldl (fun mat (row, col, val) =>
    let rArr := mat[row.val]!
    let cur := rArr[col.val]!
    mat.set! row.val (rArr.set! col.val (cAdd cur val))) initMat

def intertwinerU : Array (Array CInt) := buildIntertwinerMatrix

def getU (row col : Fin 32) : CInt :=
  (intertwinerU[row.val]!)[col.val]!
