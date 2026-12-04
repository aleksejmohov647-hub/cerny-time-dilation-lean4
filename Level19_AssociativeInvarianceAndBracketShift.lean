namespace Level19_AssociativeInvarianceAndBracketShift

open Level0_Difference Level3_ObserverArithmetic

/-- Дефект перегруппировки скобок (целочисленный ассоциатор в (ℕ, ⊙₂)):
    Δ_assoc(a, b, c) = (a ⊙₂ b) ⊙₂ c - a ⊙₂ (b ⊙₂ c). -/
def obsAssocDefect (a b c : Nat) : Int :=
  (obsMul (obsMul a b) c : Int) - (obsMul a (obsMul b c) : Int)

/-- Теорема об антисимметрии временного сдвига скобок в (ℕ, ⊙₂):
    при инверсии последовательности (a, b, c) ↦ (c, b, a) дефект ассоциативности
    строго меняет знак на противоположный: Δ_assoc(c, b, a) = - Δ_assoc(a, b, c). -/
theorem obsAssocDefect_antisymmetric (a b c : Nat) :
    obsAssocDefect c b a = - obsAssocDefect a b c := by
  dsimp [obsAssocDefect, obsMul]
  rw [mulSym_triple_mirror 2 a b c, mulSym_triple_mirror 2 c b a]
  omega

/-- Главная теорема о стационарных резонансах и спектре сдвига скобок на [2..10]³:
    1) Первая нетривиальная (негибкая, a ≠ c) ассоциативная тройка в (ℕ, ⊙₂) —
       это (6, 3, 2): (6 ⊙₂ 3) ⊙₂ 2 = 6 ⊙₂ (3 ⊙₂ 2) = 92.
    2) На 729 тройках a, b, c ∈ [2..10]:
       - ровно 93 тройки ассоциативны (81 по закону гибкости a = c и 12 нетривиальных
         резонансов с a ≠ c);
       - ровно 318 троек имеют положительный сдвиг (Δ > 0) и ровно 318 троек —
         отрицательный сдвиг (Δ < 0) (идеальный баланс временного расширения/сжатия). -/
theorem bracket_shift_resonance_and_balance :
    (obsMul (obsMul 6 3) 2 = 92 ∧ obsMul 6 (obsMul 3 2) = 92 ∧ obsAssocDefect 6 3 2 = 0) ∧
    (let dom := (List.range 9).map (· + 2)
     let triples := dom.flatMap fun a => dom.flatMap fun b => dom.map fun c => (a, b, c)
     let zeroAll := triples.filter (fun (a, b, c) => obsAssocDefect a b c == 0)
     let zeroNonFlex := zeroAll.filter (fun (a, b, c) => a != c)
     let posShift := triples.filter (fun (a, b, c) => obsAssocDefect a b c > 0)
     let negShift := triples.filter (fun (a, b, c) => obsAssocDefect a b c < 0)
     triples.length = 729 ∧
     zeroAll.length = 93 ∧
     zeroNonFlex.length = 12 ∧
     posShift.length = 318 ∧
     negShift.length = 318) := by
  decide

end Level19_AssociativeInvarianceAndBracketShift
