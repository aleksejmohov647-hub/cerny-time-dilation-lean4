namespace Level15_FactorialAndSubfactorialCounting

open Level0_Difference

/-- Перевод числа n в факториальную систему счисления (код Лемера):
    возвращает список цифр [d₁, d₂, ..., d_m], где n = ∑ d_k * k! и 0 ≤ d_k ≤ k. -/
def toFactorialDigitsAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | fuel + 1, k, n =>
    (n % (k + 1)) :: toFactorialDigitsAux fuel (k + 1) (n / (k + 1))

def toFactorialDigits (n : Nat) : List Nat :=
  toFactorialDigitsAux 12 1 n

/-- Обратная свёртка факториальных цифр [d₁, d₂, ...] в натуральное число. -/
def fromFactorialDigitsAux (k : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * fact k + fromFactorialDigitsAux (k + 1) ds

def fromFactorialDigits (ds : List Nat) : Nat :=
  fromFactorialDigitsAux 1 ds

/-- Проверка корректности факториальных цифр: на позиции k цифра строго ≤ k. -/
def validFactorialDigitsAux (k : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => (d ≤ k) && validFactorialDigitsAux (k + 1) ds

/-- Жадный субфакториальный базис чистых различий:
    веса [!6=265, !5=44, !4=9, !3=2, !2=1]. -/
def subfactWeightsDesc : List Nat :=
  (subfact 6) :: (subfact 5) :: (subfact 4) :: (subfact 3) :: (subfact 2) :: []

def greedySubfactDecomp : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, n =>
    let q := n / w
    q :: greedySubfactDecomp ws (n % w)

def evalSubfactDecomp : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, q :: qs => q * w + evalSubfactDecomp ws qs

/-- Теорема о смешанных (непозиционных) системах счёта Наблюдателя:
    1) Полнота и однозначность факториальной системы счисления: для всех n < 720 = 6!
       прямое и обратное преобразования взаимно обратны, а разряд k ограничен [0..k].
    2) Полнота субфакториального счёта чистых различий: любое число n < 1000
       точно представимо в базисе субфакториалов {!2, !3, !4, !5, !6}.
    3) Каноническое расщепление счёта на новизну (!n) и память (Δ(n) = n! - !n):
       на глубине сатурации n = 3 имеем !3 = 2 и Δ(3) = 4 (соотношение 1 : 2),
       а начиная с n = 4 субфакториальный рост обгоняет двоичный (!4 = 9 > 2³). -/
theorem factorial_and_subfactorial_counting_laws :
    (∀ n ∈ List.range 720,
      let ds := toFactorialDigits n
      fromFactorialDigits ds = n ∧ validFactorialDigitsAux 1 ds = true) ∧
    (∀ n ∈ List.range 1000,
      let qs := greedySubfactDecomp subfactWeightsDesc n
      evalSubfactDecomp subfactWeightsDesc qs = n) ∧
    (subfact 3 = 2 ∧ delta 3 = 4 ∧ subfact 3 + delta 3 = fact 3) ∧
    (subfact 4 > 2 ^ 3 ∧ subfact 5 > 2 ^ 5 ∧ subfact 6 > 2 ^ 8) := by
  decide

end Level15_FactorialAndSubfactorialCounting
