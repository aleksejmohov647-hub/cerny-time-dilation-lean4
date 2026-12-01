/-!
  7VL: Формальная верификация «Простого числа Гротендика» (57),
  порога неединственности факторизации (n = 16) и критерия сдвинутых делителей
  в симметричной деформированной магме (ℕ, ⊙_eps) при кванте трения eps = !3 = 2.

  Математический критерий для eps = 2:
  a ⊙_2 b = a * b + 2 * |a - b| = n  (a ≥ b ≥ 2)
  ⇔ (a - 2)(b + 2) = n - 4  при u = a - 2 ≥ 1, 4 ≤ v = b + 2 ≤ u + 4 (v ≤ √(n) + 2).

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Среда: Standalone Lean 4 (только Init, ноль зависимостей, ноль sorry)
-/

namespace DiscreteTime7VL_Grothendieck57

/-! ### 1. Базовые константы из ядра 7VL -/

def sub3 : Nat := 2        -- Единственный простой субфакториал !3 = 2
def denomK : Nat := 45     -- Знаменатель калибровки оператора Зингера (48 - 3)
def orderA4 : Nat := 12    -- Порядок регулярной подгруппы A_4

/-! ### 2. Деформированное умножение наблюдателя с параметром трения eps -/

/-- Модуль разности |a - b| на натуральных числах -/
def absDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

/-- Направленное умножение наблюдателя: a ⊗_eps b = a * b + eps * max(0, a - b) -/
def mulDir (eps a b : Nat) : Nat :=
  a * b + eps * (a - b)

/-- Симметричное умножение наблюдателя: a ⊙_eps b = a * b + eps * |a - b| -/
def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

/-! ### 3. Предикаты разложимости и неразложимости (атомарности) -/

/-- Существование нетривиального направленного разложения n = a ⊗_eps b (a, b ≥ 2) -/
def isDecomposableDir (eps n : Nat) : Bool :=
  (List.range' 2 (n - 1)).any fun a =>
    (List.range' 2 (n - 1)).any fun b =>
      mulDir eps a b == n

/-- Неразложимость относительно направленного умножения ⊗_eps -/
def isPrimeDir (eps n : Nat) : Bool :=
  n ≥ 2 && !isDecomposableDir eps n

/-- Существование нетривиального симметричного разложения n = a ⊙_eps b (a ≥ b ≥ 2) -/
def isDecomposableSym (eps n : Nat) : Bool :=
  (List.range' 2 (n - 1)).any fun a =>
    (List.range' 2 (a - 1)).any fun b =>
      mulSym eps a b == n

/-- Неразложимость (атомарность) относительно симметричного умножения ⊙_eps -/
def isPrimeSym (eps n : Nat) : Bool :=
  n ≥ 2 && !isDecomposableSym eps n

/-! ### 4. Главная теорема о превращении 57 в неразложимый атом Гротендика -/

theorem grothendieck_57_becomes_prime :
    -- 1. Классический режим (eps = 0): 57 составное
    (mulSym 0 3 19 = 57 ∧ isPrimeSym 0 57 = false) ∧
    -- 2. Калибровочный режим (eps = 1): 57 и 19 оба разложимы
    (denomK + orderA4 = 57 ∧
     mulDir 1 15 3 = 57 ∧
     mulSym 1 15 3 = 57 ∧
     mulDir 1 7 2 = 19 ∧
     isPrimeDir 1 19 = false) ∧
    -- 3. Режим наблюдателя (eps = !3 = 2): 57 неразложимо в ⊙_2, тогда как 19 = 5 ⊙_2 3 разлагается
    (isPrimeSym sub3 57 = true ∧
     mulSym sub3 5 3 = 19 ∧
     isPrimeSym sub3 19 = false) := by
  decide

/-! ### 5. Явные свидетели разложения и локальная окрестность 57 при eps = !3 = 2 -/

theorem grothendieck_57_witnesses :
    mulSym sub3 5 3 = 19 ∧
    mulSym sub3 9 5 = 53 ∧
    mulSym sub3 15 2 = 56 ∧
    mulSym sub3 11 4 = 58 ∧
    mulSym sub3 13 3 = 59 := by
  decide

theorem grothendieck_57_neighborhood_check :
    isPrimeSym sub3 17 = true ∧
    isPrimeSym sub3 19 = false ∧
    isPrimeSym sub3 23 = true ∧
    isPrimeSym sub3 53 = false ∧
    isPrimeSym sub3 55 = true ∧
    isPrimeSym sub3 56 = false ∧
    isPrimeSym sub3 57 = true ∧
    isPrimeSym sub3 58 = false ∧
    isPrimeSym sub3 59 = false := by
  decide

/-! ### 6. Полный спектр симметричных атомов наблюдателя на отрезке [0..60] при eps = 2 -/

theorem observer_atoms_up_to_60 :
    List.filter (isPrimeSym sub3) (List.range 61) =
      [2, 3, 5, 6, 7, 9, 10, 11, 13, 15, 17, 18, 21, 22, 23,
       25, 27, 29, 30, 31, 33, 35, 37, 41, 42, 43, 45, 47, 55, 57] := by
  decide

/-! ### 7. Порог нарушения Основной теоремы арифметики (n = 16) при eps = !3 = 2 -/

/-- Подсчёт числа неупорядоченных пар (a ≥ b ≥ 2), дающих n = a ⊙_eps b -/
def directDecompositionsCount (eps n : Nat) : Nat :=
  (List.range' 2 (n - 1)).foldl (fun acc a =>
    acc + ((List.range' 2 (a - 1)).filter fun b => mulSym eps a b == n).length) 0

/-- Теорема:
    1. Для всех 2 ≤ n ≤ 15 каждое составное число имеет ровно одно прямое разложение на множители;
    2. n = 16 — минимальное число, где нарушается единственность разложения на атомы:
       16 = (2 ⊙_2 2) ⊙_2 (2 ⊙_2 2)  (4 атома)
       16 = 2 ⊙_2 5                    (2 атома, эластичность ρ(16) = 4/2 = 2). -/
theorem minimal_nonunique_factorization_at_16 :
    ((List.range' 2 14).all fun n => directDecompositionsCount sub3 n ≤ 1) = true ∧
    directDecompositionsCount sub3 16 = 2 ∧
    mulSym sub3 2 2 = 4 ∧
    mulSym sub3 4 4 = 16 ∧
    mulSym sub3 5 2 = 16 ∧
    isPrimeSym sub3 2 = true ∧
    isPrimeSym sub3 5 = true ∧
    isPrimeSym sub3 4 = false := by
  decide

/-! ### 8. Универсальная теорема редукции к сдвинутым делителям и счёт до 100 -/

/-- Точное алгебраическое тождество для кванта трения eps = !3 = 2:
    a ⊙_2 b - 4 = (a - 2) * (b + 2) для всех a ≥ b ≥ 2.
    Следствие: n разложимо ⇔ m = n - 4 допускает факторизацию m = u * v
    с u ≥ 1 и 4 ≤ v ≤ u + 4 (то есть v ≤ √(n) + 2). -/
theorem mulSym_sub3_shifted_divisor_identity (a b : Nat) (hb : b ≥ 2) (hab : a ≥ b) :
    mulSym sub3 a b - 4 = (a - 2) * (b + 2) := by
  have habs : absDiff a b = a - b := by
    unfold absDiff
    omega
  have hmul : mulSym sub3 a b = a * b + 2 * (a - b) := by
    unfold mulSym sub3
    rw [habs]
  rw [hmul]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans hb hab)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hsub1 : (2 + w + u) - (2 + w) = u := by omega
  have hsub2 : (2 + w + u) - 2 = w + u := by omega
  rw [hsub1, hsub2]
  have h1 : (2 + w + u) * (2 + w) + 2 * u =
      (w + u) * (2 + w + 2) + 4 := by
    calc (2 + w + u) * (2 + w) + 2 * u
        = ((w + u) + 2) * (2 + w) + 2 * u := by
            have : 2 + w + u = (w + u) + 2 := by omega
            rw [this]
      _ = (w + u) * (2 + w) + 2 * (2 + w) + 2 * u := by rw [Nat.add_mul]
      _ = (w + u) * (2 + w) + (2 * w + 2 * u) + 4 := by omega
      _ = (w + u) * (2 + w) + (w + u) * 2 + 4 := by
            have : 2 * w + 2 * u = (w + u) * 2 := by omega
            rw [this]
      _ = (w + u) * (2 + w + 2) + 4 := by rw [← Nat.mul_add]
  omega

/-- Число симметричных атомов наблюдателя (eps = 2) на отрезке [0..100]
    равно 48 (совпадает с |U(I_tilde_4)| = (7 - 1)(7 + 1) = 48). -/
theorem observer_atoms_count_up_to_100 :
    ((List.range 101).filter (isPrimeSym sub3)).length = 48 := by
  decide

end DiscreteTime7VL_Grothendieck57
