namespace Level11_PregeometricShannonKolmogorov

open Level6_TamariK4AndPregeometricTime Level9_PregeometricInformationEntropy
open Level10_CategoricalObserverDuality

/-- Целочисленная сумма Крафта (нормировка Шеннона без вещественных чисел):
    ∑ 2^(D - d_i), где D = stackDepth t. -/
def kraftNumerator (t : AssocTree) : Nat :=
  let D := stackDepth t
  (leafDepths t).foldl (fun acc d => acc + 2 ^ (D - d)) 0

/-- Бесскобочная постфиксная программа стековой машины (алгоритмическое описание):
    false (0) = загрузить атом различия, true (1) = выполнить бинарную свёртку. -/
def rpnProgram : AssocTree → List Bool
  | .leaf => false :: []
  | .node L R => rpnProgram L ++ rpnProgram R ++ (true :: [])

/-- Информационная дивергенция (расстояние Кульбака–Лейблера в целочисленных весах)
    между двумя профилями глубин на одном уровне K_n. -/
def profileL1Divergence (t1 t2 : AssocTree) : Nat :=
  let d1 := leafDepths t1
  let d2 := leafDepths t2
  (List.zip d1 d2).foldl (fun acc (a, b) => acc + (if a ≥ b then a - b else b - a)) 0

/-- Теорема об информационной полноте и алгоритмической инъективности на K₄ и K₅:
    1) Закон сохранения Крафта–Шеннона: для всех 14 состояний K₄ и всех 42 состояний K₅
       сумма весов листьев строго равна 2^(stackDepth t) (аналог ∑ p_i = 1).
    2) Теорема Колмогорова об однозначности программы: постфиксный код rpnProgram
       имеет фиксированную длину (7 бит на K₄, 9 бит на K₅) и строго инъективен
       (все 14 программ K₄ и все 42 программы K₅ попарно различны).
    3) Максимальная информационная дивергенция между начальным прошлым и конечным
       будущим на K₄ равна 4, а на K₅ равна 6. -/
theorem pregeometric_shannon_kolmogorov_laws :
    (∀ t ∈ k4States, kraftNumerator t = 2 ^ (stackDepth t)) ∧
    (∀ t ∈ k5States, kraftNumerator t = 2 ^ (stackDepth t)) ∧
    (∀ t ∈ k4States, (rpnProgram t).length = 7) ∧
    (∀ t ∈ k5States, (rpnProgram t).length = 9) ∧
    ((k4States.map rpnProgram).eraseDups.length = 14) ∧
    ((k5States.map rpnProgram).eraseDups.length = 42) ∧
    (profileL1Divergence pastOriginK4 futureSinkK4 = 4) ∧
    (profileL1Divergence pastOriginK5 futureSinkK5 = 6) := by
  decide

end Level11_PregeometricShannonKolmogorov
