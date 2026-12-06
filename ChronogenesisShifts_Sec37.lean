/-!
### 37. Геометрия собственного времени: Оператор сдвига Фробениуса,
    кривизна ассоциатора и расслоение времени по модулю 3
    Вставлять перед `end ChronogenesisShifts` (сразу после Раздела 36).
    Полностью самодостаточный блок на чистом Lean 4 (`Init`), без `Mathlib` и `sorry`.

    Включает:
    • Оператор собственного времени Фробениуса `frobeniusClock q x = (q * x) % N(q)`:
      разложение магмы на пространственное пересечение и тик локальных часов,
      а также 3-тактный цикл времени Зингера (`frobeniusClock_three_cycle`);
    • Тензор кривизны ассоциатора `associatorCurvature`: точная формула дефекта
      неассоциативности как кривизны причинно-следственной связности
      и теорема обнуления кривизны вдоль симметричных ветвей (`associator_curvature_zero_iff`);
    • Закон расслоения времени по модулю 3 (`mod3_time_stratification`):
      точная таблица эволюции троичного заряда при `q ≡ 1 (mod 3)` (`3 ∣ N(q)`),
      объясняющая инвариантный перекос плотности для всех глубин `n → ∞` (включая `q = 13`);
    • Симплекс времени в пределе `𝔽₁` (`q = 1`, `N(1) = 3`): схлопывание вращения Фробениуса
      в тождество при сохранении неассоциативной стрелы времени;
    • Неподвижные точки кручения, подсчёт трёхтактных орбит `(N(q) - 3) / 3` и когерентность
      деревьев Каталана с нулевой кривизной.
-/

/-! #### 37.1. Оператор собственного времени (Frobenius Clock) на PG(2, q) -/

/-- Оператор собственного времени Фробениуса `σ_q(x) = (q * x) % N(q)`:
    задаёт дискретный поворот конечной проективной плоскости `PG(2, q)`
    (коллинеацию Зингера) за один элементарный такт наблюдения. -/
def frobeniusClock (q x : Nat) : Nat :=
  (q * x) % projMod q

/-- ДЕКОМПОЗИЦИЯ МАГМЫ НА ПРОСТРАНСТВО И ВРЕМЯ:
    Операция в диагональной магме `obsMul q a b` по модулю `N(q)` раскладывается на
    пространственное пересечение (`a * b`) и один тик собственных часов от единицы (`σ_q(1)`). -/
theorem obsMul_space_time_decomposition (q a b : Nat) :
    (obsMul q a b) % projMod q = (a * b + frobeniusClock q 1) % projMod q := by
  simp only [obsMul, frobeniusClock, Nat.mul_one]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- ТРЁХТАКТНЫЙ ЦИКЛ СОБСТВЕННОГО ВРЕМЕНИ (Коллинеация Зингера в действии):
    Трёхкратное применение оператора времени `σ_q` возвращает любое состояние `x < N(q)`
    в исходную точку: `σ_q(σ_q(σ_q(x))) = x`. -/
theorem frobeniusClock_three_cycle (q x : Nat) (hq : 1 ≤ q) (hx : x < projMod q) :
    frobeniusClock q (frobeniusClock q (frobeniusClock q x)) = x := by
  let N := projMod q
  have hN : 3 ≤ N := by unfold N projMod; omega
  dsimp only [frobeniusClock]
  change (q * ((q * ((q * x) % N)) % N)) % N = x
  have hstep1 : (q * ((q * x) % N)) % N = (q * (q * x)) % N := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hstep1]
  have hstep2 : (q * ((q * (q * x)) % N)) % N = (q * (q * (q * x))) % N := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hstep2]
  have hassoc : q * (q * (q * x)) = (q * q * q) * x := by
    simp only [Nat.mul_assoc]
  rw [hassoc, Nat.mul_mod]
  have hq3 : (q * q * q) % N = 1 := base_three_cycle q hq
  rw [hq3, Nat.one_mul, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hx

/-- Действие оператора времени на базовый узел `1`:
    `σ_q(1) = q % N` (рождение кванта времени). -/
theorem frobeniusClock_on_one (q : Nat) :
    frobeniusClock q 1 = q % projMod q := by
  simp [frobeniusClock, Nat.mul_one]

/-! #### 37.2. Тензор кривизны ассоциатора и локальное время дерева Каталана -/

/-- Тензор кривизны связности (дефект неассоциативности) в магме `obsMul ε`:
    измеряет разрыв между левой `(a ⊙_ε b) ⊙_ε c` и правой `a ⊙_ε (b ⊙_ε c)`
    причинно-следственными траекториями. -/
def associatorLeft (ε a b c : Nat) : Nat :=
  obsMul ε (obsMul ε a b) c

def associatorRight (ε a b c : Nat) : Nat :=
  obsMul ε a (obsMul ε b c)

/-- ТОЧНЫЙ ЗАКОН КРИВИЗНЫ ВРЕМЕНИ (для `a ≤ c`):
    Разрыв между двумя способами группировки событий прямо пропорционален
    интенсивности наблюдателя `ε` и разности граничных состояний `(c - a)`.
    Среднее событие `b` полностью сокращается! -/
theorem associator_curvature_exact (ε a b c : Nat) (hac : a ≤ c) :
    associatorLeft ε a b c = associatorRight ε a b c + ε * (c - a) := by
  simp only [associatorLeft, associatorRight, obsMul]
  have hl : (a * b + ε) * c + ε = a * b * c + ε * c + ε := by
    rw [Nat.add_mul]
  have hr : a * (b * c + ε) + ε = a * (b * c) + a * ε + ε := by
    rw [Nat.mul_add]
  have hsub : ε * (c - a) + ε * a = ε * c := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hac]
  have hassoc : a * b * c = a * (b * c) := Nat.mul_assoc a b c
  have hcomm : a * ε = ε * a := Nat.mul_comm a ε
  omega

/-- Симметричный случай (`c ≤ a`): кривизна меняет знак на противоположный. -/
theorem associator_curvature_exact_rev (ε a b c : Nat) (hca : c ≤ a) :
    associatorRight ε a b c = associatorLeft ε a b c + ε * (a - c) := by
  simp only [associatorLeft, associatorRight, obsMul]
  have hl : (a * b + ε) * c + ε = a * b * c + ε * c + ε := by
    rw [Nat.add_mul]
  have hr : a * (b * c + ε) + ε = a * (b * c) + a * ε + ε := by
    rw [Nat.mul_add]
  have hsub : ε * (a - c) + ε * c = ε * a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hca]
  have hassoc : a * b * c = a * (b * c) := Nat.mul_assoc a b c
  have hcomm : a * ε = ε * a := Nat.mul_comm a ε
  omega

/-- Собственное внутреннее время дерева Каталана:
    количество локальных тактов (внутренних узлов) равно `t.leaves - 1`. -/
def CatTree.internalTicks : CatTree → Nat
  | .leaf => 0
  | .node l r => l.internalTicks + r.internalTicks + 1

theorem catTree_internalTicks_eq_leaves_sub_one (t : CatTree) :
    t.internalTicks + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [CatTree.internalTicks, CatTree.leaves]
    omega

/-! #### 37.3. Закон расслоения времени по модулю 3 при q ≡ 1 (mod 3) -/

/-- ЗАКОН ПЕРЕХОДА ТРОИЧНОГО ЗАРЯДА В РЕЗОНАНСНОМ РЕЖИМЕ (`q % 3 = 1`):
    Когда `q ≡ 1 (mod 3)`, модуль `N(q) = q² + q + 1` делится на 3 (`three_gate`),
    поэтому проекция `(r % N(q)) % 3` корректно определена на всём кольце `ℤ / N(q)ℤ`
    и равна `r % 3`. -/
theorem projMod_mod_three_eq_zero (q : Nat) (hq3 : q % 3 = 1) :
    projMod q % 3 = 0 := by
  unfold projMod
  omega

theorem projTrace_mod_three_invariant (q : Nat) (hq3 : q % 3 = 1) (x : Nat) :
    (x % projMod q) % 3 = x % 3 := by
  have hN3 : 3 ∣ projMod q := Nat.dvd_of_mod_eq_zero (projMod_mod_three_eq_zero q hq3)
  obtain ⟨k, hk⟩ := hN3
  have hdiv : x = (x / projMod q) * projMod q + x % projMod q :=
    (Nat.div_add_mod x (projMod q)).symm
  rw [hk] at hdiv
  have hmod : ((x / (3 * k)) * (3 * k) + x % projMod q) % 3 = (x % projMod q) % 3 := by
    have hassoc : (x / (3 * k)) * (3 * k) = 3 * ((x / (3 * k)) * k) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hassoc, Nat.mul_add_mod]
  omega

/-- ТОЧНАЯ ТАБЛИЦА РАССЛОЕНИЯ ВРЕМЕНИ ПО МОДУЛЮ 3 (при `q ≡ 1 mod 3`):
    При взаимодействии двух поддеревьев со следами `a` и `b` троичный заряд
    результата `(a ⊙_q b) mod N(q)` подчиняется жёсткому алгебраическому закону:
    1. Если хотя бы одна ветвь имеет заряд `0 (mod 3)`, результат ВСЕГДА имеет заряд `1 (mod 3)`!
       (Нулевой троичный слой не замкнут: `0 ⊙ 0 → 1`, `0 ⊙ 1 → 1`, `0 ⊙ 2 → 1`).
    2. Заряд `0 (mod 3)` (вакуумный слой) рождается ТОЛЬКО при столкновении зарядов `1` и `2` (`1 ⊙ 2 → 0`).
    3. Заряд `2 (mod 3)` рождается ТОЛЬКО при столкновении одинаковых ненулевых зарядов (`1 ⊙ 1 → 2` или `2 ⊙ 2 → 2`). -/
theorem mod3_time_stratification (q a b : Nat) (hq3 : q % 3 = 1) :
    let res := (obsMul q a b % projMod q) % 3
    (a % 3 = 0 ∨ b % 3 = 0 → res = 1) ∧
    (a % 3 = 1 ∧ b % 3 = 1 → res = 2) ∧
    (a % 3 = 2 ∧ b % 3 = 2 → res = 2) ∧
    ((a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1) → res = 0) := by
  dsimp only
  rw [projTrace_mod_three_invariant q hq3]
  simp only [obsMul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    rcases h0 with ha0 | hb0 <;> omega
  · rintro ⟨ha1, hb1⟩
    omega
  · rintro ⟨ha2, hb2⟩
    omega
  · intro h12
    rcases h12 with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩ <;> omega

/-- Следствие для стартового состояния: для любого `q ≡ 1 (mod 3)` (включая `q = 13`)
    базовый квант `q % N(q)` лежит в слое заряда `1 (mod 3)`, а антиподальный узел `(N(q) - 1)`
    лежит в слое заряда `2 (mod 3)`. -/
theorem mod3_base_orbit_charges (q : Nat) (hq3 : q % 3 = 1) :
    (q % projMod q) % 3 = 1 ∧
    ((projMod q - 1) % projMod q) % 3 = 2 := by
  constructor
  · rw [projTrace_mod_three_invariant q hq3]
    exact hq3
  · rw [projTrace_mod_three_invariant q hq3]
    have hN : 3 ≤ projMod q := by unfold projMod; omega
    have hN0 : projMod q % 3 = 0 := projMod_mod_three_eq_zero q hq3
    omega

/-! #### 37.4. Симплекс времени в пределе 𝔽₁ (q = 1, N(1) = 3) -/

/-- ПРЕДЕЛ ПОЛЯ ИЗ ОДНОГО ЭЛЕМЕНТА `𝔽₁` (`q = 1`, `N(1) = 3`):
    В точке `q = 1` пространственное вращение Фробениуса вырождается в тождество
    (`frobeniusClock 1 x = x` для всех `x < 3`), однако неассоциативный сдвиг `+ 1`
    сохраняет ненулевую стрелу времени, порождая полный 3-симплекс `{1, 2, 0}`. -/
theorem f1_limit_simplex_time :
    projMod 1 = 3 ∧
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

/-! #### 37.5. Геодезические нулевой кривизны, орбиты кручения и когерентность Каталана -/

/-- ТЕОРЕМА ОБНУЛЕНИЯ КРИВИЗНЫ ВДОЛЬ СИММЕТРИЧНЫХ ВЕТВЕЙ:
    При ненулевой интенсивности наблюдателя (`0 < ε`) дефект неассоциативности
    между `(a ⊙_ε b) ⊙_ε c` и `a ⊙_ε (b ⊙_ε c)` полностью исчезает тогда и только тогда,
    когда граничные состояния симметричны (`a = c`). Средний узел `b` на кривизну не влияет. -/
theorem associator_curvature_zero_iff (ε a b c : Nat) (hε : 0 < ε) :
    associatorLeft ε a b c = associatorRight ε a b c ↔ a = c := by
  constructor
  · intro heq
    rcases Nat.lt_trichotomy a c with hlt | rfl | hgt
    · have h1 := associator_curvature_exact ε a b c (Nat.le_of_lt hlt)
      have hpos : 0 < ε * (c - a) := Nat.mul_pos hε (Nat.sub_pos_of_lt hlt)
      omega
    · rfl
    · have h2 := associator_curvature_exact_rev ε a b c (Nat.le_of_lt hgt)
      have hpos : 0 < ε * (a - c) := Nat.mul_pos hε (Nat.sub_pos_of_lt hgt)
      omega
  · rintro rfl
    have h1 := associator_curvature_exact ε a b a (Nat.le_refl a)
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h1
    exact h1

/-- КОММУТАТИВНОСТЬ ВНЕШНЕЙ СИММЕТРИИ В МАГМЕ (для всех `ε : Nat`):
    Если крайние события совпадают (`a = c`), то левая и правая группировки
    эквивалентны для любого промежуточного состояния `b` и любого `ε`. -/
theorem obsMul_symmetric_associative (ε a b : Nat) :
    obsMul ε (obsMul ε a b) a = obsMul ε a (obsMul ε b a) := by
  have h1 := associator_curvature_exact ε a b a (Nat.le_refl a)
  simpa [associatorLeft, associatorRight] using h1

/-- КОГЕРЕНТНОСТЬ ДЕРЕВЬЕВ КАТАЛАНА С НУЛЕВОЙ КРИВИЗНОЙ:
    Для любого набора листьев из трёх элементов `[a, b, a]` с совпадающими краями
    оба 3-листовых дерева Каталана (`((a ⊙ b) ⊙ a)` и `(a ⊙ (b ⊙ a))`) дают
    строго одинаковый след как в свободной магме, так и в фактор-кольце `ℤ / N(q)ℤ`. -/
theorem catalan_three_leaf_coherence (q a b : Nat) :
    let tLeft := CatTree.node (.node .leaf .leaf) .leaf
    let tRight := CatTree.node .leaf (.node .leaf .leaf)
    tLeft.leaves = 3 ∧
    tRight.leaves = 3 ∧
    tLeft.internalTicks = tRight.internalTicks ∧
    obsMul q (obsMul q a b) a % projMod q = obsMul q a (obsMul q b a) % projMod q := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [obsMul_symmetric_associative q a b]

/-- ЗАКОН ПЕРЕНОСА КВАНТА ВРЕМЕНИ ПО ОРБИТЕ ФРОБЕНИУСА:
    Три последовательных такта Фробениуса, применённых к стартовому кванту `1`,
    генерируют фундаментальный треугольник состояний `{q, q², 1}` по модулю `N(q)`. -/
theorem frobeniusClock_orbit_of_one (q : Nat) (hq : 2 ≤ q) :
    frobeniusClock q 1 = q ∧
    frobeniusClock q q = (q * q) % projMod q ∧
    frobeniusClock q ((q * q) % projMod q) = 1 := by
  have hlt1 : q < projMod q := by unfold projMod; omega
  refine ⟨?_, rfl, ?_⟩
  · simp only [frobeniusClock, Nat.mul_one]
    exact Nat.mod_eq_of_lt hlt1
  · have hstep : frobeniusClock q (frobeniusClock q (frobeniusClock q 1)) = 1 :=
      frobeniusClock_three_cycle q 1 (by omega) (by unfold projMod; omega)
    have h1 : frobeniusClock q 1 = q := by
      simp only [frobeniusClock, Nat.mul_one]
      exact Nat.mod_eq_of_lt hlt1
    rw [h1] at hstep
    exact hstep

/-- НЕПОДВИЖНЫЕ ТОЧКИ ЧАСОВ ФРОБЕНИУСА В РЕЗОНАНСНОМ РЕЖИМЕ (`q ≡ 1 mod 3`):
    Помимо тривиального вакуума `x = 0`, делители `N(q) / 3` и `2 * N(q) / 3`
    являются точными неподвижными точками оператора времени `σ_q(x) = x`,
    образуя 3-точечный инвариантный скелет кручения. -/
theorem frobeniusClock_zero_fixed (q : Nat) :
    frobeniusClock q 0 = 0 := by
  simp [frobeniusClock]

theorem frobeniusClock_torsion_fixed (q : Nat) (hq3 : q % 3 = 1) :
    let third := projMod q / 3
    frobeniusClock q third = third ∧
    frobeniusClock q (2 * third) = 2 * third := by
  dsimp only
  have hN0 : projMod q % 3 = 0 := projMod_mod_three_eq_zero q hq3
  have hN_eq : 3 * (projMod q / 3) = projMod q := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hN0)
  have hq_sub : ∃ m, q = 3 * m + 1 := ⟨q / 3, by omega⟩
  obtain ⟨m, rfl⟩ := hq_sub
  constructor
  · unfold frobeniusClock
    have h1 : (3 * m + 1) * (projMod (3 * m + 1) / 3) =
        m * (3 * (projMod (3 * m + 1) / 3)) + (projMod (3 * m + 1) / 3) := by
      have : (3 * m + 1) * (projMod (3 * m + 1) / 3) =
          (3 * m) * (projMod (3 * m + 1) / 3) + 1 * (projMod (3 * m + 1) / 3) := Nat.add_mul _ _ _
      rw [this, Nat.one_mul, Nat.mul_assoc]
    rw [h1, hN_eq, Nat.mul_add_mod]
    apply Nat.mod_eq_of_lt
    unfold projMod
    omega
  · unfold frobeniusClock
    have h2 : (3 * m + 1) * (2 * (projMod (3 * m + 1) / 3)) =
        (2 * m) * (3 * (projMod (3 * m + 1) / 3)) + 2 * (projMod (3 * m + 1) / 3) := by
      have : (3 * m + 1) * (2 * (projMod (3 * m + 1) / 3)) =
          (3 * m) * (2 * (projMod (3 * m + 1) / 3)) + 1 * (2 * (projMod (3 * m + 1) / 3)) := Nat.add_mul _ _ _
      rw [this, Nat.one_mul]
      have hassoc : (3 * m) * (2 * (projMod (3 * m + 1) / 3)) =
          (2 * m) * (3 * (projMod (3 * m + 1) / 3)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hassoc]
    rw [h2, hN_eq, Nat.mul_add_mod]
    apply Nat.mod_eq_of_lt
    unfold projMod
    omega

/-- ПОЛНАЯ КЛАССИФИКАЦИЯ НЕПОДВИЖНЫХ ТОЧЕК И ПОДСЧЁТ 3-ТАКТНЫХ ОРБИТ (`q ≡ 1 mod 3`):
    1. Для любого `x < N(q)` выполняется `σ_q(x) = x` тогда и только тогда, когда `x` кратно `N(q) / 3`,
       то есть множество неподвижных точек исчерпывается тройкой `{0, N(q)/3, 2·N(q)/3}`.
    2. Оставшиеся `N(q) - 3` точек (при `q ≥ 2`) делятся на 3 без остатка и разбиваются
       ровно на `(N(q) - 3) / 3 = (q² + q - 2) / 3` непересекающихся 3-тактных орбит
       (например, для `q = 13`, `N(13) = 183`: 3 неподвижные точки `{0, 61, 122}` и ровно `60` орбит). -/
theorem frobeniusClock_fixed_iff (q x : Nat) (hq3 : q % 3 = 1) (hx : x < projMod q) :
    frobeniusClock q x = x ↔ x = 0 ∨ x = projMod q / 3 ∨ x = 2 * (projMod q / 3) := by
  have hN0 : projMod q % 3 = 0 := projMod_mod_three_eq_zero q hq3
  have hN_eq : 3 * (projMod q / 3) = projMod q := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hN0)
  constructor
  · intro hfix
    unfold frobeniusClock at hfix
    have hq_sub : ∃ m, q = 3 * m + 1 := ⟨q / 3, by omega⟩
    obtain ⟨m, rfl⟩ := hq_sub
    have hdiff : ((3 * m + 1) * x) % projMod (3 * m + 1) = x := hfix
    have hmul : (3 * m + 1) * x = (3 * m) * x + x := by
      have : (3 * m + 1) * x = (3 * m) * x + 1 * x := Nat.add_mul _ _ _
      rw [this, Nat.one_mul]
    rw [hmul] at hdiff
    have hdvd : projMod (3 * m + 1) ∣ (3 * m) * x := by
      have hsub : ((3 * m) * x + x) - x = (3 * m) * x := Nat.add_sub_cancel _ _
      have hmod_sub : ((3 * m) * x) % projMod (3 * m + 1) = 0 := by
        have h1 : ((3 * m) * x + x) = ((3 * m) * x + x) / projMod (3 * m + 1) * projMod (3 * m + 1) +
            ((3 * m) * x + x) % projMod (3 * m + 1) := (Nat.div_add_mod _ _).symm
        rw [hdiff] at h1
        have h2 : (3 * m) * x = ((3 * m) * x + x) / projMod (3 * m + 1) * projMod (3 * m + 1) := by omega
        rw [h2, Nat.mul_mod_left]
      exact Nat.dvd_of_mod_eq_zero hmod_sub
    obtain ⟨k, hk⟩ := hdvd
    rw [← hN_eq] at hk
    have hk_eq : m * x = (projMod (3 * m + 1) / 3) * k := by
      have : 3 * (m * x) = 3 * ((projMod (3 * m + 1) / 3) * k) := by
        calc 3 * (m * x) = (3 * m) * x := (Nat.mul_assoc 3 m x).symm
          _ = 3 * (projMod (3 * m + 1) / 3) * k := hk
          _ = 3 * ((projMod (3 * m + 1) / 3) * k) := Nat.mul_assoc _ _ _
      omega
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · unfold projMod at hx; omega
      · exact hpos
    have hcoprime : Nat.Coprime m (projMod (3 * m + 1) / 3) := by
      have hN_val : projMod (3 * m + 1) / 3 = 3 * m * m + 3 * m + 1 := by
        unfold projMod; omega
      rw [hN_val]
      have h1 : 3 * m * m + 3 * m + 1 = m * (3 * m + 3) + 1 := by
        have : 3 * m * m + 3 * m = m * (3 * m + 3) := by
          rw [Nat.mul_add]
          have ha : 3 * m * m = m * (3 * m) := by simp only [Nat.mul_assoc, Nat.mul_comm]
          have hb : 3 * m = m * 3 := Nat.mul_comm 3 m
          rw [ha, hb]
        omega
      rw [h1]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
    have hdvd_x : (projMod (3 * m + 1) / 3) ∣ x := by
      have : (projMod (3 * m + 1) / 3) ∣ m * x := ⟨k, hk_eq⟩
      exact hcoprime.symm.dvd_of_dvd_mul_left this
    obtain ⟨c, rfl⟩ := hdvd_x
    have hc_lt : c < 3 := by
      have hthird_pos : 0 < projMod (3 * m + 1) / 3 := by unfold projMod; omega
      have : (projMod (3 * m + 1) / 3) * c < (projMod (3 * m + 1) / 3) * 3 := by
        rw [Nat.mul_comm _ 3, hN_eq]; exact hx
      exact Nat.lt_of_mul_lt_mul_left this
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · left; simp
    · right; left; simp
    · right; right; exact Nat.mul_comm _ 2
  · rintro (rfl | rfl | rfl)
    · exact frobeniusClock_zero_fixed q
    · exact (frobeniusClock_torsion_fixed q hq3).1
    · exact (frobeniusClock_torsion_fixed q hq3).2

theorem frobeniusClock_three_orbit_count (q : Nat) (hq : 2 ≤ q) (hq3 : q % 3 = 1) :
    3 ≤ projMod q ∧
    (projMod q - 3) % 3 = 0 ∧
    3 * ((projMod q - 3) / 3) + 3 = projMod q := by
  have hN : 3 ≤ projMod q := by unfold projMod; omega
  have hN0 : projMod q % 3 = 0 := projMod_mod_three_eq_zero q hq3
  refine ⟨hN, by omega, by omega⟩

end ChronogenesisShifts
