/-!
### 37. Геометрия собственного времени: Оператор сдвига Фробениуса,
    кривизна ассоциатора и расслоение времени по модулю 3
    Вставлять перед `end ChronogenesisShifts` (сразу после Раздела 36).
    Полностью самодостаточный блок на чистом Lean 4 (`Init`), без `Mathlib` и `sorry`.
-/

/-! #### 37.1. Оператор собственного времени (Frobenius Clock) на PG(2, q) -/

/-- Оператор собственного времени Фробениуса `σ_q(x) = (q * x) % N(q)`. -/
def frobeniusClock (q x : Nat) : Nat :=
  (q * x) % projMod q

/-- ДЕКОМПОЗИЦИЯ МАГМЫ НА ПРОСТРАНСТВО И ВРЕМЯ:
    `obsMul q a b` по модулю `N(q)` раскладывается на пространственное пересечение (`a * b`)
    и один тик собственных часов от единицы (`σ_q(1)`). -/
theorem obsMul_space_time_decomposition (q a b : Nat) :
    (obsMul q a b) % projMod q = (a * b + frobeniusClock q 1) % projMod q := by
  simp only [obsMul, frobeniusClock, Nat.mul_one]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- ТРЁХТАКТНЫЙ ЦИКЛ СОБСТВЕННОГО ВРЕМЕНИ (Коллинеация Зингера в действии):
    `σ_q(σ_q(σ_q(x))) = x` для любого `x < N(q)` при `1 ≤ q`. -/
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

theorem frobeniusClock_on_one (q : Nat) :
    frobeniusClock q 1 = q % projMod q := by
  simp [frobeniusClock, Nat.mul_one]

/-! #### 37.2. Тензор кривизны ассоциатора и локальное время дерева Каталана -/

def associatorLeft (ε a b c : Nat) : Nat :=
  obsMul ε (obsMul ε a b) c

def associatorRight (ε a b c : Nat) : Nat :=
  obsMul ε a (obsMul ε b c)

/-- ТОЧНЫЙ ЗАКОН КРИВИЗНЫ ВРЕМЕНИ (для `a ≤ c`). -/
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

/-- Собственное внутреннее время дерева Каталана (`t.leaves - 1`). -/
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

/-- ТОЧНАЯ ТАБЛИЦА РАССЛОЕНИЯ ВРЕМЕНИ ПО МОДУЛЮ 3 (при `q ≡ 1 mod 3`). -/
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

theorem mod3_base_orbit_charges (q : Nat) (hq : 1 ≤ q) (hq3 : q % 3 = 1) :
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

theorem f1_limit_simplex_time :
    projMod 1 = 3 ∧
