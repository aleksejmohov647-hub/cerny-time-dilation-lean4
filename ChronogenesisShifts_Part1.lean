set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

/-!
# Chronogenesis: Полная формализация сдвигов относительно 3 (L23–L32) — Часть 1 (Разделы 0, 10–19)
Полностью самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и внешних зависимостей.
-/

namespace ChronogenesisShifts

/-! ### 0. Базовые определения: проективный модуль N(q) и сдвиг на -1 -/

/-- Проективный модуль N(q) = q² + q + 1 = 111_q. -/
def projMod (q : Nat) : Nat := q * q + q + 1

/-- Базовое тождество сдвига -1: (q − 1) · N(q) = q³ − 1 (при q ≥ 1). -/
theorem pred_mul_projMod (q : Nat) (hq : 1 ≤ q) :
    (q - 1) * projMod q + 1 = q * q * q := by
  unfold projMod
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.succ_sub_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  omega

/-! ### 10. Закон запрета и сдвиги вычетов по модулю 3 -/

/-- Закон запрета: N(q) делится на 3 тогда и только тогда, когда q ≡ 1 (mod 3).
    Отображение сдвигов в Z/3Z: 0 ↦ 1, 1 ↦ 0 (запрет), 2 ↦ 1. -/
theorem three_gate (q : Nat) :
    projMod q % 3 = 0 ↔ q % 3 = 1 := by
  unfold projMod
  have hmod : (q * q + q + 1) % 3 = ((q % 3) * (q % 3) + (q % 3) + 1) % 3 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hmod]
  have hlt : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hlt with h | h | h <;> rw [h] <;> decide

/-- Проверенные инстансы закона запрета:
    запрещённые порядки 4, 7, 10, 13 (q ≡ 1 mod 3, N = 21, 57, 111, 183)
    против разрешённых 6, 11, 12 (q ≡ 0, 2 mod 3, N = 43, 133, 157). -/
theorem three_gate_instances :
    projMod 4 % 3 = 0 ∧ projMod 7 % 3 = 0 ∧ projMod 10 % 3 = 0 ∧ projMod 13 % 3 = 0 ∧
      projMod 6 % 3 ≠ 0 ∧ projMod 11 % 3 ≠ 0 ∧ projMod 12 % 3 ≠ 0 := by
  decide

/-! ### 11. Полный закон делителей с нуля в чистом `Init` (без `Mathlib`) -/

/-- Определение простого числа в `Init`. -/
def IsPrimeInit (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Вспомогательное: 3 % p = 0 при p ≥ 2 возможно только при p = 3. -/
theorem three_div_only (p : Nat) (hp : 2 ≤ p) (h : 3 % p = 0) : p = 3 := by
  have hle : p ≤ 3 := by
    by_contra hgt
    have hmod : 3 % p = 3 := Nat.mod_eq_of_lt (by omega)
    omega
  omega

/-- Ядро закона делителей: если p ≥ 2 и p | N(q), то q³ ≡ 1 (mod p),
    и либо p = 3, либо q ≢ 1 (mod p). -/
theorem divisor_cubic_core (p q : Nat) (hp : 2 ≤ p) (hd : projMod q % p = 0) :
    (q * q * q) % p = 1 ∧ (p = 3 ∨ q % p ≠ 1) := by
  constructor
  · rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · subst hq0
      have h1 : projMod 0 = 1 := by unfold projMod; omega
      rw [h1] at hd
      have h2 : (1 : Nat) % p = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have hdm : projMod q = p * (projMod q / p) + projMod q % p :=
        Nat.div_add_mod (projMod q) p
      rw [hd, Nat.add_zero] at hdm
      obtain ⟨s, hs⟩ : ∃ s, projMod q = p * s := ⟨projMod q / p, hdm⟩
      have hexp : q * q * q = p * ((q - 1) * s) + 1 := by
        rw [← pred_mul_projMod q hqpos, hs, Nat.mul_left_comm (q - 1) p s]
      rw [hexp, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
  · by_cases hq1 : q % p = 1
    · left
      have hdm : q = p * (q / p) + q % p := Nat.div_add_mod q p
      rw [hq1] at hdm
      obtain ⟨k, rfl⟩ : ∃ k, q = p * k + 1 := ⟨q / p, hdm⟩
      unfold projMod at hd
      have eN : (p * k + 1) * (p * k + 1) + (p * k + 1) + 1 =
          3 + (p * k * k + 3 * k) * p := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
        omega
      rw [eN, Nat.add_mul_mod_self_right] at hd
      exact three_div_only p hp hd
    · right
      exact hq1

/-- Лемма Евклида методом спуска минимального положительного множителя:
    если p простое и p ∣ a * b, то p ∣ a или p ∣ b. -/
theorem prime_dvd_mul_init (p : Nat) (hp : IsPrimeInit p) :
    ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hab
    by_cases hpa : p ∣ a
    · exact Or.inl hpa
    · by_cases ha0 : a = 0
      · subst ha0; exact Or.inl ⟨0, by simp⟩
      · have hrem_pos : 0 < a % p := by
          have : a % p ≠ 0 := fun h => hpa (Nat.dvd_of_mod_eq_zero h)
          omega
        have hrem_lt : a % p < p := Nat.mod_lt a (by omega)
        by_cases hrem1 : a % p = 1
        · right
          have hdm : a = p * (a / p) + 1 := by
            have := Nat.div_add_mod a p; omega
          have hb_eq : b = (a * b) - p * ((a / p) * b) := by
            rw [hdm]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
          rw [hb_eq]
          exact Nat.dvd_sub hab ⟨(a / p) * b, rfl⟩
        · obtain ⟨k, hk⟩ := hab
          have hr_mul : p ∣ (a % p) * b := by
            have hdm := Nat.div_add_mod a p
            have hsub : (a % p) * b = a * b - p * ((a / p) * b) := by
              have : a * b = (p * (a / p) + a % p) * b := by rw [hdm]
              simp only [Nat.add_mul, Nat.mul_assoc] at this
              omega
            rw [hsub]
            exact Nat.dvd_sub ⟨k, hk⟩ ⟨(a / p) * b, rfl⟩
          have hr_not_dvd : ¬ p ∣ (a % p) := by
            intro hdvd
            have := Nat.le_of_dvd hrem_pos hdvd
            omega
          have h1 : p ∣ (a % p) ∨ p ∣ b := ih (a % p) (by omega) b hr_mul
          rcases h1 with hbad | hok
          · exact False.elim (hr_not_dvd hbad)
          · exact Or.inr hok

/-- Делимость на простое взаимно простого сомножителя в произведении. -/
theorem prime_dvd_of_dvd_mul_left (p a b : Nat) (hp : IsPrimeInit p)
    (hpa : ¬ p ∣ a) (hab : p ∣ a * b) : p ∣ b := by
  rcases prime_dvd_mul_init p hp a b hab with h1 | h2
  · exact False.elim (hpa h1)
  · exact h2

/-- Возведение в натуральную степень. -/
def npow : Nat → Nat → Nat
  | _, 0 => 1
  | a, n + 1 => npow a n * a

theorem npow_one (a : Nat) : npow a 1 = a := by simp [npow]

theorem npow_add (a m n : Nat) : npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero => simp [npow]
  | succ n ih => simp [npow, Nat.add_succ, ih, Nat.mul_assoc]

theorem npow_mul (a m n : Nat) : npow a (m * n) = npow (npow a m) n := by
  induction n with
  | zero => simp [npow]
  | succ n ih => simp [npow, Nat.mul_succ, npow_add, ih]

/-- Биномиальный коэффициент `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : choose n (n + 1) = 0 := by
      induction n with
      | zero => rfl
      | succ m ih => simp [choose, ih]
    simp [choose, choose_self n, hgt]

theorem choose_gt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h1 : choose n k = 0 := choose_gt (by omega)
    have h2 : choose n (k + 1) = 0 := choose_gt (by omega)
    simp [choose, h1, h2]

/-- Тождество k · C(n, k) = n · C(n − 1, k − 1) для k ≥ 1, n ≥ 1. -/
theorem mul_choose_eq : ∀ n k : Nat, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    simp only [choose]
    have hc : choose n 0 = 1 := rfl
    have hc1 : choose (n + 1) 0 = 1 := rfl
    have ih := mul_choose_eq n 0
    simp only [hc, hc1] at ih ⊢
    omega
  | n + 1, k + 1 => by
    have ih1 := mul_choose_eq n k
    have ih2 := mul_choose_eq n (k + 1)
    simp only [choose]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ih1 ih2 ⊢
    omega

/-- Для простого p и 1 ≤ k < p биномиальный коэффициент C(p, k) делится на p. -/
theorem prime_dvd_choose (p k : Nat) (hp : IsPrimeInit p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ choose p k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have heq := mul_choose_eq m j
  have hdvd : (m + 1) ∣ (j + 1) * choose (m + 1) (j + 1) :=
    ⟨choose m j, heq⟩
  have hnot : ¬ (m + 1) ∣ (j + 1) := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  exact prime_dvd_of_dvd_mul_left (m + 1) (j + 1) (choose (m + 1) (j + 1)) hp hnot hdvd

/-- Сумма биномиального разложения `(a + 1)^n = ∑_{k=0}^n C(n, k) a^k`. -/
def binomSum (a n : Nat) : Nat → Nat
  | 0 => choose n 0 * npow a 0
  | k + 1 => binomSum a n k + choose n (k + 1) * npow a (k + 1)

theorem binomSum_succ_row (a n : Nat) : ∀ k : Nat,
    binomSum a (n + 1) k + choose n k * npow a (k + 1) =
    binomSum a n k * (a + 1) := by
  intro k
  induction k with
  | zero =>
    simp [binomSum, choose, npow, Nat.mul_add, Nat.add_mul]
    omega
  | succ k ih =>
    simp only [binomSum, choose]
    simp only [Nat.add_mul, Nat.mul_add] at ih ⊢
    have hpow : npow a (k + 2) = npow a (k + 1) * a := rfl
    rw [hpow]
    have hcomm : choose n (k + 1) * (npow a (k + 1) * a) =
        choose n (k + 1) * npow a (k + 1) * a := by
      rw [Nat.mul_assoc]
    rw [hcomm]
    omega

/-- Бином Ньютона для `(a + 1)^n`. -/
theorem add_one_npow (a : Nat) : ∀ n : Nat,
    npow (a + 1) n = binomSum a n n := by
  intro n
  induction n with
  | zero => simp [npow, binomSum, choose]
  | succ n ih =>
    have h1 : npow (a + 1) (n + 1) = npow (a + 1) n * (a + 1) := rfl
    rw [h1, ih]
    have hrow := binomSum_succ_row a n n
    have hzero : choose n (n + 1) = 0 := choose_gt (by omega)
    simp only [binomSum, hzero, Nat.zero_mul, Nat.add_zero] at hrow ⊢
    omega

/-- Все промежуточные слагаемые биномиальной суммы (для 1 ≤ k ≤ n − 1) делятся на простое p. -/
theorem prime_dvd_mid_binomSum (a p : Nat) (hp : IsPrimeInit p) : ∀ k : Nat,
    k < p → p ∣ (binomSum a p k - 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [binomSum, choose, npow]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hch : p ∣ choose p (k + 1) := prime_dvd_choose p (k + 1) hp (by omega) hk
    have hterm : p ∣ choose p (k + 1) * npow a (k + 1) :=
      Nat.dvd_mul_of_dvd_left hch _
    have hge1 : 1 ≤ binomSum a p k := by
      clear ih ih' hch hterm hk
      induction k with
      | zero => simp [binomSum, choose, npow]
      | succ j ihj => simp [binomSum]; omega
    have heq : binomSum a p (k + 1) - 1 =
        (binomSum a p k - 1) + choose p (k + 1) * npow a (k + 1) := by
      simp only [binomSum]; omega
    rw [heq]
    exact Nat.dvd_add ih' hterm

/-- Биномиальный сдвиг Фробениуса: для простого p выполнено p ∣ ((a + 1)^p − (a^p + 1)). -/
theorem frobenius_step_init (a p : Nat) (hp : IsPrimeInit p) :
    p ∣ (npow (a + 1) p - (npow a p + 1)) := by
  have hp2 := hp.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [add_one_npow a (m + 1)]
  simp only [binomSum, choose_self, Nat.one_mul]
  have hmid := prime_dvd_mid_binomSum a (m + 1) hp m (by omega)
  have hge1 : 1 ≤ binomSum a (m + 1) m := by
    clear hmid
    induction m with
    | zero => simp [binomSum, choose, npow]
    | succ j ihj => simp [binomSum]; omega
  have heq : binomSum a (m + 1) m + npow a (m + 1) - (npow a (m + 1) + 1) =
      binomSum a (m + 1) m - 1 := by omega
  rw [heq]
  exact hmid

/-- Малая теорема Ферма в `Init`: для любого простого p и любого a выполнено p ∣ (a^p − a). -/
theorem fermat_little_init (p : Nat) (hp : IsPrimeInit p) :
    ∀ a : Nat, p ∣ (npow a p - a) := by
  intro a
  induction a with
  | zero =>
    have hp2 := hp.1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    simp [npow]
  | succ a ih =>
    have hstep := frobenius_step_init a p hp
    have hsum := Nat.dvd_add ih hstep
    have hge_a : a ≤ npow a p := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · omega
      · clear ih hstep hsum
        have hp1 : 1 ≤ p := by have := hp.1; omega
        induction p, hp1 using Nat.le_induction with
        | base => simp [npow]
        | succ k hk ihk =>
          simp only [npow]
          calc a ≤ npow a k * 1 := by omega
            _ ≤ npow a k * a := Nat.mul_le_mul_left _ ha
    have hge_step : npow a p + 1 ≤ npow (a + 1) p := by
      have hp2 := hp.1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [add_one_npow a (m + 1)]
      simp only [binomSum, choose_self, Nat.one_mul]
      have hge1 : 1 ≤ binomSum a (m + 1) m := by
        clear ih hstep hsum hge_a
        induction m with
        | zero => simp [binomSum, choose, npow]
        | succ j ihj => simp [binomSum]; omega
      omega
    have heq : (npow a p - a) + (npow (a + 1) p - (npow a p + 1)) =
        npow (a + 1) p - (a + 1) := by omega
    rw [heq] at hsum
    exact hsum

/-- Сокращённая малая теорема Ферма: если p простое и ¬(p ∣ q), то q^(p − 1) ≡ 1 (mod p). -/
theorem fermat_coprime_init (p q : Nat) (hp : IsPrimeInit p) (hndvd : ¬ p ∣ q) :
    npow q (p - 1) % p = 1 := by
  have hp2 := hp.1
  have hflt := fermat_little_init p hp q
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  simp only [Nat.succ_sub_one]
  have hpow : npow q (m + 1) = q * npow q m := by
    simp only [npow, Nat.mul_comm]
  have hge : q ≤ q * npow q m := by
    have hpos : 1 ≤ npow q m := by
      have hq1 : 1 ≤ q := by
        by_contra h0; exact hndvd ⟨0, by omega⟩
      induction m with
      | zero => simp [npow]
      | succ k ihk => simp [npow]; calc 1 = 1 * 1 := rfl
                                    _ ≤ npow q k * q := Nat.mul_le_mul ihk hq1
    calc q = q * 1 := (Nat.mul_one q).symm
      _ ≤ q * npow q m := Nat.mul_le_mul_left q hpos
  have hfac : npow q (m + 1) - q = q * (npow q m - 1) := by
    rw [hpow, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfac] at hflt
  have hdvd1 : (m + 1) ∣ (npow q m - 1) :=
    prime_dvd_of_dvd_mul_left (m + 1) q (npow q m - 1) hp hndvd hflt
  obtain ⟨c, hc⟩ := hdvd1
  have hpos1 : 1 ≤ npow q m := by
    have hq1 : 1 ≤ q := by by_contra h0; exact hndvd ⟨0, by omega⟩
    induction m with
    | zero => simp [npow]
    | succ k ihk => simp [npow]; calc 1 = 1 * 1 := rfl
                                  _ ≤ npow q k * q := Nat.mul_le_mul ihk hq1
  have heq : npow q m = (m + 1) * c + 1 := by omega
  rw [heq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hp2

/-- ПОЛНЫЙ ЗАКОН ДЕЛИТЕЛЕЙ (в чистом `Init`, без `Mathlib`):
    Если p простое, p ≠ 3 и p | N(q), то 3 | (p − 1), т.е. p ≡ 1 (mod 3). -/
theorem prime_divisor_mod_three_eq_one (p q : Nat) (hp : IsPrimeInit p)
    (hp3 : p ≠ 3) (hd : projMod q % p = 0) :
    p % 3 = 1 := by
  have hp2 := hp.1
  have hcore := divisor_cubic_core p q hp2 hd
  have hq3 : (q * q * q) % p = 1 := hcore.1
  have hq_not_1 : q % p ≠ 1 := by
    rcases hcore.2 with rfl | h
    · exact False.elim (hp3 rfl)
    · exact h
  have hndvd : ¬ p ∣ q := by
    intro hq0
    have hm0 : q % p = 0 := Nat.mod_eq_zero_of_dvd hq0
    have h0 : (q * q * q) % p = 0 := by
      simp [Nat.mul_mod, hm0]
    omega
  have hflt : npow q (p - 1) % p = 1 := fermat_coprime_init p q hp hndvd
  have hrem : (p - 1) % 3 = 0 ∨ (p - 1) % 3 = 1 ∨ (p - 1) % 3 = 2 := by omega
  have hq3_pow : npow q 3 % p = 1 := by
    have : npow q 3 = q * q * q := by simp [npow]
    rw [this]; exact hq3
  have hpow3k : ∀ k : Nat, npow q (3 * k) % p = 1 := by
    intro k
    induction k with
    | zero => simp [npow]; exact Nat.mod_eq_of_lt hp2
    | succ k ihk =>
      have : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [this, npow_add, Nat.mul_mod, ihk, hq3_pow, Nat.one_mul]
      exact Nat.mod_eq_of_lt hp2
  rcases hrem with hr0 | hr1 | hr2
  · omega
  · have hdm : p - 1 = 3 * ((p - 1) / 3) + 1 := by
      have := Nat.div_add_mod (p - 1) 3; omega
    rw [hdm, npow_add, npow_one, Nat.mul_mod, hpow3k _, Nat.one_mul,
        Nat.mod_mod] at hflt
    exact False.elim (hq_not_1 hflt)
  · have hdm : p - 1 = 3 * ((p - 1) / 3) + 2 := by
      have := Nat.div_add_mod (p - 1) 3; omega
    rw [hdm, npow_add, Nat.mul_mod, hpow3k _, Nat.one_mul, Nat.mod_mod] at hflt
    have hq2 : (q * q) % p = 1 := by
      have : npow q 2 = q * q := by simp [npow, Nat.mul_one]
      rw [← this]; exact hflt
    have hq1_bad : q % p = 1 := by
      have h1 : (q * q * q) % p = ((q * q) % p * (q % p)) % p := by
        simp [Nat.mul_mod]
      rw [hq3, hq2, Nat.one_mul, Nat.mod_mod] at h1
      exact h1.symm
    exact False.elim (hq_not_1 hq1_bad)

/-! ### 12. Сдвиги аддитивного моста от опоры q₀ = 4 и переход Z₁₅₇ → Z₁₈₃ -/

theorem bridge_shift_three_gate (q1 q2 : Nat) (hq1 : 4 ≤ q1) (hq2 : 4 ≤ q2)
    (hbridge : (q1 - 4) * (q2 - 4) = 12) :
    ((projMod q1 % 3 = 0 ∧ projMod q2 % 3 ≠ 0) ∨
     (projMod q1 % 3 ≠ 0 ∧ projMod q2 % 3 = 0)) ∧
    projMod (q1 + q2 - 4) % 3 ≠ 0 := by
  have hu : q1 - 4 ≤ 12 := by
    have hpos : 1 ≤ q2 - 4 := by
      by_contra h0
      have : q2 - 4 = 0 := by omega
      rw [this, Nat.mul_zero] at hbridge
      omega
    calc q1 - 4 = (q1 - 4) * 1 := (Nat.mul_one _).symm
      _ ≤ (q1 - 4) * (q2 - 4) := Nat.mul_le_mul_left _ hpos
      _ = 12 := hbridge
  have hcases : (q1 - 4 = 1 ∧ q2 - 4 = 12) ∨ (q1 - 4 = 2 ∧ q2 - 4 = 6) ∨
                (q1 - 4 = 3 ∧ q2 - 4 = 4) ∨ (q1 - 4 = 4 ∧ q2 - 4 = 3) ∨
                (q1 - 4 = 6 ∧ q2 - 4 = 2) ∨ (q1 - 4 = 12 ∧ q2 - 4 = 1) := by
    have : q1 - 4 = 0 ∨ q1 - 4 = 1 ∨ q1 - 4 = 2 ∨ q1 - 4 = 3 ∨ q1 - 4 = 4 ∨
           q1 - 4 = 5 ∨ q1 - 4 = 6 ∨ q1 - 4 = 7 ∨ q1 - 4 = 8 ∨ q1 - 4 = 9 ∨
           q1 - 4 = 10 ∨ q1 - 4 = 11 ∨ q1 - 4 = 12 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at hbridge <;> omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    have hq1_val : q1 = (q1 - 4) + 4 := by omega <;>
    have hq2_val : q2 = (q2 - 4) + 4 := by omega <;>
    rw [hq1_val, hq2_val, h1, h2] <;>
    decide

theorem shift_12_to_13_gate :
    projMod 12 = 157 ∧ projMod 13 = 183 ∧
    projMod 13 = projMod 12 + 26 ∧
    projMod 12 % 3 ≠ 0 ∧ projMod 13 % 3 = 0 := by
  decide

/-! ### 13. Сдвиг базы ±1 и удвоение периода Миди (3 такта → 6 тактов) -/

theorem base_three_cycle (q : Nat) (hq : 1 ≤ q) :
    (q * q * q) % projMod q = 1 := by
  have h1 : 1 < projMod q := by unfold projMod; omega
  have hexp : q * q * q = (q - 1) * projMod q + 1 := by
    rw [← pred_mul_projMod q hq]
  rw [hexp, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt h1

theorem succ_cube_plus_one (q : Nat) :
    (q + 1) * (q + 1) * (q + 1) + 1 = (q + 2) * projMod q := by
  unfold projMod
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  omega

theorem midy_half_period (q : Nat) (hq : 1 ≤ q) :
    ((q + 1) * (q + 1) * (q + 1)) % projMod q = projMod q - 1 := by
  have hN : 3 ≤ projMod q := by unfold projMod; omega
  have hrel : (q + 1) * (q + 1) * (q + 1) = (q + 1) * projMod q + (projMod q - 1) := by
    have h1 := succ_cube_plus_one q
    have h2 : (q + 2) * projMod q = (q + 1) * projMod q + projMod q := by
      simp only [Nat.add_mul, Nat.one_mul]
    omega
  rw [hrel, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem midy_full_period (q : Nat) (hq : 1 ≤ q) :
    (((q + 1) * (q + 1) * (q + 1)) * ((q + 1) * (q + 1) * (q + 1))) % projMod q = 1 := by
  have hN : 3 ≤ projMod q := by unfold projMod; omega
  have hhalf := midy_half_period q hq
  rw [Nat.mul_mod, hhalf]
  have hsq : (projMod q - 1) * (projMod q - 1) = (projMod q - 2) * projMod q + 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : projMod q ≠ 0) with ⟨m, hm⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    rw [hm]
    simp only [Nat.succ_sub_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [hsq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-! ### 14. Классификация деревьев Каталана для n = 3 (2) и n = 4 (1 + 4 = 5) -/

def obsMul (eps a b : Nat) : Nat := a * b + eps

def catalan : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 14
  | 5 => 42
  | _ => 132

theorem degree3_catalan_invariant (eps x : Nat) :
    obsMul eps (obsMul eps x x) x = obsMul eps x (obsMul eps x x) ∧
    obsMul eps (obsMul eps x x) x = x * x * x + eps * x + eps := by
  unfold obsMul
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  constructor <;> omega

theorem degree4_all_five_catalan_trees (eps x : Nat) :
    let T_bal := obsMul eps (obsMul eps x x) (obsMul eps x x)
    let T_LL  := obsMul eps (obsMul eps (obsMul eps x x) x) x
    let T_LR  := obsMul eps (obsMul eps x (obsMul eps x x)) x
    let T_RL  := obsMul eps x (obsMul eps (obsMul eps x x) x)
    let T_RR  := obsMul eps x (obsMul eps x (obsMul eps x x))
    T_bal = x * x * x * x + 2 * eps * x * x + eps * eps + eps ∧
    T_LL  = x * x * x * x + eps * x * x + eps * x + eps ∧
    T_LR  = T_LL ∧
    T_RL  = T_LL ∧
    T_RR  = T_LL := by
  dsimp only
  unfold obsMul
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem degree4_splitting_gap (x : Nat) (hx : 2 ≤ x) :
    let T_bal := obsMul 2 (obsMul 2 x x) (obsMul 2 x x)
    let T_LL  := obsMul 2 (obsMul 2 (obsMul 2 x x) x) x
    T_bal < T_LL ∧ T_LL - T_bal + 4 = 2 * x * (x * x - 1) := by
  dsimp only
  unfold obsMul
  have h1 : x = (x - 2) + 2 := by omega
  rw [h1]
  generalize x - 2 = k
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  constructor <;> omega

/-! ### 15. Полная классификация всех C₄ = 14 деревьев Каталана для n = 5 (2 + 4 + 8) -/

theorem degree5_all_fourteen_catalan_trees (eps x : Nat) :
    let t1  := obsMul eps (obsMul eps x x) x
    let t2  := obsMul eps x (obsMul eps x x)
    let b   := obsMul eps (obsMul eps x x) (obsMul eps x x)
    let l4  := obsMul eps t1 x
    let lr4 := obsMul eps t2 x
    let rl4 := obsMul eps x t1
    let r4  := obsMul eps x t2
    let E_sym := x * x * x * x * x + 2 * eps * x * x * x + (eps * eps + eps) * x + eps
    let E_mid := x * x * x * x * x + eps * x * x * x + 2 * eps * x * x + eps * x + eps * eps + eps
    let E_lin := x * x * x * x * x + eps * x * x * x + eps * x * x + eps * x + eps
    (obsMul eps b x = E_sym ∧ obsMul eps x b = E_sym) ∧
    (obsMul eps t1 (obsMul eps x x) = E_mid ∧ obsMul eps t2 (obsMul eps x x) = E_mid ∧
     obsMul eps (obsMul eps x x) t1 = E_mid ∧ obsMul eps (obsMul eps x x) t2 = E_mid) ∧
    (obsMul eps l4 x = E_lin ∧ obsMul eps lr4 x = E_lin ∧
     obsMul eps rl4 x = E_lin ∧ obsMul eps r4 x = E_lin ∧
     obsMul eps x l4 = E_lin ∧ obsMul eps x lr4 = E_lin ∧
     obsMul eps x rl4 = E_lin ∧ obsMul eps x r4 = E_lin) := by
  dsimp only
  unfold obsMul
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega

/-! ### 16. Уровень L28+: полная классификация всех C₅ = 42 деревьев Каталана (n = 6) -/

inductive CatTree : Type
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

def CatTree.eval (eps x : Nat) : CatTree → Nat
  | .leaf => x
  | .node l r => obsMul eps (l.eval eps x) (r.eval eps x)

def CatTree.leaves : CatTree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

def allCatTrees : Nat → List CatTree
  | 0 => [.leaf]
  | k + 1 =>
    (List.range (k + 1)).flatMap fun i =>
      (allCatTrees i).flatMap fun l =>
        (allCatTrees (k - i)).map fun r =>
          CatTree.node l r

theorem degree6_catalan_42_count_and_leaves :
    (allCatTrees 0).length = 1 ∧
    (allCatTrees 1).length = 1 ∧
    (allCatTrees 2).length = 2 ∧
    (allCatTrees 3).length = 5 ∧
    (allCatTrees 4).length = 14 ∧
    (allCatTrees 5).length = 42 ∧
    (allCatTrees 5).all (fun t => t.leaves == 6) = true := by
  decide

theorem degree6_catalan_42_canonical_spectrum :
    let vals := (allCatTrees 5).map (fun t => t.eval 2 3)
    vals.count 1173 = 4 ∧
    vals.count 1227 = 8 ∧
    vals.count 1263 = 2 ∧
    vals.count 1287 = 4 ∧
    vals.count 1365 = 8 ∧
    vals.count 1515 = 16 ∧
    4 + 8 + 2 + 4 + 8 + 16 = 42 := by
  decide

def poly6Form (eps x : Nat) : Fin 7 → Nat
  | ⟨0, _⟩ => x * x * x * x * x * x + 2 * eps * x * x * x * x + eps * x * x * x +
              (eps * eps + eps) * x * x + eps * eps * x + 2 * eps
  | ⟨1, _⟩ => x * x * x * x * x * x + eps * x * x * x * x + 2 * eps * x * x * x +
              (eps * eps + eps) * x * x + eps * x + eps * eps + eps
  | ⟨2, _⟩ => x * x * x * x * x * x + 3 * eps * x * x * x * x +
              (3 * eps * eps + eps) * x * x + eps * eps * eps + eps * eps + eps
  | ⟨3, _⟩ => x * x * x * x * x * x + 2 * eps * x * x * x * x +
              (eps * eps + 2 * eps) * x * x + eps * x + eps * eps + eps
  | ⟨4, _⟩ => x * x * x * x * x * x + eps * x * x * x * x + eps * x * x * x +
              2 * eps * x * x + eps * x + eps * eps + eps
  | ⟨5, _⟩ => x * x * x * x * x * x + 2 * eps * x * x * x * x +
              (eps * eps + eps) * x * x + eps * x + eps
  | ⟨6, _⟩ => x * x * x * x * x * x + eps * x * x * x * x + eps * x * x * x +
              eps * x * x + eps * x + eps

def catalan42Classification : List (CatTree × Fin 7) :=
  let t0 := CatTree.leaf
  let t1 := CatTree.node t0 t0
  let t2L := CatTree.node t1 t0
  let t2R := CatTree.node t0 t1
  let t3B := CatTree.node t1 t1
  let t3LL := CatTree.node t2L t0
  let t3LR := CatTree.node t2R t0
  let t3RL := CatTree.node t0 t2L
  let t3RR := CatTree.node t0 t2R
  [ (CatTree.node t2L t2L, ⟨0, by decide⟩),
    (CatTree.node t2L t2R, ⟨0, by decide⟩),
    (CatTree.node t2R t2L, ⟨0, by decide⟩),
    (CatTree.node t2R t2R, ⟨0, by decide⟩),
    (CatTree.node t3LL t1, ⟨1, by decide⟩),
    (CatTree.node t3LR t1, ⟨1, by decide⟩),
    (CatTree.node t3RL t1, ⟨1, by decide⟩),
    (CatTree.node t3RR t1, ⟨1, by decide⟩),
    (CatTree.node t1 t3LL, ⟨1, by decide⟩),
    (CatTree.node t1 t3LR, ⟨1, by decide⟩),
    (CatTree.node t1 t3RL, ⟨1, by decide⟩),
    (CatTree.node t1 t3RR, ⟨1, by decide⟩),
    (CatTree.node t3B t1, ⟨2, by decide⟩),
    (CatTree.node t1 t3B, ⟨2, by decide⟩),
    (CatTree.node (CatTree.node t3B t0) t0, ⟨3, by decide⟩),
    (CatTree.node (CatTree.node t0 t3B) t0, ⟨3, by decide⟩),
    (CatTree.node t0 (CatTree.node t3B t0), ⟨3, by decide⟩),
    (CatTree.node t0 (CatTree.node t0 t3B), ⟨3, by decide⟩),
    (CatTree.node (CatTree.node t2L t1) t0, ⟨4, by decide⟩),
    (CatTree.node (CatTree.node t2R t1) t0, ⟨4, by decide⟩),
    (CatTree.node (CatTree.node t1 t2L) t0, ⟨4, by decide⟩),
    (CatTree.node (CatTree.node t1 t2R) t0, ⟨4, by decide⟩),
    (CatTree.node t0 (CatTree.node t2L t1), ⟨4, by decide⟩),
    (CatTree.node t0 (CatTree.node t2R t1), ⟨4, by decide⟩),
    (CatTree.node t0 (CatTree.node t1 t2L), ⟨4, by decide⟩),
    (CatTree.node t0 (CatTree.node t1 t2R), ⟨4, by decide⟩),
    (CatTree.node (CatTree.node t0 t3LL) t0, ⟨5, by decide⟩),
    (CatTree.node (CatTree.node t0 t3LR) t0, ⟨5, by decide⟩),
    (CatTree.node (CatTree.node t0 t3RL) t0, ⟨5, by decide⟩),
    (CatTree.node (CatTree.node t0 t3RR) t0, ⟨5, by decide⟩),
    (CatTree.node t0 (CatTree.node t3LL t0), ⟨5, by decide⟩),
    (CatTree.node t0 (CatTree.node t3LR t0), ⟨5, by decide⟩),
    (CatTree.node t0 (CatTree.node t3RL t0), ⟨5, by decide⟩),
    (CatTree.node t0 (CatTree.node t3RR t0), ⟨5, by decide⟩),
    (CatTree.node (CatTree.node t3LL t0) t0, ⟨6, by decide⟩),
    (CatTree.node (CatTree.node t3LR t0) t0, ⟨6, by decide⟩),
    (CatTree.node (CatTree.node t3RL t0) t0, ⟨6, by decide⟩),
    (CatTree.node (CatTree.node t3RR t0) t0, ⟨6, by decide⟩),
    (CatTree.node t0 (CatTree.node t0 t3LL), ⟨6, by decide⟩),
    (CatTree.node t0 (CatTree.node t0 t3LR), ⟨6, by decide⟩),
    (CatTree.node t0 (CatTree.node t0 t3RL), ⟨6, by decide⟩),
    (CatTree.node t0 (CatTree.node t0 t3RR), ⟨6, by decide⟩) ]

theorem catalan42Classification_complete :
    catalan42Classification.length = 42 ∧
    (catalan42Classification.map Prod.fst).Nodup ∧
    (catalan42Classification.map Prod.fst).all (fun t => (allCatTrees 5).contains t) = true ∧
    (catalan42Classification.map Prod.snd).count ⟨0, by decide⟩ = 4 ∧
    (catalan42Classification.map Prod.snd).count ⟨1, by decide⟩ = 8 ∧
    (catalan42Classification.map Prod.snd).count ⟨2, by decide⟩ = 2 ∧
    (catalan42Classification.map Prod.snd).count ⟨3, by decide⟩ = 4 ∧
    (catalan42Classification.map Prod.snd).count ⟨4, by decide⟩ = 8 ∧
    (catalan42Classification.map Prod.snd).count ⟨5, by decide⟩ = 8 ∧
    (catalan42Classification.map Prod.snd).count ⟨6, by decide⟩ = 8 := by
  decide

theorem degree6_catalan_42_universal_exact (eps x : Nat) :
    ∀ pair ∈ catalan42Classification,
      pair.1.eval eps x = poly6Form eps x pair.2 := by
  intro pair hmem
  simp only [catalan42Classification, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  · dsimp only [CatTree.eval, obsMul, poly6Form]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    omega

theorem degree6_catalan_42_universal_all (eps x : Nat) :
    ∀ t ∈ allCatTrees 5, ∃ idx : Fin 7, t.eval eps x = poly6Form eps x idx := by
  intro t ht
  have hall : (allCatTrees 5).all
      (fun u => (catalan42Classification.map Prod.fst).contains u) = true := by
    decide
  rw [List.all_eq_true] at hall
  have hcont := hall t ht
  rw [List.contains_iff_mem, List.mem_map] at hcont
  obtain ⟨pair, hmem, rfl⟩ := hcont
  exact ⟨pair.2, degree6_catalan_42_universal_exact eps x pair hmem⟩

/-! ### 17. Фундамент ниже Пеано: Аксиоматика базового различения (Законы Формы) -/

inductive Form : Type
  | void : Form
  | mark : Form → Form
  | juxt : Form → Form → Form
  deriving DecidableEq, Repr

inductive FormEq : Form → Form → Prop
  | refl (f : Form) : FormEq f f
  | calling : FormEq (.juxt (.mark .void) (.mark .void)) (.mark .void)
  | crossing : FormEq (.mark (.mark .void)) .void
  | symm {f g : Form} : FormEq f g → FormEq g f
  | trans {f g h : Form} : FormEq f g → FormEq g h → FormEq f h

def Form.observe : Form → Bool
  | .void => false
  | .mark f => !f.observe
  | .juxt f g => f.observe || g.observe

theorem formEq_sound (f g : Form) (h : FormEq f g) : f.observe = g.observe := by
  induction h with
  | refl _ => rfl
  | calling => rfl
  | crossing => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def Form.toPeano : Form → Nat
  | .void => 0
  | .mark f => f.toPeano + 1
  | .juxt f g => f.toPeano + g.toPeano

/-! ### 18. Полный двусторонний изоморфизм: Пути Дика ↔ Деревья Каталана -/

inductive Step : Type
  | up   : Step
  | down : Step
  deriving DecidableEq, Repr

def isDyckAux : Nat → List Step → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | bal, .up :: rest => isDyckAux (bal + 1) rest
  | 0, .down :: _ => false
  | bal + 1, .down :: rest => isDyckAux bal rest

def isDyck (s : List Step) : Bool := isDyckAux 0 s

def CatTree.toDyck : CatTree → List Step
  | .leaf => []
  | .node l r => [.up] ++ l.toDyck ++ [.down] ++ r.toDyck

theorem dyckAux_toDyck (t : CatTree) : ∀ (bal : Nat) (rest : List Step),
    isDyckAux bal (t.toDyck ++ rest) = isDyckAux bal rest := by
  induction t with
  | leaf => intro _ _; rfl
  | node l r ihl ihr =>
    intro bal rest
    simp only [CatTree.toDyck, List.append_assoc, List.cons_append, List.nil_append, isDyckAux]
    rw [ihl (bal + 1) (.down :: (r.toDyck ++ rest))]
    simp only [isDyckAux]
    rw [ihr bal rest]

theorem catTree_is_dyck (t : CatTree) : isDyck t.toDyck = true := by
  unfold isDyck
  have h := dyckAux_toDyck t 0 []
  simp only [List.append_nil] at h
  rw [h]; rfl

def parseBlock : Nat → List Step → Option (CatTree × List Step)
  | 0, _ => none
  | _ + 1, [] => some (.leaf, [])
  | _ + 1, .down :: rest => some (.leaf, .down :: rest)
  | fuel + 1, .up :: rest =>
    match parseBlock fuel rest with
    | some (l, .down :: rest2) =>
      match parseBlock fuel rest2 with
      | some (r, rest3) => some (.node l r, rest3)
      | none => none
    | _ => none

def parseDyckExact (s : List Step) : Option CatTree :=
  match parseBlock (s.length + 1) s with
  | some (t, []) => some t
  | _ => none

theorem parseBlock_toDyck (t : CatTree) :
    ∀ (fuel : Nat) (rest : List Step),
      t.toDyck.length < fuel →
      (∀ r2, rest ≠ .up :: r2) →
      parseBlock fuel (t.toDyck ++ rest) = some (t, rest) := by
  induction t with
  | leaf =>
    intro fuel rest hfuel hrest
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    cases rest with
    | nil => rfl
    | cons hd tl =>
      cases hd with
      | up => exact False.elim (hrest tl rfl)
      | down => rfl
  | node l r ihl ihr =>
    intro fuel rest hfuel hrest
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp only [CatTree.toDyck, List.append_assoc, List.cons_append, List.nil_append,
               List.length_append, List.length_cons, List.length_nil] at hfuel ⊢
    simp only [parseBlock]
    have hl := ihl f (.down :: (r.toDyck ++ rest)) (by omega) (fun r2 h => by cases h)
    rw [hl]
    simp only []
    have hr := ihr f rest (by omega) hrest
    rw [hr]

theorem parseDyckExact_toDyck (t : CatTree) :
    parseDyckExact t.toDyck = some t := by
  unfold parseDyckExact
  have h := parseBlock_toDyck t (t.toDyck.length + 1) [] (by omega) (fun r2 h => by cases h)
  simp only [List.append_nil] at h
  rw [h]

theorem isDyckAux_split_first_return :
    ∀ (s : List Step) (bal : Nat),
      isDyckAux (bal + 1) s = true →
      ∃ (l r : List Step),
        s = l ++ [.down] ++ r ∧
        isDyckAux 0 l = true ∧
        isDyckAux bal r = true := by
  intro s
  induction s with
  | nil => intro bal h; simp [isDyckAux] at h
  | cons hd tl ih =>
    intro bal h
    cases hd with
    | up =>
      simp only [isDyckAux] at h
      obtain ⟨l1, r1, heq1, hl1, hr1⟩ := ih (bal + 1) h
      obtain ⟨l2, r2, heq2, hl2, hr2⟩ := ih bal hr1
      refine ⟨.up :: (l1 ++ [.down] ++ l2), r2, ?_, ?_, hr2⟩
      · rw [heq1, heq2]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · simp only [isDyckAux]
        exact dyckAux_toDyck_list l1 1 (.down :: l2) hl1
    | down =>
      simp only [isDyckAux] at h
      refine ⟨[], tl, rfl, rfl, h⟩
where
  dyckAux_toDyck_list : ∀ (l : List Step) (bal : Nat) (rest : List Step),
      isDyckAux 0 l = true → isDyckAux bal (l ++ rest) = isDyckAux bal rest
  | [], _, _, _ => rfl
  | .up :: xs, bal, rest, hl => by
    simp only [isDyckAux] at hl
    obtain ⟨l1, r1, heq, hl1, hr1⟩ := isDyckAux_split_first_return xs 0 hl
    rw [heq]
    simp only [List.append_assoc, List.cons_append, List.nil_append, isDyckAux]
    rw [dyckAux_toDyck_list l1 (bal + 1) (.down :: (r1 ++ rest)) hl1]
    simp only [isDyckAux]
    exact dyckAux_toDyck_list r1 bal rest hr1
  | .down :: _, _, _, hl => by simp [isDyckAux] at hl

theorem dyck_decompose :
    ∀ (n : Nat) (s : List Step),
      s.length = n →
      isDyck s = true →
      s = [] ∨ ∃ (l r : List Step),
        s = [.up] ++ l ++ [.down] ++ r ∧
        l.length < n ∧ r.length < n ∧
        isDyck l = true ∧ isDyck r = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hlen hdyck
    cases s with
    | nil => exact Or.inl rfl
    | cons hd tl =>
      cases hd with
      | down => simp [isDyck, isDyckAux] at hdyck
      | up =>
        right
        simp only [isDyck, isDyckAux] at hdyck
        obtain ⟨l, r, heq, hl, hr⟩ := isDyckAux_split_first_return tl 0 hdyck
        refine ⟨l, r, ?_, ?_, ?_, hl, hr⟩
        · rw [heq]; simp only [List.cons_append, List.nil_append, List.append_assoc]
        · rw [heq] at hlen; simp only [List.length_cons, List.length_append] at hlen; omega
        · rw [heq] at hlen; simp only [List.length_cons, List.length_append] at hlen; omega

theorem dyck_surjective_to_catTree :
    ∀ (n : Nat) (s : List Step),
      s.length = n →
      isDyck s = true →
      ∃ t : CatTree, t.toDyck = s := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hlen hdyck
    rcases dyck_decompose n s hlen hdyck with rfl | ⟨l, r, heq, hll, hrl, hl, hr⟩
    · exact ⟨.leaf, rfl⟩
    · obtain ⟨tl, htl⟩ := ih l.length hll l rfl hl
      obtain ⟨tr, htr⟩ := ih r.length hrl r rfl hr
      refine ⟨.node tl tr, ?_⟩
      simp only [CatTree.toDyck, htl, htr, heq]

theorem dyck_bijection_complete (s : List Step) (hdyck : isDyck s = true) :
    ∃ t : CatTree, parseDyckExact s = some t ∧ t.toDyck = s := by
  obtain ⟨t, ht⟩ := dyck_surjective_to_catTree s.length s rfl hdyck
  refine ⟨t, ?_, ht⟩
  rw [← ht]
  exact parseDyckExact_toDyck t

/-! ### 19. Алгебраический дефект ассоциативности и предел ε → 0 -/

theorem obsMul_associator (eps a b c : Nat) (hac : a ≤ c) :
    obsMul eps (obsMul eps a b) c = obsMul eps a (obsMul eps b c) + eps * (c - a) := by
  unfold obsMul
  have hsub : c = a + (c - a) := by omega
  conv_lhs => rw [hsub]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  omega

theorem catTree_peano_limit (t : CatTree) (x : Nat) :
    t.eval 0 x = npow x t.leaves := by
  induction t with
  | leaf => simp [CatTree.eval, CatTree.leaves, npow]
  | node l r ihl ihr =>
    simp only [CatTree.eval, CatTree.leaves, obsMul, Nat.add_zero]
    rw [ihl, ihr, ← npow_add]
