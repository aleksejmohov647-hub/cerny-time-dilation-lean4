# 7VL & Černý Time-Dilation: Модель дискретного времени и логики наблюдателя (Lean 4)

**Автор:** Alex Mokhov (ORCID: [0009-0005-7759-1974](https://orcid.org))  
**Проверка:** Lean 4 (только базовое ядро `Init`, без внешних библиотек и без `sorry`)  
**Архивы Zenodo:**  
* Автомат Черни $C_4$ и замедление времени $S_3 \leftrightarrow S_4$: [DOI: 10.5281/zenodo.24622770](https://doi.org)  
* Комбинаторное пространство-время 7VL и инверсия порядков: [DOI: 10.5281/zenodo.24043887](https://doi.org)  

---

## О чём этот проект

В обычной арифметике $4 \times 3 = 3 \times 4 = 12$, поэтому разницы между прямым и обратным шагом нет, а время обратимо.

В этом репозитории на языке **Lean 4** доказано, что если у наблюдателя ограничена память и при сжатии состояний теряется часть информации ($\varepsilon > 0$), прямые и обратные переходы перестают совпадать. Из этого напрямую выводится направление времени, его минимальный шаг $\chi = 16/15$ и семикомпонентная структура эволюции.

---

## Основные части работы

### 1. Необратимость сжатия ($4n \times 3n \not\cong 3n \times 4n$)
* Если упаковать $4n$ состояний в $3n$ ячеек, по принципу Дирихле часть различий неизбежно склеится и потеряется. Обратно восстановить их уже нельзя.
* Доказано (`no_order_iso_scaled_4n_3n`), что для любого $n \ge 1$ структуры $4n \times 3n$ и $3n \times 4n$ неизоморфны как предпорядки. Эта неустранимая разница ($\delta_{\text{inv}} = 1$) и задаёт минимальный направленный шаг времени.

### 2. Фиксация на числе 3 и квант времени $\chi = 16/15$
* Если сравнить все перестановки ($n!$) и перестановки без неподвижных точек ($!n$), то баланс между порядком и хаосом ($\Delta_{n+1} - \Delta_n = n(n+1) - 1$) сходится **только при $n = 3$** (где $!3 = 2$).
* Это число однозначно фиксирует геометрию из $7$ точек (плоскость Фано $\mathrm{PG}(2,2)$) и моноид знаковых частичных биекций $\tilde{I}_4$ (порядок $417$, обратимых элементов — $48$).
* Если из $48$ обратимых элементов вычесть $3$ пустых (вакуумных) состояния, остаётся $45$. Отношение $48 / 45 = \mathbf{16/15}$ даёт коэффициент растяжения времени на одном шаге.

### 3. Семикомпонентное время, цикл «3-4-3-4» и дзета-функция $\hat{Z}_{7\text{VL}}(s)$
* Один шаг времени для конечного наблюдателя описывается матрицей $7 \times 7$ над $\mathbb{Z}_7$ (оператором Зингера $\hat{K}$): одна компонента двигает время вперёд, а шесть остальных задают внутренние фазовые сдвиги.
* Замыкание шагов $3 + 4 + 3 + 4 = 14$ даёт симметричный оператор $\hat{S} = \hat{K}\hat{K}^T$, который выравнивает фазовые колебания.
* Если убрать потери информации ($\varepsilon = 0$, идеальный наблюдатель), матрица схлопывается в единицу, а операторная дзета-функция возвращается к обычной сумме Пеано (`partialZeta7VL_peano_limit_general`). При $\varepsilon > 0$ меняется даже таблица простых чисел: $7$ и $13$ начинают делиться, а $14$ в симметричном канале становится неразложимым.

### 4. Автомат Черни $C_4$ и синхронизация $S_3 \leftrightarrow S_4$
* Связывает переход $(3, 4)$ с минимальным синхронизирующим автоматом Черни $C_4$ (слово длины $9$, полугруппа порядка $128$).
* Показано совпадение переходов Юциса–Мёрфи и порядковых окон Бандта–Помпе, фиксирующее коэффициенты $\chi_0 = 9/8$ и $\chi_1 = 16/15$, а также выведена точная формула среднего времени синхронизации $\mathbb{E}_p[T] = \frac{3p^2 + 3p + 4}{p^2(1 - p)}$.

---

## Файлы и теоремы в репозитории

* **`DiscreteTime7VL_CompleteMaster.lean`** — полный объединённый файл со всеми доказательствами (уровни I–IV).
* **`DiscreteTime7VL_ScaledInversion_Addon.lean`** — доказательство принципа Дирихле и неизоморфности $4n \times 3n \not\cong 3n \times 4n$ для любого $n \ge 1$.
* **`DiscreteTime7VL_Cycle3434.lean`** — проверка симметричного оператора цикла «3-4-3-4» и суммы строк Перрона.
* **`DiscreteTime7VL_UnifiedCore_Hardened.lean`** — базовое ядро доказательств (v5.7, 23 теоремы).
* **`7VL_Unified_Master_Report_v2_1_RU.pdf` / `_EN.pdf`** — текстовые отчёты с разбором формул и графиками.

| Раздел | Что доказано | Теоремы Lean 4 |
| :--- | :--- | :--- |
| **Баланс при $n=3$** | Единственность точки $n = 3$, где $!3 = 2$ и $\Delta_4 - \Delta_3 = 11$ | `uniqueness_saturation_root`, `uniqueness_prime_subfactorial` |
| **Плоскость Фано $\mathrm{PG}(2,2)$** | $21$ флаг, $168$ симметрий $\mathrm{GL}(3,2)$ и действие $A_4$ на $12$ флагах | `gl32_order`, `stab_l0_order`, `a4_order_and_regular_on_H12` |
| **Инверсия порядков** | Невозможность обратимо сжать $4n \times 3n$ в $3n \times 4n$ для любого $n \ge 1$ | `no_order_iso_scaled_4n_3n`, `scaled_four_thirds_loop_identity` |
| **Моноид $\tilde{I}_4$ и $\chi = 16/15$** | Порядок моноида $417$, $48$ обратимых элементов и шаг $48/45 = 16/15$ | `inverse_monoid_I4_order`, `units_ITilde4_order`, `spacetime_inversion_duality_bridge` |
| **Цикл «3-4-3-4» и $\mathbb{Z}_7$** | Симметрия оператора $\hat{S} = \hat{K}\hat{K}^T$ и сумма строк $48^2 = 2304$ | `symCycleOp_is_symmetric`, `cycle3434_seven_pm_one_duality`, `observer_k_step_spectral_law` |
| **Арифметика наблюдателя** | Нарушение перестановки множителей: $4 \otimes 3 = 13 \neq 12 = 3 \otimes 4$ | `mul7VL_canonical_4x3_paradox`, `mul7VL_comm_iff_equal` |
| **Дзета-функция $\hat{Z}_{7\text{VL}}(s)$** | Возврат к классической сумме при $\varepsilon = 0$ и расчёт при $N=3, s=1$ | `partialZeta7VL_peano_limit_general`, `partialZeta_N3_s1_observer` |
| **Простые числа наблюдателя** | $7$ и $13$ становятся составными, а $14$ — простым | `directed_primes_up_to_60`, `observer_prime_obstruction_14_and_13` |

---

## Локальная проверка

Для проверки файлов нужен только установленный **Lean 4** (без внешних пакетов):

```bash
lean DiscreteTime7VL_CompleteMaster.lean
lean DiscreteTime7VL_UnifiedCore_Hardened.lean
lean DiscreteTime7VL_Cycle3434.lean
lean DiscreteTime7VL_ScaledInversion_Addon.lean
```

Если команды завершаются без ошибок, значит все доказательства проверены компилятором до базовых аксиом.
# 7VL & Černý Time-Dilation: Discrete Space-Time and Observer Logic (Lean 4)

**Author:** Alex Mokhov (ORCID: [0009-0005-7759-1974](https://orcid.org))  
**Verification:** Standalone Lean 4 (pure `Init` kernel, zero external dependencies, zero `sorry`, zero custom axioms)  
**Zenodo Archives:**  
* Černý Automaton $C_4$ & $S_3 \leftrightarrow S_4$ Time Dilation: [DOI: 10.5281/zenodo.24622770](https://doi.org)  
* 7VL Combinatorial Space-Time & Preorder Inversion: [DOI: 10.5281/zenodo.24043887](https://doi.org)  

---

## Overview

In standard arithmetic, $4 \times 3 = 3 \times 4 = 12$, so forward and backward steps are indistinguishable and time is reversible.

This repository contains a **machine-checked Lean 4 formalization** showing that when an observer has finite memory and loses information during state compression ($\varepsilon > 0$), forward and backward transitions no longer commute. This directly induces an arrow of time, fixes the minimal proper-time quantum at $\chi = 16/15$, and generates a 7-component evolution structure.

---

## Core Components

### 1. Compression Irreversibility ($4n \times 3n \not\cong 3n \times 4n$)
* Packing $4n$ distinct states into $3n$ slots inevitably merges states by the pigeonhole principle, causing permanent information loss that cannot be undone on the reverse $3n \to 4n$ step.
* Formal proof (`no_order_iso_scaled_4n_3n`) that for every scale $n \ge 1$, the fibrations $4n \times 3n$ and $3n \times 4n$ are non-isomorphic as preorders. This irreducible distinction deficit ($\delta_{\text{inv}} = 1$) defines the minimal directed step of time.

### 2. Locking at $n = 3$ and the Time Quantum $\chi = 16/15$
* Comparing all permutations ($n!$) against derangements ($!n$) shows that the balance condition $\Delta_{n+1} - \Delta_n = n(n+1) - 1$ holds **exclusively at $n = 3$**, where $!3 = 2$ is the unique prime subfactorial.
* This locks the geometry to the $7$-point Fano plane $\mathrm{PG}(2,2)$ and the signed rook monoid $\tilde{I}_4$ (order $417$, unit group order $48$).
* Subtracting the $3$ vacuum flags from the $48$ invertible units leaves $45$ active transitions. The ratio $48 / 45 = \mathbf{16/15}$ sets the single-step time-dilation factor.

### 3. Seven-Component Time, Cycle "3-4-3-4" & Operator Zeta $\hat{Z}_{7\text{VL}}(s)$
* For a finite observer, each time step is represented by a $7 \times 7$ circulant matrix over $\mathbb{Z}_7$ (the Singer operator $\hat{K}$): one component advances time forward while the remaining six govern internal phase shifts.
* Closing the transitions into the bidirectional cycle $3 + 4 + 3 + 4 = 14$ yields the self-adjoint operator $\hat{S} = \hat{K}\hat{K}^T$, which balances phase oscillations while preserving the macroscopic arrow of time.
* In the lossless limit ($\varepsilon = 0$), $\hat{K}$ collapses to the identity matrix and the operator zeta function reduces strictly to the classical scalar Peano sum (`partialZeta7VL_peano_limit_general`). For $\varepsilon > 0$, divisibility shifts: standard primes $7$ and $13$ become composite, while $14$ behaves as prime in the symmetric channel.

### 4. Černý Automaton $C_4$ & $S_3 \leftrightarrow S_4$ Synchronization
* Connects the combinatorial stability peak at the $(3, 4)$ transition to the minimal synchronizing Černý automaton $C_4$ (reset word length $9$, transition semigroup order $128$).
* Proves exact equivalence between algebraic Jucys–Murphy transitions and Bandt–Pompe ordinal windows, fixing the dual dilation ratios $\chi_0 = 9/8$ and $\chi_1 = 16/15$, and derives the exact symbolic Markov synchronization time $\mathbb{E}_p[T] = \frac{3p^2 + 3p + 4}{p^2(1 - p)}$.

---

## Repository Files & Key Theorems

* **`DiscreteTime7VL_CompleteMaster.lean`** — Unified end-to-end verification artifact covering Levels I–IV.
* **`DiscreteTime7VL_ScaledInversion_Addon.lean`** — Constructive pigeonhole proof and scaled non-isomorphism $4n \times 3n \not\cong 3n \times 4n$ for all $n \ge 1$.
* **`DiscreteTime7VL_Cycle3434.lean`** — Verification of the symmetric cycle "3-4-3-4" operator $\hat{S} = \hat{K}\hat{K}^T$ and Perron row-sum law.
* **`DiscreteTime7VL_UnifiedCore_Hardened.lean`** — Foundational core certificate (v5.7, 23 verified theorems).
* **`7VL_Unified_Master_Report_v2_1_EN.pdf` / `_RU.pdf`** — Technical reports with full derivations and plots.

| Domain | Proven Result | Lean 4 Theorems |
| :--- | :--- | :--- |
| **Balance at $n=3$** | Uniqueness of $n = 3$ where $!3 = 2$ and $\Delta_4 - \Delta_3 = 11$ | `uniqueness_saturation_root`, `uniqueness_prime_subfactorial` |
| **Fano Plane $\mathrm{PG}(2,2)$** | $21$ flags, $|\mathrm{GL}(3,2)| = 168$, regular $A_4$ action on $12$ flags | `gl32_order`, `stab_l0_order`, `a4_order_and_regular_on_H12` |
| **Preorder Inversion** | Non-isomorphism $(4n \times 3n) \not\cong (3n \times 4n)$ for all $n \ge 1$ | `no_order_iso_scaled_4n_3n`, `scaled_four_thirds_loop_identity` |
| **Monoid $\tilde{I}_4$ & $\chi = 16/15$** | Monoid order $417$, $48$ units, time quantum $48/45 = 16/15$ | `inverse_monoid_I4_order`, `units_ITilde4_order`, `spacetime_inversion_duality_bridge` |
| **Cycle "3-4-3-4" & $\mathbb{Z}_7$** | Symmetry of $\hat{S} = \hat{K}\hat{K}^T$ and Perron row sum $48^2 = 2304$ | `symCycleOp_is_symmetric`, `cycle3434_seven_pm_one_duality`, `observer_k_step_spectral_law` |
| **Observer Arithmetic** | Non-commutativity: $4 \otimes 3 = 13 \neq 12 = 3 \otimes 4$ | `mul7VL_canonical_4x3_paradox`, `mul7VL_comm_iff_equal` |
| **Operator Zeta $\hat{Z}_{7\text{VL}}(s)$** | Classical Peano sum limit at $\varepsilon = 0$ and evaluation at $N=3, s=1$ | `partialZeta7VL_peano_limit_general`, `partialZeta_N3_s1_observer` |
| **Observer Primes** | $7$ and $13$ become composite while $14$ becomes prime | `directed_primes_up_to_60`, `observer_prime_obstruction_14_and_13` |

---

## Local Verification

Verify all modules locally using **Lean 4** with zero external packages:

```bash
lean DiscreteTime7VL_CompleteMaster.lean
lean DiscreteTime7VL_UnifiedCore_Hardened.lean
lean DiscreteTime7VL_Cycle3434.lean
lean DiscreteTime7VL_ScaledInversion_Addon.lean
```

A zero exit code confirms complete kernel verification with zero `sorry` and zero custom axioms.
## Deformed Multiplication & The "Grothendieck Prime" (57)

### Overview
In standard school arithmetic, prime numbers (2, 3, 5, 7, 19, ...) are the indivisible building blocks of all integers, and every number can be factored into primes in only one way. For instance, 57 = 3 × 19 is composite, while 19 is prime.

In this module, we explore what happens when multiplication includes a penalty proportional to the difference between the two numbers being multiplied:

    a ⊙ b = a × b + 2 × |a − b|   (for a, b ≥ 2)

Using Lean 4 (standalone Init, zero external dependencies, zero sorry), we formally proved three core properties of this modified arithmetic:

1. Primes and Composites Trade Places (`grothendieck_57_becomes_prime`):
   Under the new rule, the classical prime 19 becomes composite (5 ⊙ 3 = 5 × 3 + 2 × |5 − 3| = 19). Conversely, 57 — famously misnamed as a prime number by Alexander Grothendieck in a well-known mathematical anecdote — cannot be formed from any smaller numbers and becomes genuinely indivisible.

2. Unique Factorization Breaks Down at 16 (`minimal_nonunique_factorization_at_16`):
   Every integer from 2 to 15 still breaks down into indivisible building blocks in a unique way. Starting at 16, however, a number can be built in two completely different ways:
   - A short 2-part factorization: 16 = 2 ⊙ 5
   - A long 4-part factorization: 16 = (2 ⊙ 2) ⊙ (2 ⊙ 2)

3. An Exact Universal Law (`mulSym_sub3_shifted_divisor_identity`):
   This behavior is governed by an exact algebraic identity valid for all integers a ≥ b ≥ 2:

       (a ⊙ b) − 4 = (a − 2) × (b + 2)

   This formula links the modified multiplication directly to standard multiplication shifted by 4, allowing us to predict indivisible numbers without brute-force search (for example, there are exactly 48 such indivisible numbers from 0 to 100).

### Repository Modules (Machine-Verified in Lean 4)
* `GrothendieckPrime57.lean` — Formal verification of 57 as an indivisible number, the unique-factorization threshold at n = 16, and the universal (a − 2) × (b + 2) = n − 4 reduction law.
* `DiscreteTime7VL_UnifiedCore_Hardened.lean` — Core combinatorial proofs, saturation root n = 3 (!3 = 2), and preorder non-isomorphism (4 × 3 ≇ 3 × 4).
* `DiscreteTime7VL_ScaledInversion_Addon.lean` — Scaled order-isomorphism obstruction (4n × 3n ≇ 3n × 4n) and loop invariants.
* `DiscreteTime7VL_Cycle3434.lean` — Symmetric cycle calibration and operator symmetry proofs.
* `DiscreteTime7VL_CompleteMaster.lean` — Full end-to-end verification artifact covering all structural levels.
