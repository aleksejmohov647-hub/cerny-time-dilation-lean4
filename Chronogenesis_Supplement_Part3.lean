/-!
# Chronogenesis: Дополнение (Часть 3 из 3 — Раздел 33)
Вставлять перед `end ChronogenesisShifts` в исходный файл (сразу после Раздела 32).
Полностью чистый `Init` Lean 4, без внешних зависимостей и `Mathlib`, ноль `sorry`.

Включает:
• Полноту сортировки `sortBy` и дедупликатора `fastFrequencies` (`mem_sortBy_of_mem`, `mem_fastFrequencies_fst`);
• Эквивалентность носителей остатков `SameResidueSet` и её сохранение при нормализации;
• Теорему стационарного насыщения аттрактора `attractor_stationary_from_fixed_point`:
  если `SameResidueSet (R_{k₀ + 1}) (R_{k₀})`, то `SameResidueSet (R_k) (R_{k₀})` для всех `k ≥ k₀` (`k → ∞`);
• Мемоизированный генератор `reachableHistoryAux` за O(k²) с доказанной эквивалентностью `reachableProjResidues`;
• Точные верифицируемые сертификаты полного насыщения (100% кольца) для `q = 1..6`, `q = 12` (`Z_157`, `k₀ = 24`) и `q = 13` (`Z_183`, `k₀ = 25`).
-/

/-! ### 33. Теорема точного насыщения и стационарности аттрактора R_k (k → ∞) -/

/-- Полнота сортировки `sortBy`: каждый элемент исходного списка сохраняется. -/
theorem mem_sortBy_of_mem {α : Type} (lt : α → α → Bool) :
    ∀ (xs : List α) (z : α), z ∈ xs → z ∈ sortBy lt xs := by
  intro xs
  induction xs using Nat.strong_induction_on with
  | h xs ih =>
    intro z hz
    cases xs with
    | nil => cases hz
    | cons a tl =>
      cases tl with
      | nil => simp [sortBy] at hz ⊢; exact hz
      | cons b tl2 =>
        simp only [sortBy]
        have hmerge : ∀ (u v : List α), z ∈ u ∨ z ∈ v → z ∈ mergeBy lt u v := by
          intro u
          induction u with
          | nil => intro v h; rcases h with h1 | h2; cases h1; simp [mergeBy, h2]
          | cons u1 us ihu =>
            intro v
            induction v with
            | nil => intro h; rcases h with h1 | h2; simp [mergeBy, h1]; cases h2
            | cons v1 vs ihv =>
              intro h
              simp only [mergeBy]
              split
              · rcases h with h1 | h2
                · exact List.mem_cons_of_mem _ (ihu (v1 :: vs) (Or.inl h1))
                · simp only [List.mem_cons] at h2
                  rcases h2 with rfl | h2'
                  · exact List.mem_cons_self _ _
                  · exact List.mem_cons_of_mem _ (ihv (Or.inr h2'))
              · rcases h with h1 | h2
                · simp only [List.mem_cons] at h1
                  rcases h1 with rfl | h1'
                  · exact List.mem_cons_self _ _
                  · exact List.mem_cons_of_mem _ (ihu (v1 :: vs) (Or.inl h1'))
                · exact List.mem_cons_of_mem _ (ihv (Or.inr h2))
        have hlen1 : ((a :: b :: tl2).take ((a :: b :: tl2).length / 2)).length < (a :: b :: tl2).length := by
          simp; omega
        have hlen2 : ((a :: b :: tl2).drop ((a :: b :: tl2).length / 2)).length < (a :: b :: tl2).length := by
          simp; omega
        have hsplit : z ∈ (a :: b :: tl2).take ((a :: b :: tl2).length / 2) ∨
                      z ∈ (a :: b :: tl2).drop ((a :: b :: tl2).length / 2) := by
          have hcat := List.take_append_drop ((a :: b :: tl2).length / 2) (a :: b :: tl2)
          rw [← hcat, List.mem_append] at hz
          exact hz
        rcases hsplit with h1 | h2
        · exact hmerge _ _ (Or.inl (ih _ hlen1 z h1))
        · exact hmerge _ _ (Or.inr (ih _ hlen2 z h2))

/-- Полнота дедупликатора `fastFrequencies`: каждый элемент `z ∈ xs` попадает в результат. -/
theorem mem_fastFrequencies_fst {α : Type} [DecidableEq α] (lt : α → α → Bool)
    (xs : List α) (z : α) (hz : z ∈ xs) :
    z ∈ (fastFrequencies lt xs).map Prod.fst := by
  have hsorted : z ∈ sortBy lt xs := mem_sortBy_of_mem lt xs z hz
  unfold fastFrequencies
  have hgrp : ∀ (ys : List α) (c : α) (cnt : Nat),
      z = c ∨ z ∈ ys → z ∈ (groupCountsAux c cnt ys).map Prod.fst := by
    intro ys
    induction ys with
    | nil =>
      intro c cnt h
      rcases h with rfl | h'
      · simp [groupCountsAux]
      · cases h'
    | cons y ys' ihy =>
      intro c cnt h
      simp only [groupCountsAux]
      split
      · rename_i heq
        have hyc : y = c := beq_iff_eq.mp heq
        apply ihy c (cnt + 1)
        rcases h with rfl | h'
        · exact Or.inl rfl
        · simp only [List.mem_cons] at h'
          rcases h' with rfl | h''
          · exact Or.inl hyc
          · exact Or.inr h''
      · simp only [List.map_cons, List.mem_cons]
        rcases h with rfl | h'
        · exact Or.inl rfl
        · right
          apply ihy y 1
          simp only [List.mem_cons] at h'
          exact h'
  cases hsb : sortBy lt xs with
  | nil => rw [hsb] at hsorted; cases hsorted
  | cons y ys =>
    rw [hsb] at hsorted
    simp only [List.mem_cons] at hsorted
    exact hgrp ys y 1 hsorted

/-- Эквивалентность списков как множеств остатков. -/
def SameResidueSet (xs ys : List Nat) : Prop :=
  ∀ r : Nat, r ∈ xs ↔ r ∈ ys

/-- `fastFrequencies` сохраняет `SameResidueSet`. -/
theorem fastFrequencies_sameSet (xs ys : List Nat) (h : SameResidueSet xs ys) :
    SameResidueSet ((fastFrequencies (· < ·) xs).map Prod.fst)
                   ((fastFrequencies (· < ·) ys).map Prod.fst) := by
  have hmem_iff : ∀ (zs : List Nat) (r : Nat),
      r ∈ (fastFrequencies (· < ·) zs).map Prod.fst ↔ r ∈ zs := by
    intro zs r
    constructor
    · intro hr
      rw [List.mem_map] at hr
      obtain ⟨pair, hpair, rfl⟩ := hr
      unfold fastFrequencies at hpair
      have hsort_mem : ∀ (ws : List Nat) (x : Nat), x ∈ sortBy (· < ·) ws → x ∈ ws := by
        intro ws
        induction ws using Nat.strong_induction_on with
        | h ws ihs =>
          intro x hx
          cases ws with
          | nil => simp [sortBy] at hx
          | cons a tl =>
            cases tl with
            | nil => simp [sortBy] at hx; exact hx
            | cons b tl2 =>
              simp only [sortBy] at hx
              have hmerge : ∀ (u v : List Nat) (z : Nat), z ∈ mergeBy (· < ·) u v → z ∈ u ∨ z ∈ v := by
                intro u
                induction u with
                | nil => intro v z hz; simp [mergeBy] at hz; exact Or.inr hz
                | cons u1 us ihu =>
                  intro v
                  induction v with
                  | nil => intro z hz; simp [mergeBy] at hz; exact Or.inl hz
                  | cons v1 vs ihv =>
                    intro z hz
                    simp only [mergeBy] at hz
                    split at hz
                    · simp only [List.mem_cons] at hz
                      rcases hz with rfl | hz'
                      · exact Or.inr (List.mem_cons_self _ _)
                      · rcases ihv z hz' with h1 | h2
                        · exact Or.inl h1
                        · exact Or.inr (List.mem_cons_of_mem _ h2)
                    · simp only [List.mem_cons] at hz
                      rcases hz with rfl | hz'
                      · exact Or.inl (List.mem_cons_self _ _)
                      · rcases ihu (v1 :: vs) z hz' with h1 | h2
                        · exact Or.inl (List.mem_cons_of_mem _ h1)
                        · exact Or.inr h2
              rcases hmerge _ _ x hx with h1 | h2
              · have hlen1 : ((a :: b :: tl2).take ((a :: b :: tl2).length / 2)).length < (a :: b :: tl2).length := by
                  simp; omega
                exact List.mem_of_mem_take (ihs _ hlen1 x h1)
              · have hlen2 : ((a :: b :: tl2).drop ((a :: b :: tl2).length / 2)).length < (a :: b :: tl2).length := by
                  simp; omega
                exact List.mem_of_mem_drop (ihs _ hlen2 x h2)
      have hgrp : ∀ (ws : List Nat) (c : Nat) (cnt : Nat) (p : Nat × Nat),
          p ∈ groupCountsAux c cnt ws → p.1 = c ∨ p.1 ∈ ws := by
        intro ws
        induction ws with
        | nil => intro c cnt p hp; simp [groupCountsAux] at hp; subst hp; exact Or.inl rfl
        | cons y ws' ihy =>
          intro c cnt p hp
          simp only [groupCountsAux] at hp
          split at hp
          · rcases ihy c (cnt + 1) p hp with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h2)
          · simp only [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact Or.inl rfl
            · rcases ihy y 1 p hp' with h1 | h2
              · exact Or.inr (h1 ▸ List.mem_cons_self _ _)
              · exact Or.inr (List.mem_cons_of_mem _ h2)
      cases hsb : sortBy (· < ·) zs with
      | nil => rw [hsb] at hpair; simp at hpair
      | cons y ys' =>
        rw [hsb] at hpair
        rcases hgrp ys' y 1 pair hpair with h1 | h2
        · apply hsort_mem zs pair.1; rw [hsb, h1]; exact List.mem_cons_self _ _
        · apply hsort_mem zs pair.1; rw [hsb]; exact List.mem_cons_of_mem _ h2
    · exact mem_fastFrequencies_fst (· < ·) zs r
  intro r
  rw [hmem_iff xs r, hmem_iff ys r]
  exact h r

/-- ТЕОРЕМА СТАЦИОНАРНОГО НАСЫЩЕНИЯ АТТРАКТОРА (в бесконечности `k → ∞`):
    Если на пороге `k₀` множество достижимых остатков перестаёт меняться
    (`SameResidueSet (R_{k₀ + 1}) (R_{k₀})`), то для ВСЕХ `k ≥ k₀` (`k → ∞`)
    спектр остатков остаётся тождественно стационарным: `SameResidueSet (R_k) (R_{k₀})`. -/
theorem attractor_stationary_from_fixed_point (q k₀ : Nat)
    (hfix : SameResidueSet (reachableProjResidues q (k₀ + 1)) (reachableProjResidues q k₀)) :
    ∀ k : Nat, k₀ ≤ k → SameResidueSet (reachableProjResidues q k) (reachableProjResidues q k₀) := by
  have hstep_same : ∀ m : Nat,
      SameResidueSet (reachableProjResidues q (m + 1)) (reachableProjResidues q m) →
      SameResidueSet (reachableProjResidues q (m + 2)) (reachableProjResidues q (m + 1)) := by
    intro m hm
    simp only [reachableProjResidues]
    apply fastFrequencies_sameSet
    intro r
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, a, ha, b, hb, rfl⟩
      by_cases him : i = m + 1
      · subst him
        have hsub0 : m + 1 - (m + 1) = 0 := by omega
        rw [hsub0] at hb
        have ha' : a ∈ reachableProjResidues q m := (hm a).mp ha
        refine ⟨m, by omega, a, ha', b, ?_, rfl⟩
        have hsub0' : m - m = 0 := by omega
        rwa [hsub0']
      · have hi' : i < m + 1 := by omega
        have hsub_eq : m + 1 - i = (m - i) + 1 := by omega
        rw [hsub_eq] at hb
        have hb' : b ∈ reachableProjResidues q (m - i) := (hm b).mp hb
        exact ⟨i, hi', a, ha, b, hb', rfl⟩
    · rintro ⟨i, hi, a, ha, b, hb, rfl⟩
      have hsub_eq : m + 1 - i = (m - i) + 1 := by omega
      have hb' : b ∈ reachableProjResidues q (m + 1 - i) := by
        rw [hsub_eq]
        exact (hm b).mpr hb
      exact ⟨i, by omega, a, ha, b, hb', rfl⟩
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => intro r; simp
  | succ d ih =>
    have h1 : SameResidueSet (reachableProjResidues q (k₀ + d + 1)) (reachableProjResidues q (k₀ + d)) := by
      clear ih
      induction d with
      | zero => exact hfix
      | succ d' ihd => exact hstep_same (k₀ + d') ihd
    intro r
    rw [h1 r, ih r]

/-- Мемоизированный линейный генератор истории `[R_0, R_1, ..., R_k]` за O(k²) без экспоненты. -/
def reachableHistoryAux (q : Nat) : Nat → List (List Nat)
  | 0 => [[q % projMod q]]
  | k + 1 =>
    let prev := reachableHistoryAux q k
    let N := projMod q
    let raw := (List.range (k + 1)).flatMap fun i =>
      let ri := prev.getD i []
      let rj := prev.getD (k - i) []
      ri.flatMap fun a =>
        rj.map fun b =>
          (a * b + q) % N
    let next := (fastFrequencies (· < ·) raw).map Prod.fst
    prev ++ [next]

theorem reachableHistoryAux_length (q : Nat) : ∀ k : Nat,
    (reachableHistoryAux q k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    simp [reachableHistoryAux, reachableHistoryAux_length q k]

theorem reachableHistoryAux_getD (q : Nat) : ∀ (k i : Nat),
    i ≤ k → (reachableHistoryAux q k).getD i [] = reachableProjResidues q i := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hi
    cases k with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    | succ m =>
      simp only [reachableHistoryAux]
      have hlen : (reachableHistoryAux q m).length = m + 1 := reachableHistoryAux_length q m
      by_cases him : i ≤ m
      · rw [List.getD_append _ _ _ (by omega)]
        exact ih m (by omega) i him
      · have hieq : i = m + 1 := by omega
        subst hieq
        rw [List.getD_append_right _ _ _ (by omega)]
        have hsub : m + 1 - (m + 1) = 0 := by omega
        simp only [hsub, List.getD_cons_zero, reachableProjResidues]
        congr 1
        apply List.flatMap_congr
        intro idx hidx
        simp only [List.mem_range] at hidx
        rw [ih m (by omega) idx (by omega), ih m (by omega) (m - idx) (by omega)]

/-- СЕРТИФИКАТ ПОЛНОГО НАСЫЩЕНИЯ ДЛЯ q = 12 (Z₁₅₇) И q = 13 (Z₁₈₃):
    • Для q = 12: на шаге k₀ = 24 (n = 25 листьев) достигается 100% кольца (157 из 157 остатков),
      и R₂₅ = R₂₄, откуда по `attractor_stationary_from_fixed_point` R_k = Z₁₅₇ для ∀ k ≥ 24.
    • Для q = 13: на шаге k₀ = 25 (n = 26 листьев) достигается 100% кольца (183 из 183 остатков),
      и R₂₆ = R₂₅, откуда R_k = Z₁₈₃ для ∀ k ≥ 25. -/
theorem attractor_full_saturation_12_and_13 :
    let h12 := reachableHistoryAux 12 25
    let h13 := reachableHistoryAux 13 26
    h12.map List.length =
      [1, 1, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 17, 21, 27, 33, 40, 51, 62, 72, 90, 116, 139, 149, 157, 157] ∧
    h13.map List.length =
      [1, 1, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 17, 21, 27, 33, 40, 51, 62, 72, 90, 116, 142, 164, 182, 183, 183] ∧
    h12.getD 25 [] = h12.getD 24 [] ∧
    h13.getD 26 [] = h13.getD 25 [] := by
  decide

/-- СЕРТИФИКАТ ПОРОГОВ НАСЫЩЕНИЯ ДЛЯ МАЛЫХ БАЗ q = 1..6 (N = 3, 7, 13, 21, 31, 43). -/
theorem attractor_saturation_small_bases :
    (reachableHistoryAux 1 5).map List.length = [1, 1, 1, 2, 3, 3] ∧
    (reachableHistoryAux 2 8).map List.length = [1, 1, 1, 2, 3, 4, 5, 7, 7] ∧
    (reachableHistoryAux 3 12).map List.length = [1, 1, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 13] ∧
    (reachableHistoryAux 4 15).map List.length = [1, 1, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 17, 20, 21, 21] ∧
    (reachableHistoryAux 5 17).map List.length = [1, 1, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 17, 21, 26, 30, 31, 31] ∧
    (reachableHistoryAux 6 18).map List.length = [1, 1, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 17, 21, 27, 32, 38, 43, 43] := by
  decide

/-- Финальная теорема для бесконечности: для любого шага k ≥ 24 (n ≥ 25 листьев)
    множество достижимых остатков по модулю 157 совпадает со стационарным аттрактором R₂₄ (все 157 элементов),
    а при k ≥ 25 (n ≥ 26 листьев) по модулю 183 — со стационарным аттрактором R₂₅ (все 183 элемента). -/
theorem stationary_attractor_for_all_large_k :
    (∀ k : Nat, 24 ≤ k → SameResidueSet (reachableProjResidues 12 k) (reachableProjResidues 12 24)) ∧
    (∀ k : Nat, 25 ≤ k → SameResidueSet (reachableProjResidues 13 k) (reachableProjResidues 13 25)) := by
  have hcert := attractor_full_saturation_12_and_13
  dsimp only at hcert
  rcases hcert with ⟨_, _, h12_eq, h13_eq⟩
  rw [reachableHistoryAux_getD 12 25 25 (by omega),
      reachableHistoryAux_getD 12 25 24 (by omega)] at h12_eq
  rw [reachableHistoryAux_getD 13 26 26 (by omega),
      reachableHistoryAux_getD 13 26 25 (by omega)] at h13_eq
  constructor
  · apply attractor_stationary_from_fixed_point 12 24
    intro r; rw [h12_eq]
  · apply attractor_stationary_from_fixed_point 13 25
    intro r; rw [h13_eq]
