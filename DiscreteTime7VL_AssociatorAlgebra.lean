theorem associator_closed_form_ordered (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : mulSym 2 b c ≥ a) :
    mulSym 2 (mulSym 2 a b) c - mulSym 2 a (mulSym 2 b c) =
      2 * (a - c) * (b - 2) := by
  have h_rhs_le : mulSym 2 a (mulSym 2 b c) + 2 * a =
      a * mulSym 2 b c + 2 * mulSym 2 b c := by
    have h1 : mulSym 2 a (mulSym 2 b c) =
        a * mulSym 2 b c + 2 * (mulSym 2 b c - a) := by
      by_cases heq : a = mulSym 2 b c
      · subst heq; rw [mulSym2_of_ge (Nat.le_refl _)]
      · have hlt : a < mulSym 2 b c := by omega
        rw [mulSym2_of_lt hlt]
    rw [h1, Nat.mul_sub_left_distrib]
    omega
  have ⟨u, hu⟩ : ∃ u, b = 2 + u := ⟨b - 2, by omega⟩
  subst hu
  have ⟨d2, hd2⟩ : ∃ d2, a = 2 + u + d2 := ⟨a - (2 + u), by omega⟩
  subst hd2
  have ⟨k, hck⟩ : ∃ k, 2 + u = c + k := ⟨2 + u - c, by omega⟩
  have hsub_b2 : 2 + u - 2 = u := by omega
  have hsub_ac : 2 + u + d2 - c = k + d2 := by omega
  have h_bc_val : mulSym 2 (2 + u) c = 2 * c + u * c + 2 * k := by
    rw [mulSym2_of_ge (by omega : 2 + u ≥ c)]
    have hsub : 2 + u - c = k := by omega
    rw [hsub]
    simp only [Nat.add_mul]
  rw [hsub_b2, hsub_ac]
  -- Переходим от разности X - Y = Z к чистому равенству X = Z + Y без минусов
  apply Nat.sub_eq_of_eq_add
  -- Избавляемся от минуса в lhs_canonical через прибавление 2 * c к обеим частям
  have h_lhs_no_sub : mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c + 2 * c =
      4 * c + 4 * (u * c) + u * (u * c) + 4 * (d2 * c) + d2 * (u * c) +
      2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) := by
    rw [lhs_canonical u d2 c k hck]
    omega
  -- Сводим всё к равенству без единого знака вычитания
  suffices h_eq :
      (mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c + 2 * c) + 2 * (2 + u + d2) =
      (2 * (k + d2) * u + mulSym 2 (2 + u + d2) (mulSym 2 (2 + u) c)) +
      2 * c + 2 * (2 + u + d2) by
    omega
  rw [h_lhs_no_sub]
  have h_rhs_group :
      (2 * (k + d2) * u + mulSym 2 (2 + u + d2) (mulSym 2 (2 + u) c)) +
      2 * c + 2 * (2 + u + d2) =
      2 * (k + d2) * u + (mulSym 2 (2 + u + d2) (mulSym 2 (2 + u) c) +
      2 * (2 + u + d2)) + 2 * c := by
    omega
  rw [h_rhs_group, h_rhs_le, h_bc_val, expand_rhs_prod u d2 c k]
  have hu_ck : 2 * u + u * u = u * c + u * k := by
    calc 2 * u + u * u = u * 2 + u * u := by rw [Nat.mul_comm 2 u]
      _ = u * (2 + u) := (Nat.mul_add u 2 u).symm
      _ = u * (c + k) := by rw [hck]
      _ = u * c + u * k := Nat.mul_add u c k
  have hd2_ck : 2 * d2 + d2 * u = d2 * c + d2 * k := by
    calc 2 * d2 + d2 * u = d2 * 2 + d2 * u := by rw [Nat.mul_comm 2 d2]
      _ = d2 * (2 + u) := (Nat.mul_add d2 2 u).symm
      _ = d2 * (c + k) := by rw [hck]
      _ = d2 * c + d2 * k := Nat.mul_add d2 c k
  have h_target : 2 * (k + d2) * u = 2 * (u * k) + 2 * (d2 * u) := by
    calc 2 * (k + d2) * u = (2 * k + 2 * d2) * u := by rw [Nat.mul_add]
      _ = 2 * k * u + 2 * d2 * u := Nat.add_mul (2 * k) (2 * d2) u
      _ = 2 * (u * k) + 2 * (d2 * u) := by
          rw [Nat.mul_assoc 2 k u, Nat.mul_comm k u, Nat.mul_assoc 2 d2 u]
  have h_sum1 : 2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) =
      8 + 4 * u + 2 * (2 * u + u * u) + 4 * d2 + 2 * (2 * d2 + d2 * u) := by
    simp only [Nat.mul_add, Nat.mul_assoc]; omega
  rw [h_target, h_sum1, hu_ck, hd2_ck]
  simp only [Nat.mul_add]
  omega
