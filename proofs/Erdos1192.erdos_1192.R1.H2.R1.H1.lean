import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1

open Filter Finset Asymptotics

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H1 := by
  intro a C J hdyad
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * C : ℝ), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ J, ?_⟩
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos (by norm_num : 0 < 2) J) hx
  let j : ℕ := Nat.log 2 x + 1
  have hj_ge : J ≤ j := by
    have hlog_ge : J ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hx
    dsimp [j]
    omega
  have hx_lt_pow : x < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
  have hpow_le_2x : 2 ^ j ≤ 2 * x := by
    dsimp [j]
    rw [pow_succ']
    have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    omega
  have hsum_nat : ∑ n ∈ range (x + 1), a n ≤ 2 * C * x := by
    have hmono : ∀ m k : ℕ, m ≤ k → ∑ n ∈ range m, a n ≤ ∑ n ∈ range k, a n := by
      intro m k hmk
      induction k with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0
        exact le_rfl
      | succ k ih =>
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · exact le_rfl
        · rw [Finset.sum_range_succ]
          exact le_trans (ih (by omega)) (Nat.le_add_right _ _)
    have h1 : ∑ n ∈ range (x + 1), a n ≤ ∑ n ∈ range (2 ^ j + 1), a n :=
      hmono (x + 1) (2 ^ j + 1) (by omega)
    have h2 : ∑ n ∈ range (2 ^ j + 1), a n ≤ C * 2 ^ j := hdyad j hj_ge
    have h3 : C * 2 ^ j ≤ C * (2 * x) := Nat.mul_le_mul_left C hpow_le_2x
    calc
      ∑ n ∈ range (x + 1), a n ≤ C * 2 ^ j := le_trans h1 h2
      _ ≤ C * (2 * x) := h3
      _ = 2 * C * x := by ring
  have hsum_nonneg : (0 : ℝ) ≤ ∑ n ∈ range (x + 1), (a n : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  rw [Real.norm_of_nonneg hsum_nonneg, Real.norm_of_nonneg hx_nonneg]
  have hcast : ((∑ n ∈ range (x + 1), a n : ℕ) : ℝ) ≤ ((2 * C * x : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hcast
