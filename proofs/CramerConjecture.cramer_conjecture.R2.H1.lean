import OMAReductions.R_CramerConjecture_cramer_conjecture_R2

-- Step CramerConjecture.cramer_conjecture.R2.H1: hypothesis H1 of reduction CramerConjecture.cramer_conjecture.R2
-- Credit: @simonchenjh98

private lemma nat_log2_mul_log2_le_log (m : ℕ) :
    (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hlog0 : Nat.log 2 0 = 0 := rfl
    rw [hlog0, Nat.cast_zero, zero_mul, Real.log_zero]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
    have hpow : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self 2 hm0)
    push_cast at hpow
    have hlog := (Real.log_le_log_iff (pow_pos (by norm_num : (0 : ℝ) < 2) _) hm_pos).mpr hpow
    rwa [Real.log_pow] at hlog

private lemma isBigO_log_sq_of_nat_log2_sq (f p : ℕ → ℕ)
    (h : ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ C * Nat.log 2 (p n) ^ 2) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (f n : ℝ))
      (fun n : ℕ => (Real.log (p n : ℝ)) ^ 2) := by
  rcases h with ⟨C, N, hCN⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_sq_pos : (0 : ℝ) < (Real.log 2) ^ 2 := pow_pos hlog2_pos 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ) / (Real.log 2) ^ 2, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (f n)),
    abs_of_nonneg (pow_nonneg (by linarith [nat_log2_mul_log2_le_log (p n), mul_nonneg (Nat.cast_nonneg (Nat.log 2 (p n))) (le_of_lt hlog2_pos)]) 2)]
  have hleR := (Nat.cast_le (α := ℝ)).mpr (hCN n hn)
  push_cast at hleR
  have hlog_le : (Nat.log 2 (p n) : ℝ) * Real.log 2 ≤ Real.log (p n : ℝ) :=
    nat_log2_mul_log2_le_log (p n)
  have hnonneg_l : 0 ≤ (Nat.log 2 (p n) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hlog2_pos)
  have hsq_le : ((Nat.log 2 (p n) : ℝ) * Real.log 2) ^ 2 ≤ (Real.log (p n : ℝ)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le hnonneg_l
    have h2 := mul_le_mul_of_nonneg_right hlog_le (le_trans hnonneg_l hlog_le)
    have s1 : ((Nat.log 2 (p n) : ℝ) * Real.log 2) ^ 2 =
        ((Nat.log 2 (p n) : ℝ) * Real.log 2) * ((Nat.log 2 (p n) : ℝ) * Real.log 2) := sq _
    have s2 : (Real.log (p n : ℝ)) ^ 2 = Real.log (p n : ℝ) * Real.log (p n : ℝ) := sq _
    linarith
  refine le_of_mul_le_mul_right ?_ hlog2_sq_pos
  have hstep1 : (f n : ℝ) * (Real.log 2) ^ 2 ≤
      (C : ℝ) * ((Nat.log 2 (p n) : ℝ) * Real.log 2) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hleR (le_of_lt hlog2_sq_pos)
    have hr : (C : ℝ) * (Nat.log 2 (p n) : ℝ) ^ 2 * (Real.log 2) ^ 2 =
        (C : ℝ) * ((Nat.log 2 (p n) : ℝ) * Real.log 2) ^ 2 := by ring
    linarith
  have hstep2 : (C : ℝ) * ((Nat.log 2 (p n) : ℝ) * Real.log 2) ^ 2 ≤
      (C : ℝ) * (Real.log (p n : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg C)
  have hrhs : (C : ℝ) / (Real.log 2) ^ 2 * (Real.log (p n : ℝ)) ^ 2 * (Real.log 2) ^ 2 =
      (C : ℝ) * (Real.log (p n : ℝ)) ^ 2 := by
    calc (C : ℝ) / (Real.log 2) ^ 2 * (Real.log (p n : ℝ)) ^ 2 * (Real.log 2) ^ 2
        = ((C : ℝ) / (Real.log 2) ^ 2 * (Real.log 2) ^ 2) * (Real.log (p n : ℝ)) ^ 2 := by ring
      _ = (C : ℝ) * (Real.log (p n : ℝ)) ^ 2 := by rw [div_mul_cancel₀ _ (ne_of_gt hlog2_sq_pos)]
  linarith

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  unfold OMA.R_CramerConjecture_cramer_conjecture_R2.H1
  exact isBigO_log_sq_of_nat_log2_sq _ _
