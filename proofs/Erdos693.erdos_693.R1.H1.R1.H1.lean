import OMAReductions.R_Erdos693_erdos_693_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R1_H1_R1.H1 := by
  intro h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 3] with n hn hn3
  obtain ⟨B, hB3, hBlog, hgrid⟩ := hn
  refine ⟨B, hB3, ?_, ?_⟩
  · have hn_ne : n ≠ 0 := by omega
    have hpow : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 hn_ne
    have hpow_r : ((3 : ℝ) ^ Nat.log 3 n) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ Nat.log 3 n := by positivity
    have hlog_le : ((Nat.log 3 n : ℕ) : ℝ) * Real.log 3 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hpow_pos hpow_r
      rwa [Real.log_pow] at h1
    have hlog3_ge : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
      have hexp : Real.exp 1 ≤ (3 : ℝ) := by
        have h1 := Real.exp_one_lt_d9
        linarith
      have h2 := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h2
    have hnatlog_le : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
      have hnn : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
      have hmul : (Nat.log 3 n : ℝ) * 1 ≤ (Nat.log 3 n : ℝ) * Real.log 3 :=
        mul_le_mul_of_nonneg_left hlog3_ge hnn
      linarith
    have hB_r : (B : ℝ) ≤ ((Nat.log 3 n : ℝ)) ^ C := by exact_mod_cast hBlog
    exact hB_r.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_le C)
  · intro m hmB hmdiv hmle
    obtain ⟨t, rfl⟩ := hmB
    have hstep1 : (B + 1) * (n + 1) ≤ B * t := by
      have hle_div : B + 1 ≤ B * t / (n + 1) := by omega
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp hle_div
    obtain ⟨q, d, hq_pos, hq_lt, hd_gt, hd_le, hlt_qd, hle_qd⟩ := hgrid t hstep1 hmle
    refine ⟨q, hq_pos, hq_lt, ?_⟩
    have hdiv_lt : B * t / q < d := by
      rw [Nat.div_lt_iff_lt_mul hq_pos, mul_comm]
      exact hlt_qd
    have hd_le_div : d ≤ (B * t + B) / q := by
      rw [Nat.le_div_iff_mul_le hq_pos, mul_comm]
      exact hle_qd
    exact lt_of_lt_of_le (max_lt hd_gt hdiv_lt) (le_min hd_le hd_le_div)
