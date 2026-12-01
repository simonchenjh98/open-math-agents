import OMAReductions.R_mse_997604_R1_H1_R1

theorem OMA.solution : OMA.R_mse_997604_R1_H1_R1.H1 := by
  intro a b ha hab
  have ha_pos : (0 : ℝ) < a := by linarith
  have hb_pos : (0 : ℝ) < b := by linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
    have hexp : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℕ) := by
      have h1 := Real.exp_one_lt_d9
      norm_num
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) hexp
    rw [Real.log_exp, Real.log_pow] at h2
    norm_num at h2
    linarith
  have hloga_ge : (1 / 2 : ℝ) ≤ Real.log a :=
    le_trans hlog2_ge (Real.log_le_log (by norm_num : (0 : ℝ) < 2) ha)
  have hloga_pos : (0 : ℝ) < Real.log a := by linarith
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha_pos hab
  have hdiv_le : b / (160 * Real.log b) ≤ b / (160 * Real.log a) :=
    div_le_div_of_nonneg_left hb_pos.le (by positivity) (by linarith)
  have hdiff_le : (b - a) / (160 * Real.log a) ≤ (b - a) / 80 := by
    have hnn : (0 : ℝ) ≤ b - a := by linarith
    exact div_le_div_of_nonneg_left hnn (by norm_num : (0 : ℝ) < 80) (by linarith)
  have hsub_eq : b / (160 * Real.log a) - a / (160 * Real.log a) =
      (b - a) / (160 * Real.log a) := (sub_div b a (160 * Real.log a)).symm
  linarith
