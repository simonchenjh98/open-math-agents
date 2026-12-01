import OMAReductions.R_mo_499750_R2_H2_R1

theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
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
  have hlog32 : (5 / 2 : ℝ) ≤ Real.log (32 : ℝ) := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    norm_num
    linarith
  have hloga_ge : (5 / 2 : ℝ) ≤ Real.log a :=
    le_trans hlog32 (Real.log_le_log (by norm_num : (0 : ℝ) < 32) ha)
  have hlogb_ge : (5 / 2 : ℝ) ≤ Real.log b :=
    le_trans hloga_ge (Real.log_le_log ha_pos hab)
  have hda : (0 : ℝ) < Real.log a - 11 / 10 := by linarith
  have hdb : (0 : ℝ) < Real.log b - 11 / 10 := by linarith
  rw [div_le_div_iff₀ hda hdb]
  have hba_log : a * (Real.log b - Real.log a) ≤ b - a := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ha_pos.le
    have h3 : a * (b / a - 1) = b - a := by
      field_simp [ha_pos.ne']
    linarith
  have hdiff_nn : (0 : ℝ) ≤ b - a := by linarith
  have hfactor : (1 : ℝ) ≤ Real.log a - 11 / 10 := by linarith
  have hmul : (b - a) * 1 ≤ (b - a) * (Real.log a - 11 / 10) :=
    mul_le_mul_of_nonneg_left hfactor hdiff_nn
  have hid : b * (Real.log a - 11 / 10) - a * (Real.log b - 11 / 10) =
      (b - a) * (Real.log a - 11 / 10) - a * (Real.log b - Real.log a) := by ring
  linarith
