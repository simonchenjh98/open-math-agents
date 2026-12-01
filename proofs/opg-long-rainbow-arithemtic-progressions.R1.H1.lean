import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1

-- Step opg-long-rainbow-arithemtic-progressions.R1.H1: hypothesis H1 of reduction opg-long-rainbow-arithemtic-progressions.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  unfold OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1
  rintro ⟨a, b, ha, hbound⟩
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  refine ⟨(1 : ℝ) / (a : ℝ), (b : ℝ) + 1, div_pos one_pos ha0, hb0, fun k hk => ?_⟩
  rcases hbound k hk with ⟨hlow, hhigh⟩
  constructor
  · have hlowR := (Nat.cast_le (α := ℝ)).mpr hlow
    push_cast at hlowR
    refine le_of_mul_le_mul_left ?_ ha0
    have heq : (a : ℝ) * ((1 : ℝ) / (a : ℝ) * (k : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
      calc (a : ℝ) * ((1 : ℝ) / (a : ℝ) * (k : ℝ) ^ 2)
          = ((1 : ℝ) / (a : ℝ) * (a : ℝ)) * (k : ℝ) ^ 2 := by ring
        _ = 1 * (k : ℝ) ^ 2 := by rw [div_mul_cancel₀ _ (ne_of_gt ha0)]
        _ = (k : ℝ) ^ 2 := one_mul _
    rw [heq]
    exact hlowR
  · have hhighR := (Nat.cast_le (α := ℝ)).mpr hhigh
    push_cast at hhighR
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := pow_nonneg (Nat.cast_nonneg k) 2
    have hstep : (b : ℝ) * (k : ℝ) ^ 2 ≤ ((b : ℝ) + 1) * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hk2
    exact le_trans hhighR hstep
