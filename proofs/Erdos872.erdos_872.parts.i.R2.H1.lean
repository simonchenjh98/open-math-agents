import OMAReductions.R_Erdos872_erdos_872_parts_i_R2

-- Step Erdos872.erdos_872.parts.i.R2.H1: hypothesis H1 of reduction Erdos872.erdos_872.parts.i.R2
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos872_erdos_872_parts_i_R2.H1 := by
  unfold OMA.R_Erdos872_erdos_872_parts_i_R2.H1
  rintro ⟨k, hk, hev⟩
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨(1 : ℝ) / (k : ℝ), div_pos one_pos hk0, hev.mono fun n hn => ?_⟩
  have hnR := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at hnR
  change (1 : ℝ) / (k : ℝ) * (n : ℝ) ≤ _
  refine le_of_mul_le_mul_left ?_ hk0
  have heq : (k : ℝ) * ((1 : ℝ) / (k : ℝ) * (n : ℝ)) = (n : ℝ) := by
    calc (k : ℝ) * ((1 : ℝ) / (k : ℝ) * (n : ℝ))
        = ((1 : ℝ) / (k : ℝ) * (k : ℝ)) * (n : ℝ) := by ring
      _ = 1 * (n : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hk0)]
      _ = (n : ℝ) := one_mul _
  rw [heq]
  exact hnR
