import OMAReductions.R_Erdos660_erdos_660_R2

-- Step Erdos660.erdos_660.R2.H1: hypothesis H1 of reduction Erdos660.erdos_660.R2
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R2.H1 := by
  unfold OMA.R_Erdos660_erdos_660_R2.H1
  intro h ε hε
  set k : ℕ := Nat.ceil (1 / ε)
  have h1eps : 1 / ε ≤ (k : ℝ) := Nat.le_ceil (1 / ε)
  have hk1 : (1 : ℝ) / ε < (k : ℝ) + 1 := by linarith
  have hkeps : 1 < ((k : ℝ) + 1) * ε := by
    have hmul : (1 / ε) * ε < ((k : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hk1 hε
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
  have hcoeff : (1 - ε) * ((k : ℝ) + 1) ≤ (k : ℝ) := by
    have hring : (1 - ε) * ((k : ℝ) + 1) = (k : ℝ) + 1 - ((k : ℝ) + 1) * ε := by ring
    linarith
  have h2kpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  refine (h k).mono fun n hn P hcard hpoly => ?_
  have hR := (Nat.cast_le (α := ℝ)).mpr (hn P hcard hpoly)
  push_cast at hR
  refine le_of_mul_le_mul_left ?_ h2kpos
  have hlhs : 2 * ((k : ℝ) + 1) * ((1 - ε) * ((n : ℝ) / 2)) =
      ((1 - ε) * ((k : ℝ) + 1)) * (n : ℝ) := by ring
  have hmid : ((1 - ε) * ((k : ℝ) + 1)) * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
  rw [hlhs]
  exact le_trans hmid hR
