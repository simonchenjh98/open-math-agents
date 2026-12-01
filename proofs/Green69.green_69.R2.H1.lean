import OMAReductions.R_Green69_green_69_R2

-- Step Green69.green_69.R2.H1: hypothesis H1 of reduction Green69.green_69.R2
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Green69_green_69_R2.H1 := by
  unfold OMA.R_Green69_green_69_R2.H1
  intro h k δ hδ
  set a : ℕ := Nat.ceil (1 / δ)
  have ha_ge : 1 / δ ≤ (a : ℝ) := Nat.le_ceil (1 / δ)
  have ha1_ge : 1 / δ ≤ (a : ℝ) + 1 := by linarith
  have haδ : 1 ≤ ((a : ℝ) + 1) * δ := by
    have hm := mul_le_mul_of_nonneg_right ha1_ge (le_of_lt hδ)
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at hm
  obtain ⟨m, hm⟩ := h k a
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨(1 : ℝ) / ((m : ℝ) + 1), div_pos one_pos hm1_pos, fun A hline hpairs => ?_⟩
  have hA2_R : ((A.card ^ 2 : ℕ) : ℝ) ≤ (((a + 1) * Green69.numPairsWithThird A : ℕ) : ℝ) := by
    push_cast
    have h1 : (A.card : ℝ) ^ 2 ≤ (((a : ℝ) + 1) * δ) * (A.card : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right haδ (pow_nonneg (Nat.cast_nonneg A.card) 2)
      rwa [one_mul] at hmul
    have h2 : ((a : ℝ) + 1) * (δ * (A.card : ℝ) ^ 2) ≤
        ((a : ℝ) + 1) * (Green69.numPairsWithThird A : ℝ) :=
      mul_le_mul_of_nonneg_left hpairs (by positivity)
    have hassoc : (((a : ℝ) + 1) * δ) * (A.card : ℝ) ^ 2 =
        ((a : ℝ) + 1) * (δ * (A.card : ℝ) ^ 2) := by ring
    linarith
  have hA2 : A.card ^ 2 ≤ (a + 1) * Green69.numPairsWithThird A := (Nat.cast_le (α := ℝ)).mp hA2_R
  obtain ⟨S, hSA, hcard, hcubic⟩ := hm A hline hA2
  refine ⟨S, hSA, ?_, hcubic⟩
  have hcardR := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hcardR
  refine le_of_mul_le_mul_left ?_ hm1_pos
  have heq : ((m : ℝ) + 1) * ((1 : ℝ) / ((m : ℝ) + 1) * (A.card : ℝ)) = (A.card : ℝ) := by
    calc ((m : ℝ) + 1) * ((1 : ℝ) / ((m : ℝ) + 1) * (A.card : ℝ))
        = ((1 : ℝ) / ((m : ℝ) + 1) * ((m : ℝ) + 1)) * (A.card : ℝ) := by ring
      _ = 1 * (A.card : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hm1_pos)]
      _ = (A.card : ℝ) := one_mul _
  rw [heq]
  exact hcardR
