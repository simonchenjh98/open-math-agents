import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3

-- Step MeynielConjecture.meyniel_conjecture.R3.H1: hypothesis H1 of reduction MeynielConjecture.meyniel_conjecture.R3
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R3.H1 := by
  unfold OMA.R_MeynielConjecture_meyniel_conjecture_R3.H1
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
  intro V _ G hconn
  have hsqR := (Nat.cast_le (α := ℝ)).mpr (hC V G hconn)
  push_cast at hsqR
  set A : ℝ := (MeynielConjecture.copNumber G : ℝ)
  set B : ℝ := ((C : ℝ) + 1) * Real.sqrt (Fintype.card V : ℝ)
  have hB_nonneg : 0 ≤ B := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hC_le : (C : ℝ) ≤ ((C : ℝ) + 1) ^ 2 := by
    have hsq0 : (0 : ℝ) ≤ (C : ℝ) ^ 2 := pow_nonneg (Nat.cast_nonneg C) 2
    have hexp : ((C : ℝ) + 1) ^ 2 = (C : ℝ) ^ 2 + 2 * (C : ℝ) + 1 := by ring
    linarith
  have hBsq : B ^ 2 = ((C : ℝ) + 1) ^ 2 * (Fintype.card V : ℝ) := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hAB : A ^ 2 ≤ B ^ 2 := by
    rw [hBsq]
    exact le_trans hsqR (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _))
  by_contra hlt
  push_neg at hlt
  have hApos : 0 < A := lt_of_le_of_lt hB_nonneg hlt
  have hm1 : B * B ≤ B * A := mul_le_mul_of_nonneg_left (le_of_lt hlt) hB_nonneg
  have hm2 : B * A < A * A := mul_lt_mul_of_pos_right hlt hApos
  have hsq1 : B ^ 2 = B * B := sq B
  have hsq2 : A ^ 2 = A * A := sq A
  linarith
