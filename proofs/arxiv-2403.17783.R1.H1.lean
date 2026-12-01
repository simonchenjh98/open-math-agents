import OMAReductions.R_arxiv_2403_17783_R1

-- Step arxiv-2403.17783.R1.H1: hypothesis H1 of reduction arxiv-2403.17783.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_arxiv_2403_17783_R1.H1 := by
  unfold OMA.R_arxiv_2403_17783_R1.H1
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt (C : ℝ), ?_⟩
  intro n hn G hqp S x hinter
  have hsqN := hC n hn G hqp S x hinter
  have hsqR := (Nat.cast_le (α := ℝ)).mpr hsqN
  push_cast at hsqR
  set A : ℝ := (S.card : ℝ)
  set B : ℝ := Real.sqrt (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt (n : ℝ)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hBsq : B ^ 2 = (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) ^ 2 * (n : ℝ) := by
    dsimp only [B]
    have h1 : Real.sqrt (C : ℝ) ^ 2 = (C : ℝ) := Real.sq_sqrt (Nat.cast_nonneg C)
    have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt (n : ℝ)) ^ 2
        = Real.sqrt (C : ℝ) ^ 2 * (Nat.card (MulAction.stabilizer G x) : ℝ) ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
      _ = (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) ^ 2 * (n : ℝ) := by rw [h1, h2]
  have hAB : A ^ 2 ≤ B ^ 2 := by
    rw [hBsq]
    exact hsqR
  by_contra hlt
  push_neg at hlt
  have hApos : 0 < A := lt_of_le_of_lt hB_nonneg hlt
  have hm1 : B * B ≤ B * A := mul_le_mul_of_nonneg_left (le_of_lt hlt) hB_nonneg
  have hm2 : B * A < A * A := mul_lt_mul_of_pos_right hlt hApos
  have hsq1 : B ^ 2 = B * B := sq B
  have hsq2 : A ^ 2 = A * A := sq A
  linarith
