import OMAReductions.R_oeis_a146304_R1

-- Step oeis-a146304.R1.H1: hypothesis H1 of reduction oeis-a146304.R1
-- Credit: @simonchenjh98

private lemma isBigO_of_nat_bound (f : ℕ → ℕ)
    (h : ∃ C N : ℕ, ∀ n ≥ N, f n ≤ C * n ^ (n - 1)) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (f n : ℝ)) (fun n : ℕ => (n : ℝ) ^ (n - 1)) := by
  rcases h with ⟨C, N, hCN⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (f n)),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) (n - 1))]
  have hle : ((f n : ℕ) : ℝ) ≤ ((C * n ^ (n - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hCN n hn)
  push_cast at hle
  exact hle

theorem OMA.solution : OMA.R_oeis_a146304_R1.H1 := by
  unfold OMA.R_oeis_a146304_R1.H1
  exact isBigO_of_nat_bound _
