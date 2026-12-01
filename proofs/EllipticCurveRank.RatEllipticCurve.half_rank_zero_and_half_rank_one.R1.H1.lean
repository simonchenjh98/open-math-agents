import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1

-- Step EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one.R1.H1: hypothesis H1 of reduction EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one.R1
-- Credit: @simonchenjh98

private lemma tendsto_ratio_one_half (s d : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ H ≥ N,
      ((k : ℤ) + 1) * |2 * ((s H : ℕ) : ℤ) - 1 * ((d H : ℕ) : ℤ)| < 2 * ((d H : ℕ) : ℤ)) :
    Filter.Tendsto (fun H : ℕ => (s H : ℝ) / (d H : ℝ)) Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set k : ℕ := Nat.ceil (1 / ε)
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨N₀, fun H hH => ?_⟩
  have hk_int := hN₀ H hH
  have hposk : (0 : ℤ) < (k : ℤ) + 1 := by omega
  have hnonneg : (0 : ℤ) ≤ ((k : ℤ) + 1) * |2 * ((s H : ℕ) : ℤ) - 1 * ((d H : ℕ) : ℤ)| :=
    mul_nonneg (le_of_lt hposk) (abs_nonneg _)
  have hdZ : (0 : ℤ) < (d H : ℤ) := by linarith
  have hdR : (0 : ℝ) < (d H : ℝ) := by exact_mod_cast hdZ
  have h2d : (0 : ℝ) < 2 * (d H : ℝ) := by linarith
  have h1eps : 1 / ε ≤ (k : ℝ) := Nat.le_ceil (1 / ε)
  have hk1 : (1 : ℝ) / ε < (k : ℝ) + 1 := by linarith
  have hkeps : 1 < ((k : ℝ) + 1) * ε := by
    have hmul : (1 / ε) * ε < ((k : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hk1 hε
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
  have hZ1 : -(2 * (d H : ℤ)) < ((k : ℤ) + 1) * (2 * (s H : ℤ) - (d H : ℤ)) ∧
      ((k : ℤ) + 1) * (2 * (s H : ℤ) - (d H : ℤ)) < 2 * (d H : ℤ) := by
    have habs : |((k : ℤ) + 1) * (2 * (s H : ℤ) - (d H : ℤ))| < 2 * (d H : ℤ) := by
      rw [abs_mul, abs_of_pos hposk]
      simpa [one_mul] using hk_int
    exact abs_lt.mp habs
  have hR1 : -(2 * (d H : ℝ)) < ((k : ℝ) + 1) * (2 * (s H : ℝ) - (d H : ℝ)) := by
    have hcast : ((-(2 * (d H : ℤ)) : ℤ) : ℝ) <
        ((((k : ℤ) + 1) * (2 * (s H : ℤ) - (d H : ℤ)) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.1
    push_cast at hcast
    exact hcast
  have hR2 : ((k : ℝ) + 1) * (2 * (s H : ℝ) - (d H : ℝ)) < 2 * (d H : ℝ) := by
    have hcast : ((((k : ℤ) + 1) * (2 * (s H : ℤ) - (d H : ℤ)) : ℤ) : ℝ) <
        ((2 * (d H : ℤ) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.2
    push_cast at hcast
    exact hcast
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2d_lt : 2 * (d H : ℝ) < ((k : ℝ) + 1) * (ε * (2 * (d H : ℝ))) := by
    have hm := mul_lt_mul_of_pos_right hkeps h2d
    rw [one_mul, mul_assoc] at hm
    exact hm
  have hbound : |2 * (s H : ℝ) - (d H : ℝ)| < ε * (2 * (d H : ℝ)) := by
    rw [abs_lt]
    constructor
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      rw [mul_neg]
      linarith
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      linarith
  rw [Real.dist_eq]
  have hdiff : (s H : ℝ) / (d H : ℝ) - 1 / 2 = (2 * (s H : ℝ) - (d H : ℝ)) / (2 * (d H : ℝ)) := by
    apply mul_right_cancel₀ (ne_of_gt h2d)
    calc ((s H : ℝ) / (d H : ℝ) - 1 / 2) * (2 * (d H : ℝ))
        = 2 * ((s H : ℝ) / (d H : ℝ) * (d H : ℝ)) - (d H : ℝ) := by ring
      _ = 2 * (s H : ℝ) - (d H : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hdR)]
      _ = (2 * (s H : ℝ) - (d H : ℝ)) / (2 * (d H : ℝ)) * (2 * (d H : ℝ)) :=
          (div_mul_cancel₀ _ (ne_of_gt h2d)).symm
  rw [hdiff, abs_div, abs_of_pos h2d, div_lt_iff₀ h2d]
  exact hbound

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1.H1 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1.H1
  intro h r hr
  exact tendsto_ratio_one_half _ _ (h r hr)
