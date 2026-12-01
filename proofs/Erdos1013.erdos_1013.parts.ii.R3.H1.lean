import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R3

-- Step Erdos1013.erdos_1013.parts.ii.R3.H1: hypothesis H1 of reduction Erdos1013.erdos_1013.parts.ii.R3
-- Credit: @simonchenjh98

private lemma tendsto_ratio_one (hseq : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ j ≥ N,
      ((k : ℤ) + 1) * |1 * ((hseq (j + 1) : ℕ) : ℤ) - 1 * ((hseq j : ℕ) : ℤ)| < 1 * ((hseq j : ℕ) : ℤ)) :
    Filter.Tendsto (fun k : ℕ => (hseq (k + 1) : ℝ) / (hseq k : ℝ)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set k : ℕ := Nat.ceil (1 / ε)
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨N₀, fun j hj => ?_⟩
  have hk_int := hN₀ j hj
  have hposk : (0 : ℤ) < (k : ℤ) + 1 := by omega
  have hnonneg : (0 : ℤ) ≤ ((k : ℤ) + 1) * |1 * ((hseq (j + 1) : ℕ) : ℤ) - 1 * ((hseq j : ℕ) : ℤ)| :=
    mul_nonneg (le_of_lt hposk) (abs_nonneg _)
  have hjZ : (0 : ℤ) < (hseq j : ℤ) := by linarith
  have hjR : (0 : ℝ) < (hseq j : ℝ) := by exact_mod_cast hjZ
  have h1eps : 1 / ε ≤ (k : ℝ) := Nat.le_ceil (1 / ε)
  have hk1 : (1 : ℝ) / ε < (k : ℝ) + 1 := by linarith
  have hkeps : 1 < ((k : ℝ) + 1) * ε := by
    have hmul : (1 / ε) * ε < ((k : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hk1 hε
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
  have hZ1 : -(hseq j : ℤ) < ((k : ℤ) + 1) * ((hseq (j + 1) : ℤ) - (hseq j : ℤ)) ∧
      ((k : ℤ) + 1) * ((hseq (j + 1) : ℤ) - (hseq j : ℤ)) < (hseq j : ℤ) := by
    have habs : |((k : ℤ) + 1) * ((hseq (j + 1) : ℤ) - (hseq j : ℤ))| < (hseq j : ℤ) := by
      rw [abs_mul, abs_of_pos hposk]
      simpa [one_mul] using hk_int
    exact abs_lt.mp habs
  have hR1 : -(hseq j : ℝ) < ((k : ℝ) + 1) * ((hseq (j + 1) : ℝ) - (hseq j : ℝ)) := by
    have hcast : ((-(hseq j : ℤ) : ℤ) : ℝ) <
        ((((k : ℤ) + 1) * ((hseq (j + 1) : ℤ) - (hseq j : ℤ)) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.1
    push_cast at hcast
    exact hcast
  have hR2 : ((k : ℝ) + 1) * ((hseq (j + 1) : ℝ) - (hseq j : ℝ)) < (hseq j : ℝ) := by
    have hcast : ((((k : ℤ) + 1) * ((hseq (j + 1) : ℤ) - (hseq j : ℤ)) : ℤ) : ℝ) <
        ((hseq j : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.2
    push_cast at hcast
    exact hcast
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hj_lt : (hseq j : ℝ) < ((k : ℝ) + 1) * (ε * (hseq j : ℝ)) := by
    have hm := mul_lt_mul_of_pos_right hkeps hjR
    rw [one_mul, mul_assoc] at hm
    exact hm
  have hbound : |(hseq (j + 1) : ℝ) - (hseq j : ℝ)| < ε * (hseq j : ℝ) := by
    rw [abs_lt]
    constructor
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      rw [mul_neg]
      linarith
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      linarith
  rw [Real.dist_eq]
  have hdiff : (hseq (j + 1) : ℝ) / (hseq j : ℝ) - 1 =
      ((hseq (j + 1) : ℝ) - (hseq j : ℝ)) / (hseq j : ℝ) := by
    apply mul_right_cancel₀ (ne_of_gt hjR)
    calc ((hseq (j + 1) : ℝ) / (hseq j : ℝ) - 1) * (hseq j : ℝ)
        = (hseq (j + 1) : ℝ) / (hseq j : ℝ) * (hseq j : ℝ) - (hseq j : ℝ) := by ring
      _ = (hseq (j + 1) : ℝ) - (hseq j : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hjR)]
      _ = ((hseq (j + 1) : ℝ) - (hseq j : ℝ)) / (hseq j : ℝ) * (hseq j : ℝ) :=
          (div_mul_cancel₀ _ (ne_of_gt hjR)).symm
  rw [hdiff, abs_div, abs_of_pos hjR, div_lt_iff₀ hjR]
  exact hbound

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H1 := by
  unfold OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H1
  exact tendsto_ratio_one _
