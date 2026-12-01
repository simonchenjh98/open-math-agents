import OMAReductions.R_oeis_a294647_R1

-- Step oeis-a294647.R1.H1: hypothesis H1 of reduction oeis-a294647.R1
-- Credit: @simonchenjh98

private lemma tendsto_one_half (s : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * ((s n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| < 2 * ((n : ℕ) : ℤ)) :
    Filter.Tendsto (fun n : ℕ => (s n : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set k : ℕ := Nat.ceil (1 / ε)
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hk_int := hN₀ n hn0
  have h1eps : 1 / ε ≤ (k : ℝ) := Nat.le_ceil (1 / ε)
  have hk1 : (1 : ℝ) / ε < (k : ℝ) + 1 := by linarith
  have hkeps : 1 < ((k : ℝ) + 1) * ε := by
    have hmul : (1 / ε) * ε < ((k : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hk1 hε
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
  have hZ1 : -(2 * (n : ℤ)) < ((k : ℤ) + 1) * (2 * (s n : ℤ) - (n : ℤ)) ∧
      ((k : ℤ) + 1) * (2 * (s n : ℤ) - (n : ℤ)) < 2 * (n : ℤ) := by
    have hposk : (0 : ℤ) < (k : ℤ) + 1 := by omega
    have habs : |((k : ℤ) + 1) * (2 * (s n : ℤ) - (n : ℤ))| < 2 * (n : ℤ) := by
      rw [abs_mul, abs_of_pos hposk]
      simpa [one_mul] using hk_int
    exact abs_lt.mp habs
  have hR1 : -(2 * (n : ℝ)) < ((k : ℝ) + 1) * (2 * (s n : ℝ) - (n : ℝ)) := by
    have hcast : ((-(2 * (n : ℤ)) : ℤ) : ℝ) <
        ((((k : ℤ) + 1) * (2 * (s n : ℤ) - (n : ℤ)) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.1
    push_cast at hcast
    exact hcast
  have hR2 : ((k : ℝ) + 1) * (2 * (s n : ℝ) - (n : ℝ)) < 2 * (n : ℝ) := by
    have hcast : ((((k : ℤ) + 1) * (2 * (s n : ℤ) - (n : ℤ)) : ℤ) : ℝ) <
        ((2 * (n : ℤ) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.2
    push_cast at hcast
    exact hcast
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2n_lt : 2 * (n : ℝ) < ((k : ℝ) + 1) * (ε * (2 * (n : ℝ))) := by
    have hm := mul_lt_mul_of_pos_right hkeps h2n
    rw [one_mul, mul_assoc] at hm
    exact hm
  have hbound : |2 * (s n : ℝ) - (n : ℝ)| < ε * (2 * (n : ℝ)) := by
    rw [abs_lt]
    constructor
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      rw [mul_neg]
      linarith
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      linarith
  rw [Real.dist_eq]
  have hdiff : (s n : ℝ) / (n : ℝ) - 1 / 2 = (2 * (s n : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by
    apply mul_right_cancel₀ (ne_of_gt h2n)
    calc ((s n : ℝ) / (n : ℝ) - 1 / 2) * (2 * (n : ℝ))
        = 2 * ((s n : ℝ) / (n : ℝ) * (n : ℝ)) - (n : ℝ) := by ring
      _ = 2 * (s n : ℝ) - (n : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hnR)]
      _ = (2 * (s n : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * (2 * (n : ℝ)) :=
          (div_mul_cancel₀ _ (ne_of_gt h2n)).symm
  rw [hdiff, abs_div, abs_of_pos h2n, div_lt_iff₀ h2n]
  exact hbound

theorem OMA.solution : OMA.R_oeis_a294647_R1.H1 := by
  unfold OMA.R_oeis_a294647_R1.H1
  intro h a ha
  exact tendsto_one_half _ (h a ha)
