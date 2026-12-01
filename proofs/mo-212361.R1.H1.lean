import OMAReductions.R_mo_212361_R1

-- Step mo-212361.R1.H1: hypothesis H1 of reduction mo-212361.R1
-- Credit: @simonchenjh98

private lemma tendsto_one_over_24_pow4 (f : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |24 * ((f n : ℕ) : ℤ) - 1 * (n : ℤ) ^ 4| < 24 * (n : ℤ) ^ 4) :
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ 4) Filter.atTop (nhds (1 / 24 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set k : ℕ := Nat.ceil (1 / ε)
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hnR 4
  have h24n4 : (0 : ℝ) < 24 * (n : ℝ) ^ 4 := by linarith
  have hk_int := hN₀ n hn0
  have h1eps : 1 / ε ≤ (k : ℝ) := Nat.le_ceil (1 / ε)
  have hk1 : (1 : ℝ) / ε < (k : ℝ) + 1 := by linarith
  have hkeps : 1 < ((k : ℝ) + 1) * ε := by
    have hmul : (1 / ε) * ε < ((k : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hk1 hε
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
  have hZ1 : -(24 * (n : ℤ) ^ 4) < ((k : ℤ) + 1) * (24 * (f n : ℤ) - (n : ℤ) ^ 4) ∧
      ((k : ℤ) + 1) * (24 * (f n : ℤ) - (n : ℤ) ^ 4) < 24 * (n : ℤ) ^ 4 := by
    have hposk : (0 : ℤ) < (k : ℤ) + 1 := by omega
    have habs : |((k : ℤ) + 1) * (24 * (f n : ℤ) - (n : ℤ) ^ 4)| < 24 * (n : ℤ) ^ 4 := by
      rw [abs_mul, abs_of_pos hposk]
      simpa [one_mul] using hk_int
    exact abs_lt.mp habs
  have hR1 : -(24 * (n : ℝ) ^ 4) < ((k : ℝ) + 1) * (24 * (f n : ℝ) - (n : ℝ) ^ 4) := by
    have hcast : ((-(24 * (n : ℤ) ^ 4) : ℤ) : ℝ) <
        ((((k : ℤ) + 1) * (24 * (f n : ℤ) - (n : ℤ) ^ 4) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.1
    push_cast at hcast
    exact hcast
  have hR2 : ((k : ℝ) + 1) * (24 * (f n : ℝ) - (n : ℝ) ^ 4) < 24 * (n : ℝ) ^ 4 := by
    have hcast : ((((k : ℤ) + 1) * (24 * (f n : ℤ) - (n : ℤ) ^ 4) : ℤ) : ℝ) <
        ((24 * (n : ℤ) ^ 4 : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.2
    push_cast at hcast
    exact hcast
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h24n4_lt : 24 * (n : ℝ) ^ 4 < ((k : ℝ) + 1) * (ε * (24 * (n : ℝ) ^ 4)) := by
    have hm := mul_lt_mul_of_pos_right hkeps h24n4
    rw [one_mul, mul_assoc] at hm
    exact hm
  have hbound : |24 * (f n : ℝ) - (n : ℝ) ^ 4| < ε * (24 * (n : ℝ) ^ 4) := by
    rw [abs_lt]
    constructor
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      rw [mul_neg]
      linarith
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      linarith
  rw [Real.dist_eq]
  have hdiff : (f n : ℝ) / (n : ℝ) ^ 4 - 1 / 24 =
      (24 * (f n : ℝ) - (n : ℝ) ^ 4) / (24 * (n : ℝ) ^ 4) := by
    apply mul_right_cancel₀ (ne_of_gt h24n4)
    calc ((f n : ℝ) / (n : ℝ) ^ 4 - 1 / 24) * (24 * (n : ℝ) ^ 4)
        = 24 * ((f n : ℝ) / (n : ℝ) ^ 4 * (n : ℝ) ^ 4) - (n : ℝ) ^ 4 := by ring
      _ = 24 * (f n : ℝ) - (n : ℝ) ^ 4 := by rw [div_mul_cancel₀ _ (ne_of_gt hn4)]
      _ = (24 * (f n : ℝ) - (n : ℝ) ^ 4) / (24 * (n : ℝ) ^ 4) * (24 * (n : ℝ) ^ 4) :=
          (div_mul_cancel₀ _ (ne_of_gt h24n4)).symm
  rw [hdiff, abs_div, abs_of_pos h24n4, div_lt_iff₀ h24n4]
  exact hbound

theorem OMA.solution : OMA.R_mo_212361_R1.H1 := by
  unfold OMA.R_mo_212361_R1.H1
  exact tendsto_one_over_24_pow4 _
