import OMAReductions.R_Erdos579_erdos_579_R2

-- Step Erdos579.erdos_579.R2.H1: hypothesis H1 of reduction Erdos579.erdos_579.R2
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2.H1 := by
  unfold OMA.R_Erdos579_erdos_579_R2.H1
  intro h δ hδ
  set m : ℕ := max 1 (Nat.ceil (1 / δ))
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm_ge : 1 / δ ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil (1 / δ)) (Nat.cast_le.mpr (le_max_right _ _))
  have hmδ : 1 ≤ (m : ℝ) * δ := by
    have hm := mul_le_mul_of_nonneg_right hm_ge (le_of_lt hδ)
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at hm
  obtain ⟨k, hk, hev⟩ := h m hm_pos
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨(1 : ℝ) / (k : ℝ), div_pos one_pos hk0, hev.mono fun n hn G hfree hedge => ?_⟩
  have hn2_R : ((n ^ 2 : ℕ) : ℝ) ≤ ((m * G.edgeFinset.card : ℕ) : ℝ) := by
    push_cast
    have h1 : (n : ℝ) ^ 2 ≤ ((m : ℝ) * δ) * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hmδ (pow_nonneg (Nat.cast_nonneg n) 2)
      rwa [one_mul] at hmul
    have h2 : (m : ℝ) * (δ * (n : ℝ) ^ 2) ≤ (m : ℝ) * (G.edgeFinset.card : ℝ) :=
      mul_le_mul_of_nonneg_left hedge (Nat.cast_nonneg m)
    have hassoc : ((m : ℝ) * δ) * (n : ℝ) ^ 2 = (m : ℝ) * (δ * (n : ℝ) ^ 2) := by ring
    linarith
  have hn2 : n ^ 2 ≤ m * G.edgeFinset.card := (Nat.cast_le (α := ℝ)).mp hn2_R
  have hind := hn G hfree hn2
  have hindR := (Nat.cast_le (α := ℝ)).mpr hind
  push_cast at hindR
  refine le_of_mul_le_mul_left ?_ hk0
  have heq : (k : ℝ) * ((1 : ℝ) / (k : ℝ) * (n : ℝ)) = (n : ℝ) := by
    calc (k : ℝ) * ((1 : ℝ) / (k : ℝ) * (n : ℝ))
        = ((1 : ℝ) / (k : ℝ) * (k : ℝ)) * (n : ℝ) := by ring
      _ = 1 * (n : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hk0)]
      _ = (n : ℝ) := one_mul _
  rw [heq]
  exact hindR
