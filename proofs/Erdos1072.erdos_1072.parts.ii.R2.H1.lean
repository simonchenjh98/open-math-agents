import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R2

-- Step Erdos1072.erdos_1072.parts.ii.R2.H1: hypothesis H1 of reduction Erdos1072.erdos_1072.parts.ii.R2
-- Credit: @simonchenjh98

private lemma tendsto_zero_of_mul_le (f : ℕ → ℕ) (l : Filter ℕ)
    (h : ∀ M : ℕ, ∀ᶠ p in l, M * f p ≤ p) :
    Filter.Tendsto (fun p : ℕ => ((f p : ℝ) / (p : ℝ))) l (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℕ := Nat.ceil (1 / ε) + 1
  have hM_gt : 1 / ε < (M : ℝ) := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have hcast : (M : ℝ) = (Nat.ceil (1 / ε) : ℝ) + 1 := by
      dsimp only [M]
      push_cast
      rfl
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos one_pos hε) hM_gt
  have hMeps : 1 < (M : ℝ) * ε := by
    have hm := mul_lt_mul_of_pos_right hM_gt hε
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hm
  refine (h M).mono fun p hp => ?_
  rw [Real.dist_eq, sub_zero]
  by_cases hp0 : p = 0
  · rw [hp0, Nat.cast_zero, div_zero, abs_zero]
    exact hε
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp0)
    have hnonneg : (0 : ℝ) ≤ (f p : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg (f p)) (le_of_lt hp_pos)
    rw [abs_of_nonneg hnonneg, div_lt_iff₀ hp_pos]
    have hpR := (Nat.cast_le (α := ℝ)).mpr hp
    push_cast at hpR
    refine lt_of_mul_lt_mul_left ?_ (le_of_lt hMpos)
    have hlt : (p : ℝ) < (M : ℝ) * (ε * (p : ℝ)) := by
      have hm := mul_lt_mul_of_pos_right hMeps hp_pos
      rw [one_mul, mul_assoc] at hm
      exact hm
    exact lt_of_le_of_lt hpR hlt

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H1
  rintro ⟨P, hsub, hdens, hM⟩
  exact ⟨P, hsub, hdens, tendsto_zero_of_mul_le _ _ hM⟩
