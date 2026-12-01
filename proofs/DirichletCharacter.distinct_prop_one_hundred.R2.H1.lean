import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R2

-- Step DirichletCharacter.distinct_prop_one_hundred.R2.H1: hypothesis H1 of reduction DirichletCharacter.distinct_prop_one_hundred.R2
-- Credit: @simonchenjh98

private lemma exists_littleO_of_eventually_ratio (f g : ℝ → ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀, (j - 1) * f T ≤ j * g T) :
    ∃ o : ℝ → ℝ, Asymptotics.IsLittleO Filter.atTop o (1 : ℝ → ℝ) ∧
      ∀ T > 0, (1 - o T) * (f T : ℝ) ≤ (g T : ℝ) := by
  let o : ℝ → ℝ := fun T => if (f T : ℝ) = 0 then 0 else max 0 (1 - (g T : ℝ) / (f T : ℝ))
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    set j : ℕ := max 1 (Nat.ceil (1 / ε))
    have hj1 : 1 ≤ j := le_max_left _ _
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj1)
    have hceil : 1 / ε ≤ (j : ℝ) :=
      le_trans (Nat.le_ceil (1 / ε)) (Nat.cast_le.mpr (le_max_right _ _))
    have hjeps : 1 ≤ (j : ℝ) * ε := by
      have hm := mul_le_mul_of_nonneg_right hceil (le_of_lt hε)
      rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hm
    obtain ⟨T₀, hT₀⟩ := h j hj1
    rw [Filter.eventually_atTop]
    refine ⟨T₀, fun T hT => ?_⟩
    change ‖o T‖ ≤ ε * ‖(1 : ℝ)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos one_pos, mul_one]
    have ho_nonneg : 0 ≤ o T := by
      dsimp only [o]
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    rw [abs_of_nonneg ho_nonneg]
    dsimp only [o]
    split_ifs with hf0
    · exact le_of_lt hε
    · refine max_le (le_of_lt hε) ?_
      have hf_pos : (0 : ℝ) < (f T : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg (f T)) (Ne.symm hf0)
      have hR := (Nat.cast_le (α := ℝ)).mpr (hT₀ T hT)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj1, Nat.cast_one] at hR
      have hden : (0 : ℝ) < (j : ℝ) * (f T : ℝ) := mul_pos hj0 hf_pos
      refine le_of_mul_le_mul_right ?_ hden
      have hlhs : (1 - (g T : ℝ) / (f T : ℝ)) * ((j : ℝ) * (f T : ℝ)) =
          (j : ℝ) * (f T : ℝ) - (j : ℝ) * (g T : ℝ) := by
        calc (1 - (g T : ℝ) / (f T : ℝ)) * ((j : ℝ) * (f T : ℝ))
            = (j : ℝ) * (f T : ℝ) - (j : ℝ) * ((g T : ℝ) / (f T : ℝ) * (f T : ℝ)) := by ring
          _ = (j : ℝ) * (f T : ℝ) - (j : ℝ) * (g T : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hf_pos)]
      have hsub : ((j : ℝ) - 1) * (f T : ℝ) = (j : ℝ) * (f T : ℝ) - (f T : ℝ) := by ring
      have hrhs : (f T : ℝ) ≤ ε * ((j : ℝ) * (f T : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hjeps (le_of_lt hf_pos)
        have heq : ((j : ℝ) * ε) * (f T : ℝ) = ε * ((j : ℝ) * (f T : ℝ)) := by ring
        linarith
      linarith
  · intro T _hT
    dsimp only [o]
    split_ifs with hf0
    · rw [hf0, mul_zero]
      exact Nat.cast_nonneg (g T)
    · have hf_pos : (0 : ℝ) < (f T : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg (f T)) (Ne.symm hf0)
      have hmax : 1 - (g T : ℝ) / (f T : ℝ) ≤ max 0 (1 - (g T : ℝ) / (f T : ℝ)) := le_max_right _ _
      have hsub : 1 - max 0 (1 - (g T : ℝ) / (f T : ℝ)) ≤ (g T : ℝ) / (f T : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_right hsub (le_of_lt hf_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hf_pos)] at hm

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2.H1 := by
  unfold OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2.H1
  intro M _ χ
  exact exists_littleO_of_eventually_ratio _ _
