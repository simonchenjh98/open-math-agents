import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2

-- Step Erdos950.erdos_950.variants.weaker_pi.R2.H1: hypothesis H1 of reduction Erdos950.erdos_950.variants.weaker_pi.R2
-- Credit: @simonchenjh98

private lemma exists_eps_of_int_pi (f : ℕ → ℕ)
    (h : ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in Filter.atTop, ∃ y < x, j * f x < j * f y + f (x - y)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop, ∃ y < x,
      (f x : ℝ) < (f y : ℝ) + ε * (f (x - y) : ℝ) := by
  intro ε hε
  set j : ℕ := max 1 (Nat.ceil (1 / ε))
  have hj_pos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
  have hj_ge : 1 / ε ≤ (j : ℝ) :=
    le_trans (Nat.le_ceil (1 / ε)) (Nat.cast_le.mpr (le_max_right _ _))
  have hjeps : 1 ≤ (j : ℝ) * ε := by
    have hm := mul_le_mul_of_nonneg_right hj_ge (le_of_lt hε)
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hm
  refine (h j hj_pos).mono fun x ⟨y, hyx, hlt⟩ => ⟨y, hyx, ?_⟩
  have hltR := (Nat.cast_lt (α := ℝ)).mpr hlt
  push_cast at hltR
  refine lt_of_mul_lt_mul_left ?_ (le_of_lt hj0)
  have hterm : (f (x - y) : ℝ) ≤ (j : ℝ) * (ε * (f (x - y) : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hjeps (Nat.cast_nonneg (f (x - y)))
    have hr : ((j : ℝ) * ε) * (f (x - y) : ℝ) = (j : ℝ) * (ε * (f (x - y) : ℝ)) := by ring
    linarith
  have hdistr : (j : ℝ) * ((f y : ℝ) + ε * (f (x - y) : ℝ)) =
      (j : ℝ) * (f y : ℝ) + (j : ℝ) * (ε * (f (x - y) : ℝ)) := by ring
  linarith

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2.H1 := by
  unfold OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2.H1
  exact exists_eps_of_int_pi _
