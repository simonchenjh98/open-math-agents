import OMAReductions.R_Erdos456_erdos_456_parts_ii_R2

-- Step Erdos456.erdos_456.parts.ii.R2.H1: hypothesis H1 of reduction Erdos456.erdos_456.parts.ii.R2
-- Credit: @simonchenjh98

private lemma tendsto_div_atTop (p m : ℕ → ℕ) (l : Filter ℕ)
    (h : ∀ M : ℕ, ∀ᶠ n in l, 0 < m n ∧ M * m n ≤ p n) :
    Filter.Tendsto (fun n : ℕ => (p n : ℝ) / (m n : ℝ)) l Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  set M : ℕ := Nat.ceil b
  have hbM : b ≤ (M : ℝ) := Nat.le_ceil b
  refine (h M).mono fun n ⟨hmpos, hle⟩ => ?_
  have hmR : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmpos
  have hleR := (Nat.cast_le (α := ℝ)).mpr hle
  push_cast at hleR
  have hstep : (M : ℝ) ≤ (p n : ℝ) / (m n : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hmR
    rw [div_mul_cancel₀ _ (ne_of_gt hmR)]
    exact hleR
  exact le_trans hbM hstep

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos456_erdos_456_parts_ii_R2.H1
  rintro ⟨A, hA, hM⟩
  exact ⟨A, hA, tendsto_div_atTop _ _ _ hM⟩
