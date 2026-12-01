import OMAReductions.R_mo_91375_R1

-- Step mo-91375.R1.H1: hypothesis H1 of reduction mo-91375.R1
-- Credit: @simonchenjh98

private lemma isLittleO_of_nat_log2_bound (f : ℕ → ℕ)
    (h : ∀ j : ℕ, 0 < j → ∀ᶠ k : ℕ in Filter.atTop, j * f k ≤ k * Nat.log 2 k) :
    Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => (f k : ℝ)) (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have heps_log2 : (0 : ℝ) < ε * Real.log 2 := mul_pos hε hlog2_pos
  set j : ℕ := max 1 (Nat.ceil (1 / (ε * Real.log 2)))
  have hj_pos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
  have hj_ge : 1 / (ε * Real.log 2) ≤ (j : ℝ) :=
    le_trans (Nat.le_ceil (1 / (ε * Real.log 2))) (Nat.cast_le.mpr (le_max_right _ _))
  have hjeps : 1 ≤ (j : ℝ) * (ε * Real.log 2) := by
    have hm := mul_le_mul_of_nonneg_right hj_ge (le_of_lt heps_log2)
    rwa [div_mul_cancel₀ _ (ne_of_gt heps_log2)] at hm
  have hge2 : ∀ᶠ k : ℕ in Filter.atTop, 2 ≤ k := Filter.eventually_atTop.mpr ⟨2, fun _ hk => hk⟩
  refine (hge2.and (h j hj_pos)).mono fun k ⟨hk2, hjk⟩ => ?_
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hklog_pos : (0 : ℝ) < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hklog_nonneg : (0 : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := mul_nonneg (le_of_lt hkpos) (le_of_lt hklog_pos)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (f k)),
    abs_of_nonneg hklog_nonneg]
  have hpowR : ((2 ^ Nat.log 2 k : ℕ) : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
  push_cast at hpowR
  have hlog_pow : Real.log ((2 : ℝ) ^ Nat.log 2 k) ≤ Real.log (k : ℝ) :=
    (Real.log_le_log_iff (pow_pos (by norm_num : (0 : ℝ) < 2) _) hkpos).mpr hpowR
  rw [Real.log_pow] at hlog_pow
  have hjkR := (Nat.cast_le (α := ℝ)).mpr hjk
  push_cast at hjkR
  have hden : (0 : ℝ) < (j : ℝ) * Real.log 2 := mul_pos hj0 hlog2_pos
  refine le_of_mul_le_mul_left ?_ hden
  have hstep1 : ((j : ℝ) * Real.log 2) * (f k : ℝ) ≤ ((k : ℝ) * (Nat.log 2 k : ℝ)) * Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_right hjkR (le_of_lt hlog2_pos)
    have hl : ((j : ℝ) * Real.log 2) * (f k : ℝ) = ((j : ℝ) * (f k : ℝ)) * Real.log 2 := by ring
    linarith
  have hstep2 : ((k : ℝ) * (Nat.log 2 k : ℝ)) * Real.log 2 ≤ (k : ℝ) * Real.log (k : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlog_pow (le_of_lt hkpos)
    have hl : ((k : ℝ) * (Nat.log 2 k : ℝ)) * Real.log 2 = (k : ℝ) * ((Nat.log 2 k : ℝ) * Real.log 2) := by ring
    linarith
  have hstep3 : (k : ℝ) * Real.log (k : ℝ) ≤ ((j : ℝ) * Real.log 2) * (ε * ((k : ℝ) * Real.log (k : ℝ))) := by
    have hm := mul_le_mul_of_nonneg_right hjeps hklog_nonneg
    have hr : (j : ℝ) * (ε * Real.log 2) * ((k : ℝ) * Real.log (k : ℝ)) =
        ((j : ℝ) * Real.log 2) * (ε * ((k : ℝ) * Real.log (k : ℝ))) := by ring
    linarith
  linarith

theorem OMA.solution : OMA.R_mo_91375_R1.H1 := by
  unfold OMA.R_mo_91375_R1.H1
  exact isLittleO_of_nat_log2_bound _
