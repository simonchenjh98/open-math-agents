import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1 := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
    have hexp : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℕ) := by
      have h1 := Real.exp_one_lt_d9
      norm_num
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) hexp
    rw [Real.log_exp, Real.log_pow] at h2
    norm_num at h2
    linarith
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hhalf_log : ∀ m : ℕ, m ≠ 0 → (Nat.log 2 m : ℝ) / 2 ≤ Real.log (m : ℝ) := by
    intro m hm
    have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
    have hpow_r : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast hpow
    have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at h1
    have hmul := mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg (Nat.log 2 m))
    linarith
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (2 ^ (2 ^ 8)), ?_⟩
  intro k hk
  let l1 : ℕ := Nat.log 2 k
  let l2 : ℕ := Nat.log 2 l1
  let l3 : ℕ := Nat.log 2 l2
  have hl1_ge : 2 ^ (2 ^ 8) ≤ l1 := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hk
  have hl2_ge : 2 ^ 8 ≤ l2 := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hl1_ge
  have hl3_ge : 8 ≤ l3 := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hl2_ge
  have hk_ne : k ≠ 0 := by
    have hpos : 0 < 2 ^ (2 ^ (2 ^ 8)) := pow_pos (by norm_num : 0 < 2) _
    omega
  have hl1_pos : 0 < l1 := lt_of_lt_of_le (pow_pos (by norm_num : 0 < 2) _) hl1_ge
  have hl2_ge4 : 4 ≤ l2 := le_trans (by norm_num : 4 ≤ 2 ^ 8) hl2_ge
  have hstep1 : (l1 : ℝ) / 2 ≤ Real.log (k : ℝ) := hhalf_log k hk_ne
  have hl1_half_pos : (0 : ℝ) < (l1 : ℝ) / 2 := by
    have : (0 : ℝ) < (l1 : ℝ) := by exact_mod_cast hl1_pos
    linarith
  have hstep2 : (l2 : ℝ) / 4 ≤ Real.log (Real.log (k : ℝ)) := by
    have h1 : Real.log ((l1 : ℝ) / 2) ≤ Real.log (Real.log (k : ℝ)) :=
      Real.log_le_log hl1_half_pos hstep1
    have hl1_ne_r : (l1 : ℝ) ≠ 0 := by exact_mod_cast hl1_pos.ne'
    rw [Real.log_div hl1_ne_r (by norm_num : (2 : ℝ) ≠ 0)] at h1
    have h2 : (l2 : ℝ) / 2 ≤ Real.log (l1 : ℝ) := hhalf_log l1 hl1_pos.ne'
    have h4 : (4 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl2_ge4
    linarith
  have hl2_quarter_pos : (0 : ℝ) < (l2 : ℝ) / 4 := by
    have : (4 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl2_ge4
    linarith
  have hstep3 : (l3 : ℝ) / 4 ≤ Real.log (Real.log (Real.log (k : ℝ))) := by
    have h1 : Real.log ((l2 : ℝ) / 4) ≤ Real.log (Real.log (Real.log (k : ℝ))) :=
      Real.log_le_log hl2_quarter_pos hstep2
    have hl2_ne : l2 ≠ 0 := by omega
    have hl2_ne_r : (l2 : ℝ) ≠ 0 := by exact_mod_cast hl2_ne
    rw [Real.log_div hl2_ne_r (by norm_num : (4 : ℝ) ≠ 0)] at h1
    have h2 : (l3 : ℝ) / 2 ≤ Real.log (l2 : ℝ) := hhalf_log l2 hl2_ne
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4eq, Real.log_pow]
      norm_num
      linarith
    have h8 : (8 : ℝ) ≤ (l3 : ℝ) := by exact_mod_cast hl3_ge
    linarith
  change (l3 : ℝ) ≤ 4 * Real.log (Real.log (Real.log (k : ℝ)))
  linarith
