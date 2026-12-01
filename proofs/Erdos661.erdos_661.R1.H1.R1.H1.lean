import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  let k : ℕ := Nat.ceil (1 / ε) + 1
  refine ⟨k, Nat.succ_pos _, ?_⟩
  intro n d hn hkd
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsqrt_pos : 0 < (Real.log (n : ℝ)).sqrt := Real.sqrt_pos.mpr hlog_pos
  have hlt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hlt_pow_r : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt_pow
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_le : Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hn_pos hlt_pow_r.le
    rw [Real.log_pow] at h1
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le hnn
    push_cast at h2
    linarith
  have hkd_r : ((k : ℝ) * (d : ℝ)) ^ 2 * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hkd
  have hsq : ((k : ℝ) * (d : ℝ) * (Real.log (n : ℝ)).sqrt) ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc
      ((k : ℝ) * (d : ℝ) * (Real.log (n : ℝ)).sqrt) ^ 2
          = ((k : ℝ) * (d : ℝ)) ^ 2 * ((Real.log (n : ℝ)).sqrt) ^ 2 := by ring
      _ = ((k : ℝ) * (d : ℝ)) ^ 2 * Real.log (n : ℝ) := by rw [Real.sq_sqrt hlog_pos.le]
      _ ≤ ((k : ℝ) * (d : ℝ)) ^ 2 * ((Nat.log 2 n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 := hkd_r
  have hprod : (k : ℝ) * (d : ℝ) * (Real.log (n : ℝ)).sqrt ≤ (n : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hn_pos.le] at h1
    exact h1
  have h1_le_ek : (1 : ℝ) ≤ ε * (k : ℝ) := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have hk_ge : 1 / ε ≤ (k : ℝ) := by
      dsimp [k]
      push_cast
      linarith
    have hmul := mul_le_mul_of_nonneg_left hk_ge hε.le
    rw [mul_one_div_cancel hε.ne'] at hmul
    exact hmul
  rw [← mul_div_assoc, le_div_iff₀ hsqrt_pos]
  have hds_nn : (0 : ℝ) ≤ (d : ℝ) * (Real.log (n : ℝ)).sqrt := by positivity
  calc
    (d : ℝ) * (Real.log (n : ℝ)).sqrt
        = 1 * ((d : ℝ) * (Real.log (n : ℝ)).sqrt) := (one_mul _).symm
    _ ≤ (ε * (k : ℝ)) * ((d : ℝ) * (Real.log (n : ℝ)).sqrt) :=
      mul_le_mul_of_nonneg_right h1_le_ek hds_nn
    _ = ε * ((k : ℝ) * (d : ℝ) * (Real.log (n : ℝ)).sqrt) := by ring
    _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hprod hε.le
