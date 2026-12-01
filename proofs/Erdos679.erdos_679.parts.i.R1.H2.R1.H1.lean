import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1
import Mathlib

-- Step Erdos679.erdos_679.parts.i.R1.H2.R1.H1: hypothesis H1 of reduction Erdos679.erdos_679.parts.i.R1.H2.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨K, hK3, hN⟩ := h m hm
  refine ⟨K, hK3, fun N => ?_⟩
  obtain ⟨n, hNn, hk⟩ := hN N
  refine ⟨n, hNn, fun k hKk hkn => ?_⟩
  have hpow := hk k hKk hkn
  have hk_gt3 : 3 < k := lt_of_le_of_lt hK3 hKk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := (Real.log_pos_iff (le_of_lt hk_pos)).mpr hk_gt1
  have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hl := (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 2) (Real.exp_pos 1)).mpr h2e
    rwa [Real.log_exp] at hl
  have hlt_pow2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
  have hlt_pow2_real : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) := by
    have hc : (k : ℝ) < ((2 ^ (Nat.log 2 k + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_pow2
    rw [Nat.cast_pow, Nat.cast_ofNat] at hc
    exact hc
  have hL_pos : (0 : ℝ) < ((Nat.log 2 k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hlogk_lt_L : Real.log (k : ℝ) < ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
    have h1 := (Real.log_lt_log_iff hk_pos (by positivity)).mpr hlt_pow2_real
    rw [Real.log_pow] at h1
    have h2 : ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2 < ((Nat.log 2 k + 1 : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hlog2_lt1 hL_pos
    linarith
  have hloglog_lt : Real.log (Real.log (k : ℝ)) < Real.log ((Nat.log 2 k + 1 : ℕ) : ℝ) :=
    (Real.log_lt_log_iff hlogk_pos hL_pos).mpr hlogk_lt_L
  have hpow_real : (((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (m * (n - k).primeFactors.card)) <
      (k : ℝ) ^ (m + 1) := by
    have hc : (((Nat.log 2 k + 1) ^ (m * (n - k).primeFactors.card) : ℕ) : ℝ) <
        ((k ^ (m + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hpow
    rw [Nat.cast_pow, Nat.cast_pow] at hc
    exact hc
  have hlhs_pos : (0 : ℝ) < ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (m * (n - k).primeFactors.card) :=
    pow_pos hL_pos _
  have hrhs_pos : (0 : ℝ) < (k : ℝ) ^ (m + 1) := pow_pos hk_pos _
  have hlog_pow_lt :
      ((m * (n - k).primeFactors.card : ℕ) : ℝ) * Real.log ((Nat.log 2 k + 1 : ℕ) : ℝ) <
        ((m + 1 : ℕ) : ℝ) * Real.log (k : ℝ) := by
    have h1 := (Real.log_lt_log_iff hlhs_pos hrhs_pos).mpr hpow_real
    rwa [Real.log_pow, Real.log_pow] at h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hstep1 : (m : ℝ) * (((n - k).primeFactors.card : ℝ) * Real.log (Real.log (k : ℝ))) ≤
      (m : ℝ) * (((n - k).primeFactors.card : ℝ) * Real.log ((Nat.log 2 k + 1 : ℕ) : ℝ)) := by
    have h1 : ((n - k).primeFactors.card : ℝ) * Real.log (Real.log (k : ℝ)) ≤
        ((n - k).primeFactors.card : ℝ) * Real.log ((Nat.log 2 k + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hloglog_lt) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos)
  have hlog_pow_lt' :
      (m : ℝ) * (((n - k).primeFactors.card : ℝ) * Real.log ((Nat.log 2 k + 1 : ℕ) : ℝ)) <
        ((m : ℝ) + 1) * Real.log (k : ℝ) := by
    have hc1 : ((m * (n - k).primeFactors.card : ℕ) : ℝ) =
        (m : ℝ) * ((n - k).primeFactors.card : ℝ) := Nat.cast_mul _ _
    have hc2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [hc1, hc2, mul_assoc] at hlog_pow_lt
    exact hlog_pow_lt
  have hm_rhs : (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (k : ℝ)) =
      ((m : ℝ) + 1) * Real.log (k : ℝ) := by
    have h1 : (1 / (m : ℝ)) * (m : ℝ) = 1 := div_mul_cancel₀ 1 hm_ne
    nlinarith
  have hmul_lt : (m : ℝ) * (((n - k).primeFactors.card : ℝ) * Real.log (Real.log (k : ℝ))) <
      (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (k : ℝ)) := by
    linarith
  exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hm_pos)
