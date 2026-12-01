import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2
import Mathlib

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2.H2 := by
  intro K ε hK hε
  let c : ℕ := Nat.ceil (1 / ε) + 1
  let A : ℝ := max 2 (2 + Real.log (2 * K))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hAlog : 2 + Real.log (2 * K) ≤ A := le_max_right _ _
  have hApos : 0 < A := by linarith
  let C : ℕ := max c (Nat.ceil (A ^ (1 / ε)) + 1)
  have hcC : c ≤ C := le_max_left _ _
  have hcε : (1 : ℝ) ≤ (c : ℝ) * ε := by
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / ε) : ℝ) ≤ (c : ℝ) := by
      have : Nat.ceil (1 / ε) ≤ c := Nat.le_succ _
      exact_mod_cast this
    have h3 : 1 / ε ≤ (c : ℝ) := le_trans h1 h2
    have h4 := (div_le_iff₀ hε).mp h3
    linarith
  have hA_lt_Cε : A < (C : ℝ) ^ ε := by
    have h1 : A ^ (1 / ε) ≤ (Nat.ceil (A ^ (1 / ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (A ^ (1 / ε)) : ℝ) + 1 ≤ (C : ℝ) := by
      have : Nat.ceil (A ^ (1 / ε)) + 1 ≤ C := le_max_right _ _
      exact_mod_cast this
    have hlt : A ^ (1 / ε) < (C : ℝ) := by linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hApos.le _) hlt hε
    rw [← Real.rpow_mul hApos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
    exact hpow
  refine ⟨C, ?_⟩
  intro N r hN hr hCN
  let m : ℕ := Nat.log 2 N + 1
  have hN_le : N ≤ 2 ^ m :=
    le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N)
  have h2m_le : 2 ^ m ≤ 2 * N := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ m = 2 ^ Nat.log 2 N * 2 := pow_succ 2 (Nat.log 2 N)
    omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
  have hrposR : (0 : ℝ) < (r : ℝ) := by positivity
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) h2e
  have hlogN_le_m : Real.log (N : ℝ) ≤ (m : ℝ) := by
    have hleR : (N : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hN_le
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hNposR hleR
      _ = (m : ℝ) * Real.log 2 := Real.log_pow 2 m
      _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg m)
      _ = (m : ℝ) := mul_one _
  have hbase_ge1 : (1 : ℝ) ≤ 1 + Real.log (r : ℝ) := by linarith
  have hCc_le : (C : ℝ) * (1 + Real.log (r : ℝ)) ^ c ≤ (m : ℝ) := by
    have hpow : (1 + Real.log (r : ℝ)) ^ c ≤ (1 + Real.log (r : ℝ)) ^ C :=
      pow_le_pow_right₀ hbase_ge1 hcC
    have h1 : (C : ℝ) * (1 + Real.log (r : ℝ)) ^ c ≤ (C : ℝ) * (1 + Real.log (r : ℝ)) ^ C :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)
    exact le_trans h1 (le_trans hCN hlogN_le_m)
  have hA_mul_lt : A * (1 + Real.log (r : ℝ)) < (m : ℝ) ^ ε := by
    have hpow_le : ((C : ℝ) * (1 + Real.log (r : ℝ)) ^ c) ^ ε ≤ (m : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hCc_le hε.le
    have hmul_rpow : ((C : ℝ) * (1 + Real.log (r : ℝ)) ^ c) ^ ε =
        (C : ℝ) ^ ε * (1 + Real.log (r : ℝ)) ^ ((c : ℝ) * ε) := by
      rw [Real.mul_rpow (Nat.cast_nonneg C) (by positivity)]
      rw [← Real.rpow_natCast (1 + Real.log (r : ℝ)) c, ← Real.rpow_mul (by linarith)]
    have hexp_ge : 1 + Real.log (r : ℝ) ≤ (1 + Real.log (r : ℝ)) ^ ((c : ℝ) * ε) := by
      calc 1 + Real.log (r : ℝ) = (1 + Real.log (r : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 + Real.log (r : ℝ)) ^ ((c : ℝ) * ε) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hcε
    have hstep1 : A * (1 + Real.log (r : ℝ)) < (C : ℝ) ^ ε * (1 + Real.log (r : ℝ)) :=
      mul_lt_mul_of_pos_right hA_lt_Cε (by linarith)
    have hstep2 : (C : ℝ) ^ ε * (1 + Real.log (r : ℝ)) ≤
        (C : ℝ) ^ ε * (1 + Real.log (r : ℝ)) ^ ((c : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg (Nat.cast_nonneg C) ε)
    linarith
  have hlog_lt : Real.log (2 * K * (r : ℝ)) < (m : ℝ) ^ ε := by
    have h2Kr : Real.log (2 * K * (r : ℝ)) = Real.log (2 * K) + Real.log (r : ℝ) :=
      Real.log_mul (ne_of_gt (by positivity)) hrposR.ne'
    have hbound : Real.log (2 * K) + Real.log (r : ℝ) < A * (1 + Real.log (r : ℝ)) := by
      nlinarith
    linarith
  have hexp_lt : 2 * K * (r : ℝ) < Real.exp ((m : ℝ) ^ ε) := by
    have h := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log (by positivity)] at h
  refine ⟨m, hN_le, ?_⟩
  have h2mR : (2 : ℝ) ^ m ≤ 2 * (N : ℝ) := by exact_mod_cast h2m_le
  have hexp_pos : 0 < Real.exp ((m : ℝ) ^ ε) := Real.exp_pos _
  have hprod_lt : (2 * K * (r : ℝ)) * Real.exp (-((m : ℝ) ^ ε)) < 1 := by
    rw [Real.exp_neg]
    have h1 := mul_lt_mul_of_pos_right hexp_lt (inv_pos.mpr hexp_pos)
    rwa [mul_inv_cancel₀ hexp_pos.ne'] at h1
  calc (r : ℝ) * (K * (2 : ℝ) ^ m * Real.exp (-((m : ℝ) ^ ε)))
      ≤ (r : ℝ) * (K * (2 * (N : ℝ)) * Real.exp (-((m : ℝ) ^ ε))) := by
        apply mul_le_mul_of_nonneg_left _ hrposR.le
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h2mR hK.le
    _ = ((2 * K * (r : ℝ)) * Real.exp (-((m : ℝ) ^ ε))) * (N : ℝ) := by ring
    _ < 1 * (N : ℝ) := mul_lt_mul_of_pos_right hprod_lt hNposR
    _ = (N : ℝ) := one_mul _
