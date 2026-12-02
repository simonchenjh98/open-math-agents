import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2.H2 := by
  intro A p hA hp
  set e : ℝ := min (1 / (2 * p)) (1 / 2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have hep : e * p ≤ 1 / 2 := by
    have hp0 : p ≠ 0 := ne_of_gt hp
    calc
      e * p ≤ (1 / (2 * p)) * p := mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le
      _ = 1 / 2 := by field_simp
  refine ⟨e, he, ?_⟩
  set C : ℝ := A * (2 : ℝ) ^ p
  have hC : 0 < C := mul_pos hA (Real.rpow_pos_of_pos (by norm_num) p)
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (C ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨max M 3, fun N hN s hsN hcut => ?_⟩
  have hN3_nat : 3 ≤ N := le_trans (le_max_right M 3) hN
  have hNM_nat : M ≤ N := le_trans (le_max_left M 3) hN
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog1 : (1 : ℝ) < Real.log (N : ℝ) := by
    have hexp1 : Real.exp (1 : ℝ) < (N : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hN3
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hlog_gt : C ^ 2 < Real.log (N : ℝ) := by
    have hN_gt : Real.exp (C ^ 2) < (N : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hNM_nat)
    rw [← Real.log_exp (C ^ 2)]
    exact Real.log_lt_log (Real.exp_pos (C ^ 2)) hN_gt
  have hspos : (0 : ℝ) < (s : ℝ) :=
    lt_trans (mul_pos (Real.exp_pos _) hNpos) hcut
  have hdiv_lt : (N : ℝ) / (s : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ e) := by
    rw [div_lt_iff₀ hspos]
    have hmul := mul_lt_mul_of_pos_left hcut (Real.exp_pos ((Real.log (N : ℝ)) ^ e))
    have hcancel :
        Real.exp ((Real.log (N : ℝ)) ^ e) * (Real.exp (-(Real.log (N : ℝ)) ^ e) * (N : ℝ)) =
          (N : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    linarith
  have hlog_div_lt : Real.log ((N : ℝ) / (s : ℝ)) < (Real.log (N : ℝ)) ^ e := by
    have h1 := Real.log_lt_log (div_pos hNpos hspos) hdiv_lt
    rwa [Real.log_exp] at h1
  have hlog_div_nonneg : 0 ≤ Real.log ((N : ℝ) / (s : ℝ)) := by
    apply Real.log_nonneg
    rw [one_le_div hspos]
    exact Nat.cast_le.mpr hsN
  have hone_le_rpow : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ e :=
    Real.one_le_rpow hlog1.le he.le
  have hbase_lt : 1 + Real.log ((N : ℝ) / (s : ℝ)) < 2 * (Real.log (N : ℝ)) ^ e := by
    linarith
  have hpow_lt :
      (1 + Real.log ((N : ℝ) / (s : ℝ))) ^ p < (2 * (Real.log (N : ℝ)) ^ e) ^ p :=
    Real.rpow_lt_rpow (by linarith) hbase_lt hp
  have hrhs_eq :
      (2 * (Real.log (N : ℝ)) ^ e) ^ p = (2 : ℝ) ^ p * (Real.log (N : ℝ)) ^ (e * p) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hlog_pos.le e),
      ← Real.rpow_mul hlog_pos.le e p]
  have hexp_le :
      (Real.log (N : ℝ)) ^ (e * p) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hlog1.le hep
  set u : ℝ := (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hlog_pos ((1 : ℝ) / 2)
  have hu_sq : u * u = Real.log (N : ℝ) := by
    change (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) =
      Real.log (N : ℝ)
    rw [← Real.rpow_add hlog_pos, show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hCu_lt : C * u < Real.log (N : ℝ) := by
    have hCu : C < u := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hCu hu_pos
    rwa [hu_sq] at hmul
  have hA_lt : A * (1 + Real.log ((N : ℝ) / (s : ℝ))) ^ p < Real.log (N : ℝ) := by
    calc
      A * (1 + Real.log ((N : ℝ) / (s : ℝ))) ^ p
          < A * (2 * (Real.log (N : ℝ)) ^ e) ^ p := mul_lt_mul_of_pos_left hpow_lt hA
      _ = A * ((2 : ℝ) ^ p * (Real.log (N : ℝ)) ^ (e * p)) := by rw [hrhs_eq]
      _ = C * (Real.log (N : ℝ)) ^ (e * p) := by dsimp only [C]; ring
      _ ≤ C * u := mul_le_mul_of_nonneg_left hexp_le hC.le
      _ < Real.log (N : ℝ) := hCu_lt
  have hexp_lt :
      Real.exp (-Real.log (N : ℝ)) < Real.exp (-A * (1 + Real.log ((N : ℝ) / (s : ℝ))) ^ p) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hfinal := mul_lt_mul_of_pos_right hexp_lt hNsq_pos
  have hlhs_eq : Real.exp (-Real.log (N : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) := by
    rw [Real.exp_neg, Real.exp_log hNpos, sq, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
  rwa [hlhs_eq] at hfinal
