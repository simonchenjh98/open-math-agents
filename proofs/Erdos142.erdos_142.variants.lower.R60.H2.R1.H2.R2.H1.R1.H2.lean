import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R60.H2.R1.H2.R2.H1.R1.H2`

For every `δ > 0` and `M : ℕ`, set `ε = min 1 (δ / 2)`. For large `N` and every
`L ∈ [⌊√N⌋ + 1, N]` we have `N < L ^ 2`, hence `log N / 2 ≤ log L`. Comparing each
summand against `(L : ℝ)⁻¹ / (log N / 2) ^ (1 + δ)` and bounding the harmonic sum
`∑_{L = ⌊√N⌋ + 1}^N L⁻¹ ≤ log N` via the telescoping inequality
`(m + 1)⁻¹ ≤ log (m + 1) - log m` yields a bound `2 ^ (1 + δ) / (log N) ^ (δ - ε) ≤ 1 / 8`.
-/

namespace Erdos142R60H2R1H2R2H1R1H2Proof

open Filter Real
open scoped BigOperators

private lemma inv_le_log_sub_log (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hx : (0 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) := div_pos hm1_pos hm_pos
  have hlog : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) :=
    Real.one_sub_inv_le_log_of_pos hx
  rw [Real.log_div hm1_pos.ne' hm_pos.ne', inv_div] at hlog
  have hne : (m : ℝ) + 1 ≠ 0 := hm1_pos.ne'
  have hsimp : 1 - (m : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := by
    field_simp [hne]
    ring
  rw [hsimp] at hlog
  simpa only [Nat.cast_add, Nat.cast_one] using hlog

private lemma sum_inv_Icc_le (a n : ℕ) (ha : 2 ≤ a) :
    ∑ L ∈ Finset.Icc a (a + n), ((L : ℝ)⁻¹) ≤
      Real.log ((a + n : ℕ) : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
  induction n with
  | zero =>
    have hIcc : Finset.Icc a (a + 0) = {a} := by
      ext x
      simp only [add_zero, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hIcc, Finset.sum_singleton, add_zero]
    have h1 := inv_le_log_sub_log (a - 1) (by omega)
    have ha1 : a - 1 + 1 = a := by omega
    rwa [ha1] at h1
  | succ n ih =>
    have hIcc : Finset.Icc a (a + (n + 1)) = insert (a + n + 1) (Finset.Icc a (a + n)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : a + n + 1 ∉ Finset.Icc a (a + n) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    have hstep := inv_le_log_sub_log (a + n) (by omega)
    have heq : a + (n + 1) = a + n + 1 := by omega
    rw [heq]
    linarith

end Erdos142R60H2R1H2R2H1R1H2Proof

open Filter Real Erdos142R60H2R1H2R2H1R1H2Proof
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1.H2 := by
  intro δ hδ M
  let ε : ℝ := min 1 (δ / 2)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by linarith)
  have hε_le1 : ε ≤ 1 := min_le_left 1 (δ / 2)
  have hε_half : ε ≤ δ / 2 := min_le_right 1 (δ / 2)
  have hδε_pos : 0 < δ - ε := by linarith
  refine ⟨ε, hε_pos, hε_le1, ?_⟩
  let B : ℝ := 8 * (2 : ℝ) ^ (1 + δ)
  have hpow2_pos : 0 < (2 : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 + δ)
  have hB_pos : 0 < B := mul_pos (by norm_num) hpow2_pos
  let C : ℝ := B ^ ((δ - ε)⁻¹)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hB_pos ((δ - ε)⁻¹)
  let N₀ : ℕ := max (max 9 (M * M)) (Nat.ceil (Real.exp C))
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  have hN9 : 9 ≤ N := (le_max_left 9 (M * M)).trans ((le_max_left _ _).trans hN)
  have hNM : M * M ≤ N := (le_max_right 9 (M * M)).trans ((le_max_left _ _).trans hN)
  have hNC : Nat.ceil (Real.exp C) ≤ N := (le_max_right _ _).trans hN
  have hM_le : M ≤ Nat.sqrt N + 1 := (Nat.le_sqrt.mpr hNM).trans (Nat.le_succ _)
  refine ⟨hM_le, ?_⟩
  have hsq3 : 3 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hsq_le : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have ha_le_N : Nat.sqrt N + 1 ≤ N := by nlinarith
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hhalf_pos : 0 < Real.log (N : ℝ) / 2 := by linarith
  have hden_pos : 0 < (Real.log (N : ℝ) / 2) ^ (1 + δ) := Real.rpow_pos_of_pos hhalf_pos (1 + δ)
  have hterm : ∀ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
      ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2 ≤
        (L : ℝ)⁻¹ / (Real.log (N : ℝ) / 2) ^ (1 + δ) := by
    intro L hL
    have hLlo : Nat.sqrt N + 1 ≤ L := (Finset.mem_Icc.mp hL).1
    have hL4 : 4 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hL_gt1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL_gt1
    have hN_lt_L2 : N < L ^ 2 := by
      have hlt : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
      have hle : (Nat.sqrt N + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hLlo 2
      omega
    have hN_le_L2R : (N : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hN_lt_L2.le
    have hlog_ineq : Real.log (N : ℝ) ≤ 2 * Real.log (L : ℝ) := by
      have h1 := Real.log_le_log hN_pos hN_le_L2R
      rw [Real.log_pow] at h1
      simpa only [Nat.cast_ofNat] using h1
    have hhalf_le : Real.log (N : ℝ) / 2 ≤ Real.log (L : ℝ) := by linarith
    have hrpow_le : (Real.log (N : ℝ) / 2) ^ (1 + δ) ≤ (Real.log (L : ℝ)) ^ (1 + δ) :=
      Real.rpow_le_rpow hhalf_pos.le hhalf_le (by linarith)
    have hdenL_pos : 0 < (Real.log (L : ℝ)) ^ (1 + δ) := Real.rpow_pos_of_pos hlogL_pos (1 + δ)
    have hrew : ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2 =
        (L : ℝ)⁻¹ / (Real.log (L : ℝ)) ^ (1 + δ) := by
      have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
      have hDne : (Real.log (L : ℝ)) ^ (1 + δ) ≠ 0 := hdenL_pos.ne'
      field_simp [hLne, hDne]
      ring
    rw [hrew, div_le_div_iff₀ hdenL_pos hden_pos]
    exact mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hL_pos.le)
  have hsum1 :
      ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
        ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2 ≤
      (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (L : ℝ)⁻¹) / (Real.log (N : ℝ) / 2) ^ (1 + δ) := by
    have hsum_div :
        (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (L : ℝ)⁻¹) / (Real.log (N : ℝ) / 2) ^ (1 + δ) =
        ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (L : ℝ)⁻¹ / (Real.log (N : ℝ) / 2) ^ (1 + δ) := by
      rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [div_eq_mul_inv, mul_comm]
    rw [hsum_div]
    exact Finset.sum_le_sum hterm
  have hsum_inv : ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (L : ℝ)⁻¹ ≤ Real.log (N : ℝ) := by
    have h1 := sum_inv_Icc_le (Nat.sqrt N + 1) (N - (Nat.sqrt N + 1)) (by omega)
    have hadd : Nat.sqrt N + 1 + (N - (Nat.sqrt N + 1)) = N := by omega
    have hsub : Nat.sqrt N + 1 - 1 = Nat.sqrt N := by omega
    rw [hadd, hsub] at h1
    have hsq_ge1 : (1 : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.sqrt N)
    have hlogsq : 0 ≤ Real.log (Nat.sqrt N : ℝ) := Real.log_nonneg hsq_ge1
    linarith
  have hlogε_nn : 0 ≤ (Real.log (N : ℝ)) ^ ε := Real.rpow_nonneg hlogN_pos.le ε
  have hstep1 :
      (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
        ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ ε ≤
      (Real.log (N : ℝ) / (Real.log (N : ℝ) / 2) ^ (1 + δ)) * (Real.log (N : ℝ)) ^ ε := by
    apply mul_le_mul_of_nonneg_right _ hlogε_nn
    exact hsum1.trans (div_le_div_of_nonneg_right hsum_inv hden_pos.le)
  have hdiv : (Real.log (N : ℝ) / 2) ^ (1 + δ) =
      (Real.log (N : ℝ)) ^ (1 + δ) / (2 : ℝ) ^ (1 + δ) :=
    Real.div_rpow hlogN_pos.le (by norm_num) (1 + δ)
  have hadd1 : (Real.log (N : ℝ)) ^ (1 + δ) = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ δ := by
    rw [Real.rpow_add hlogN_pos, Real.rpow_one]
  have hadd2 : (Real.log (N : ℝ)) ^ δ =
      (Real.log (N : ℝ)) ^ (δ - ε) * (Real.log (N : ℝ)) ^ ε := by
    rw [← Real.rpow_add hlogN_pos, sub_add_cancel]
  have hpowδε_pos : 0 < (Real.log (N : ℝ)) ^ (δ - ε) := Real.rpow_pos_of_pos hlogN_pos (δ - ε)
  have hpowε_pos : 0 < (Real.log (N : ℝ)) ^ ε := Real.rpow_pos_of_pos hlogN_pos ε
  have hident :
      (Real.log (N : ℝ) / (Real.log (N : ℝ) / 2) ^ (1 + δ)) * (Real.log (N : ℝ)) ^ ε =
      (2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (δ - ε) := by
    rw [hdiv, hadd1, hadd2]
    have h1 : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
    have h2 : (2 : ℝ) ^ (1 + δ) ≠ 0 := hpow2_pos.ne'
    have h3 : (Real.log (N : ℝ)) ^ (δ - ε) ≠ 0 := hpowδε_pos.ne'
    have h4 : (Real.log (N : ℝ)) ^ ε ≠ 0 := hpowε_pos.ne'
    field_simp [h1, h2, h3, h4]
    ring
  have hexp_le : Real.exp C ≤ (N : ℝ) := by
    have hceil : Real.exp C ≤ (Nat.ceil (Real.exp C) : ℝ) :=
      not_lt.mp (fun hlt => Nat.lt_irrefl _ (Nat.lt_ceil.mpr hlt))
    exact hceil.trans (by exact_mod_cast hNC)
  have hC_le_log : C ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos C) hexp_le
    rwa [Real.log_exp] at h
  have hB_le : B ≤ (Real.log (N : ℝ)) ^ (δ - ε) := by
    have h1 : C ^ (δ - ε) ≤ (Real.log (N : ℝ)) ^ (δ - ε) :=
      Real.rpow_le_rpow hC_pos.le hC_le_log hδε_pos.le
    have hCpow : C ^ (δ - ε) = B := by
      dsimp only [C]
      rw [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ hδε_pos.ne', Real.rpow_one]
    rwa [hCpow] at h1
  have hfinal : (2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (δ - ε) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hpowδε_pos (by norm_num : (0 : ℝ) < 8)]
    dsimp only [B] at hB_le
    linarith
  rw [hident] at hstep1
  exact hstep1.trans hfinal
