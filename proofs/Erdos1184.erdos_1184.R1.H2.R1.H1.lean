import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1
import Mathlib

-- Step Erdos1184.erdos_1184.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1184.erdos_1184.R1.H2.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H1 := by
  intro F G hG hF α hα m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (Metric.continuousAt_iff.mp (hG α hα)) (1 / (2 * (m : ℝ))) hε_pos
  let δ' : ℝ := min δ (α - 1)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
  let d : ℕ := Nat.ceil (1 / δ') + 1
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_d_lt : 1 / (d : ℝ) < δ' := by
    have hceil : 1 / δ' ≤ (Nat.ceil (1 / δ') : ℝ) := Nat.le_ceil (1 / δ')
    have hlt : 1 / δ' < (d : ℝ) := by
      have h1 : (Nat.ceil (1 / δ') : ℝ) + 1 = (d : ℝ) := by simp [d]
      linarith
    have hmul1 : (1 / δ') * δ' = 1 := div_mul_cancel₀ 1 (ne_of_gt hδ'_pos)
    have hlt_mul : (1 / δ') * δ' < (d : ℝ) * δ' := mul_lt_mul_of_pos_right hlt hδ'_pos
    have hmul2 : (1 / (d : ℝ)) * (d : ℝ) = 1 := div_mul_cancel₀ 1 (ne_of_gt hd_pos)
    nlinarith
  have hd_lt_δ : 1 / (d : ℝ) < δ := lt_of_lt_of_le hinv_d_lt (min_le_left _ _)
  have hd_lt_α : 1 / (d : ℝ) < α - 1 := lt_of_lt_of_le hinv_d_lt (min_le_right _ _)
  let M : ℕ := Nat.ceil (α + 1 / (d : ℝ)) + 1
  have hM_ge : α + 1 / (d : ℝ) ≤ (M : ℝ) := by
    have hc : α + 1 / (d : ℝ) ≤ (Nat.ceil (α + 1 / (d : ℝ)) : ℝ) := Nat.le_ceil _
    have h1 : (Nat.ceil (α + 1 / (d : ℝ)) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.le_succ (Nat.ceil (α + 1 / (d : ℝ)))
    linarith
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hF M (2 * m) (by omega))
  refine ⟨d, max K₀ 2, hd1, ?_⟩
  intro k hk n hnear
  have hkK0 : K₀ ≤ k := le_trans (le_max_left K₀ 2) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right K₀ 2) hk
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans zero_lt_one hk_gt1
  have hlogk_pos : 0 < Real.log (k : ℝ) := (Real.log_pos_iff (le_of_lt hk_pos)).mpr hk_gt1
  let r : ℝ := Real.log (n : ℝ) / Real.log (k : ℝ)
  have hnear' : |r - α| < 1 / (d : ℝ) := hnear
  have hbounds := abs_lt.mp hnear'
  have hr_gt1 : 1 < r := by linarith
  have hr_lt_M : r < (M : ℝ) := by linarith
  have hn_ne0 : n ≠ 0 := by
    intro hn0
    subst hn0
    have hr0 : r = 0 := by simp [r]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne0)
  have hlog_eq : r * Real.log (k : ℝ) = Real.log (n : ℝ) :=
    div_mul_cancel₀ (Real.log (n : ℝ)) (ne_of_gt hlogk_pos)
  have hlogk_lt_logn : Real.log (k : ℝ) < Real.log (n : ℝ) := by nlinarith
  have hk_lt_n_real : (k : ℝ) < (n : ℝ) := (Real.log_lt_log_iff hk_pos hn_pos).mp hlogk_lt_logn
  have hk_lt_n : k < n := Nat.cast_lt.mp hk_lt_n_real
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log ((k ^ M : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    nlinarith
  have hkM_pos : (0 : ℝ) < ((k ^ M : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega : 0 < k) M)
  have hn_le_kM_real : (n : ℝ) ≤ ((k ^ M : ℕ) : ℝ) :=
    (Real.log_le_log_iff hn_pos hkM_pos).mp hlogn_le
  have hn_le_kM : n ≤ k ^ M := Nat.cast_le.mp hn_le_kM_real
  have hterm1 : |F n k - G r| ≤ 1 / ((2 * m : ℕ) : ℝ) :=
    hK₀ k hkK0 n hk_lt_n hn_le_kM
  have hterm1' : |F n k - G r| ≤ 1 / (2 * (m : ℝ)) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hterm1
  have hdist : dist r α < δ := by
    rw [Real.dist_eq]
    exact lt_trans hnear' hd_lt_δ
  have hterm2 : |G r - G α| < 1 / (2 * (m : ℝ)) := by
    simpa [Real.dist_eq] using hδ hdist
  have htri : |F n k - G α| ≤ |F n k - G r| + |G r - G α| :=
    abs_sub_le (F n k) (G r) (G α)
  have hsum : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
    have h1 : (1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) = 1 :=
      div_mul_cancel₀ 1 (by positivity)
    have h2 : (1 / (m : ℝ)) * (m : ℝ) = 1 :=
      div_mul_cancel₀ 1 (ne_of_gt hm_pos)
    nlinarith
  linarith
