import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R2.H1 := by
  intro hcore ε hε
  obtain ⟨j0, hj0⟩ := exists_nat_gt (4 / ε)
  set j : ℕ := max j0 1
  have hj1 : 1 ≤ j := le_max_right j0 1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hj1)
  have hjε : (4 : ℝ) ≤ (j : ℝ) * ε := by
    have h1 : 4 / ε < (j : ℝ) := lt_of_lt_of_le hj0 (Nat.cast_le.mpr (le_max_left j0 1))
    have h2 : 4 / ε * ε < (j : ℝ) * ε := mul_lt_mul_of_pos_right h1 hε
    rw [div_mul_cancel₀ 4 (ne_of_gt hε)] at h2
    exact h2.le
  obtain ⟨X, hX⟩ := hcore j hj1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp1 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp (1 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexphalf : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      by_contra hc
      push_neg at hc
      nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    rw [← Real.log_exp ((1 : ℝ) / 2)]
    exact Real.log_le_log (Real.exp_pos ((1 : ℝ) / 2)) hexphalf
  rw [Filter.eventually_atTop]
  refine ⟨max (X : ℝ) 3, fun x hx n hn H hrun => ?_⟩
  have hxX : (X : ℝ) ≤ x := le_trans (le_max_left (X : ℝ) 3) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right (X : ℝ) 3) hx
  set m : ℕ := ⌈x⌉₊
  have hx_le_m : x ≤ (m : ℝ) := Nat.le_ceil x
  have hXm : X ≤ m := by exact_mod_cast le_trans hxX hx_le_m
  have hnm : n < m := by exact_mod_cast lt_of_lt_of_le hn hx_le_m
  have hm0 : m ≠ 0 := by
    intro hm
    have hmR : (m : ℝ) = 0 := by exact_mod_cast hm
    linarith
  have hcore_m : j * H ≤ Nat.log 2 m := hX m hXm n hnm H hrun
  have hpow_nat : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
  have hpow_real : ((2 : ℝ) ^ Nat.log 2 m) ≤ (m : ℝ) := by exact_mod_cast hpow_nat
  have hm_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm_le_sq : (m : ℝ) ≤ x ^ 2 := by nlinarith
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m := by positivity
  have hlog_ineq : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log (x ^ 2) :=
    Real.log_le_log h2pow_pos (le_trans hpow_real hm_le_sq)
  rw [Real.log_pow, Real.log_pow] at hlog_ineq
  have hlog_m : (Nat.log 2 m : ℝ) ≤ 4 * Real.log x := by
    have hnat_nonneg : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg (Nat.log 2 m)
    have h2cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2cast] at hlog_ineq
    nlinarith
  have hcore_real : (j : ℝ) * (H : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast hcore_m
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hmul : (j : ℝ) * (H : ℝ) ≤ (j : ℝ) * (ε * Real.log x) := by
    calc
      (j : ℝ) * (H : ℝ) ≤ (Nat.log 2 m : ℝ) := hcore_real
      _ ≤ 4 * Real.log x := hlog_m
      _ ≤ ((j : ℝ) * ε) * Real.log x := mul_le_mul_of_nonneg_right hjε hlogx_nonneg
      _ = (j : ℝ) * (ε * Real.log x) := by ring
  exact le_of_mul_le_mul_left hmul hj_pos
