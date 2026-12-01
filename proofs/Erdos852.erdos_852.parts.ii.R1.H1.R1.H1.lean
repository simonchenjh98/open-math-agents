import OMAReductions.R_Erdos852_erdos_852_parts_ii_R1_H1_R1

open Erdos852 Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R1_H1_R1.H1 := by
  intro h2
  obtain ⟨C, K, hCpos, hbound⟩ := h2
  have hCpos_r : (0 : ℝ) < 8 * (C : ℝ) := by positivity
  refine ⟨8 * (C : ℝ), hCpos_r, ?_⟩
  rw [Filter.eventually_atTop]
  let M : ℕ := max K 16
  refine ⟨(2 : ℝ) ^ M, ?_⟩
  intro x hx n hnx H hrun
  have hM16 : 16 ≤ M := le_max_right K 16
  have hMK : K ≤ M := le_max_left K 16
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx
  let m : ℕ := Nat.floor x
  have hm_ge_pow : 2 ^ M ≤ m := by
    have h1 : ((2 ^ M : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    exact Nat.le_floor h1
  have hn_le_m : n ≤ m := Nat.le_floor hnx.le
  let k : ℕ := Nat.log 2 m + 1
  have hlog2m_ge : M ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hm_ge_pow
  have hk_ge_16 : 16 ≤ k := by dsimp [k]; omega
  have hk_ge_K : K ≤ k := by dsimp [k]; omega
  have hm_lt_pow : m < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  have hn_lt_pow : n < 2 ^ k := lt_of_le_of_lt hn_le_m hm_lt_pow
  have hrun_nat : H * Nat.log 2 k ≤ C * k := hbound k hk_ge_K n hn_lt_pow H hrun
  -- Log 2 bounds: 1/2 ≤ log 2 ≤ 1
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
  -- Upper bound on k: k ≤ 4 * log x, and log x > 1
  have hm_ne : m ≠ 0 := by
    have : 0 < 2 ^ M := pow_pos (by norm_num : 0 < 2) M
    omega
  have hpow_le_m : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm_ne
  have hpow_le_x : (2 : ℝ) ^ Nat.log 2 m ≤ x := by
    have h1 : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpow_le_m
    have h2 : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    push_cast at h1
    linarith
  have hlogx_ge : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m) hpow_le_x
    rwa [Real.log_pow] at h1
  have hlogx_ge_half : (Nat.log 2 m : ℝ) / 2 ≤ Real.log x := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlog2_ge hnn
    linarith
  have hk_le_4logx : (k : ℝ) ≤ 4 * Real.log x := by
    have h16 : (16 : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast (le_trans hM16 hlog2m_ge)
    have hk_eq : (k : ℝ) = (Nat.log 2 m : ℝ) + 1 := by dsimp [k]; push_cast; rfl
    linarith
  have hlogx_gt1 : (1 : ℝ) < Real.log x := by
    have h16 : (16 : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast (le_trans hM16 hlog2m_ge)
    linarith
  have hllx_pos : (0 : ℝ) < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  -- Upper bound on log(log x) ≤ 2 * Nat.log 2 k
  have hx_lt_powk : x < (2 : ℝ) ^ k := by
    have h1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 ^ k)
    push_cast at h2
    linarith
  have hlogx_le_k : Real.log x ≤ (k : ℝ) := by
    have h1 := Real.log_le_log hx_pos hx_lt_powk.le
    rw [Real.log_pow] at h1
    have hmul := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg k)
    linarith
  have hlogk_le : Real.log (k : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by
    have hk_lt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    have hk_lt_r : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) := by exact_mod_cast hk_lt
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h1 := Real.log_le_log hk_pos_r hk_lt_r.le
    rw [Real.log_pow] at h1
    have hmul := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg (Nat.log 2 k + 1))
    push_cast at hmul
    linarith
  have hlog2k_ge4 : 4 ≤ Nat.log 2 k :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ k)
  have hllx_le : Real.log (Real.log x) ≤ 2 * (Nat.log 2 k : ℝ) := by
    have h1 := Real.log_le_log (by linarith : (0 : ℝ) < Real.log x) hlogx_le_k
    have h4 : (4 : ℝ) ≤ (Nat.log 2 k : ℝ) := by exact_mod_cast hlog2k_ge4
    linarith
  -- Combine
  have hrun_r : (H : ℝ) * (Nat.log 2 k : ℝ) ≤ (C : ℝ) * (k : ℝ) := by exact_mod_cast hrun_nat
  rw [le_div_iff₀ hllx_pos]
  calc
    (H : ℝ) * Real.log (Real.log x)
        ≤ (H : ℝ) * (2 * (Nat.log 2 k : ℝ)) := mul_le_mul_of_nonneg_left hllx_le (Nat.cast_nonneg H)
    _ = 2 * ((H : ℝ) * (Nat.log 2 k : ℝ)) := by ring
    _ ≤ 2 * ((C : ℝ) * (k : ℝ)) := by linarith
    _ ≤ 2 * ((C : ℝ) * (4 * Real.log x)) := by
      have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
      have := mul_le_mul_of_nonneg_left hk_le_4logx hC_nn
      linarith
    _ = 8 * (C : ℝ) * Real.log x := by ring
