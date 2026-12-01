import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
import Mathlib

-- Step Erdos687.erdos_687.parts.iii.R2.H2.R1.H1: hypothesis H1 of reduction Erdos687.erdos_687.parts.iii.R2_H2_R1
-- Credit: @simonchenjh98

private lemma pow_le_pow_of_le_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := pow_le_pow_of_le_nonneg ha hab n
      have hbn : 0 ≤ b ^ n := pow_nonneg (le_trans ha hab) n
      have han : 0 ≤ a ^ n := pow_nonneg ha n
      rw [pow_succ, pow_succ]
      nlinarith

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  let k : ℕ := Nat.ceil (1 / ε) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos_real
  have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
  have hk_ge : 1 / ε ≤ (k : ℝ) := by
    have h1 : (Nat.ceil (1 / ε) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.le_succ (Nat.ceil (1 / ε))
    linarith
  have hinv_le : 1 / (k : ℝ) ≤ ε := by
    have h1 : (1 / ε) * ε = 1 := div_mul_cancel₀ 1 (ne_of_gt hε)
    have h2 : (1 / ε) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hk_ge (le_of_lt hε)
    have h3 : (1 / (k : ℝ)) * (k : ℝ) = 1 := div_mul_cancel₀ 1 hk_ne
    nlinarith
  refine ⟨k, hk_pos, ?_⟩
  intro x B hxB
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (Nat.succ_ne_zero k)]
    exact Nat.zero_le _
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
    have hx0_real : (0 : ℝ) ≤ (x : ℝ) := le_trans zero_le_one hx1
    have hstep1 : (x : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (x : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hstep2 : (x : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (B : ℝ) := le_trans hstep1 hxB
    have hstep2_nn : 0 ≤ (x : ℝ) ^ (1 + 1 / (k : ℝ)) := Real.rpow_nonneg hx0_real _
    have hpow : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ (B : ℝ) ^ k :=
      pow_le_pow_of_le_nonneg hstep2_nn hstep2 k
    have hlhs : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = ((x ^ (k + 1) : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ (1 + 1 / (k : ℝ))) k]
      rw [← Real.rpow_mul hx0_real]
      have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        rw [add_mul, one_mul, div_mul_cancel₀ 1 hk_ne, Nat.cast_add, Nat.cast_one]
      rw [hexp, Real.rpow_natCast, Nat.cast_pow]
    have hcast : ((x ^ (k + 1) : ℕ) : ℝ) ≤ ((B ^ k : ℕ) : ℝ) := by
      rw [← hlhs, Nat.cast_pow]
      exact hpow
    exact Nat.cast_le.mp hcast
