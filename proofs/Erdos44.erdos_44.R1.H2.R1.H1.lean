import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1
import Mathlib

-- Step Erdos44.erdos_44.R1.H2.R1.H1: hypothesis H1 of reduction Erdos44.erdos_44.R1.H2.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P hP δ hδ L
  let m : ℕ := Nat.ceil (1 / δ) + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨M, hML, S, hPM, hsq⟩ := hP m hm1 L
  refine ⟨M, hML, S, hPM, ?_⟩
  by_cases h1d : 1 - δ ≤ 0
  · have h1 : (1 - δ) * Real.sqrt (M : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1d (Real.sqrt_nonneg _)
    exact le_trans h1 (Nat.cast_nonneg _)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
    have hm_ge : 1 / δ ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (1 / δ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_succ (Nat.ceil (1 / δ))
      linarith
    have h1_le : 1 ≤ (m : ℝ) * δ := by
      have h1 : (1 / δ) * δ = 1 := div_mul_cancel₀ 1 (ne_of_gt hδ)
      have h2 : (1 / δ) * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right hm_ge (le_of_lt hδ)
      linarith
    have hlin : (1 - δ) * (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
      linarith
    have hsq_real : (((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ)) ^ 2 ≤
        ((m : ℝ) * (S.card : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      have hc : (((m - 1) ^ 2 * M : ℕ) : ℝ) ≤ (((m * S.card) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsq
      simpa [Nat.cast_pow, Nat.cast_mul] using hc
    have hsqrt_le : ((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) ≤ (m : ℝ) * (S.card : ℝ) := by
      have ha : 0 ≤ ((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      have hb : 0 ≤ (m : ℝ) * (S.card : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    have hstep : (1 - δ) * (m : ℝ) * Real.sqrt (M : ℝ) ≤
        ((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) :=
      mul_le_mul_of_nonneg_right hlin (Real.sqrt_nonneg _)
    nlinarith
