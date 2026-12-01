import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1
import Mathlib

-- Step Erdos325.erdos_325.R1.H2.R1.H1: hypothesis H1 of reduction Erdos325.erdos_325.R1.H2.R1
-- Credit: @simonchenjh98

private lemma pow_lt_pow_of_lt_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ n : ℕ, 1 ≤ n → a ^ n < b ^ n
  | 0, hn => by omega
  | 1, _ => by simpa using hab
  | n + 2, _ => by
      have ih := pow_lt_pow_of_lt_nonneg ha hab (n + 1) (by omega)
      have han : 0 ≤ a ^ (n + 1) := pow_nonneg ha (n + 1)
      have hbn : 0 < b ^ (n + 1) := pow_pos (lt_of_le_of_lt ha hab) (n + 1)
      rw [pow_succ, pow_succ]
      nlinarith

private lemma le_of_pow_le_pow_pos {a b : ℝ} {k : ℕ} (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  have hpow : b ^ k < a ^ k := pow_lt_pow_of_lt_nonneg hb hlt k hk
  linarith

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R1_H2_R1.H1 := by
  intro f
  rintro ⟨m, A, hm, hbound⟩
  have hm_pos : 0 < m := by omega
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos_real
  have hA_le_pow : A ≤ (max A 1) ^ m := by
    have hM1 : 1 ≤ max A 1 := le_max_right A 1
    have hpow1 : 1 ≤ (max A 1) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have hsplit : (max A 1) ^ m = (max A 1) * (max A 1) ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ]
      ring
    calc A ≤ max A 1 := le_max_left A 1
      _ = max A 1 * 1 := (Nat.mul_one _).symm
      _ ≤ max A 1 * (max A 1) ^ (m - 1) := Nat.mul_le_mul_left _ hpow1
      _ = (max A 1) ^ m := hsplit.symm
  refine ⟨1 / (m : ℝ), by positivity, ((max A 1 : ℕ) : ℝ), fun B => ?_⟩
  have hnat : f B ^ m ≤ (max A 1) ^ m * B ^ (3 * m - 1) :=
    le_trans (hbound B) (Nat.mul_le_mul_right _ hA_le_pow)
  have hreal : (f B : ℝ) ^ m ≤ ((max A 1 : ℕ) : ℝ) ^ m * (B : ℝ) ^ (3 * m - 1) := by
    have hc : ((f B ^ m : ℕ) : ℝ) ≤ (((max A 1) ^ m * B ^ (3 * m - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_pow, Nat.cast_mul] using hc
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hrhs : (((max A 1 : ℕ) : ℝ) * (B : ℝ) ^ (3 - 1 / (m : ℝ))) ^ m =
      ((max A 1 : ℕ) : ℝ) ^ m * (B : ℝ) ^ (3 * m - 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((B : ℝ) ^ (3 - 1 / (m : ℝ))) m, ← Real.rpow_mul hB_nn]
    have hexp : (3 - 1 / (m : ℝ)) * (m : ℝ) = ((3 * m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [sub_mul, div_mul_cancel₀ 1 hm_ne]
    rw [hexp, Real.rpow_natCast]
  rw [← hrhs] at hreal
  have hrhs_nn : 0 ≤ ((max A 1 : ℕ) : ℝ) * (B : ℝ) ^ (3 - 1 / (m : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hB_nn _)
  exact le_of_pow_le_pow_pos hm (Nat.cast_nonneg (f B)) hrhs_nn hreal
