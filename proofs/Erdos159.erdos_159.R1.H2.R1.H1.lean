import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1
import Mathlib

-- Step Erdos159.erdos_159.R1.H2.R1.H1: hypothesis H1 of reduction Erdos159.erdos_159.R1.H2.R1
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

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1.H1 := by
  rintro ⟨k, A, hk, hA, hbound⟩
  have hk_pos : 0 < k := by omega
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos_real
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hinv_le1 : 1 / (k : ℝ) ≤ 1 := by
    have h1 : (1 / (k : ℝ)) * (k : ℝ) = 1 := div_mul_cancel₀ 1 hk_ne
    nlinarith
  have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  refine ⟨1 / (k : ℝ), (A : ℝ), hinv_pos, hinv_le1, hA_ge1, ?_⟩
  intro n m G S hn hc4 hkn hdeg hpack
  have hnat := hbound n m G S hn hc4 hkn hdeg hpack
  have hreal : (S.card : ℝ) ^ k ≤ (A : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1) := by
    have hc : ((S.card ^ k : ℕ) : ℝ) ≤ ((A ^ k * n ^ (2 * k - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_pow, Nat.cast_mul] using hc
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrhs : ((A : ℝ) * (n : ℝ) ^ (2 - 1 / (k : ℝ))) ^ k =
      (A : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 - 1 / (k : ℝ))) k, ← Real.rpow_mul hn_nn]
    have hexp : (2 - 1 / (k : ℝ)) * (k : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [sub_mul, div_mul_cancel₀ 1 hk_ne]
    rw [hexp, Real.rpow_natCast]
  rw [← hrhs] at hreal
  have hrhs_nn : 0 ≤ (A : ℝ) * (n : ℝ) ^ (2 - 1 / (k : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg A) (Real.rpow_nonneg hn_nn _)
  exact le_of_pow_le_pow_pos hk (Nat.cast_nonneg S.card) hrhs_nn hreal
