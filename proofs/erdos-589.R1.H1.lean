import OMAReductions.R_erdos_589_R1

-- Step erdos-589.R1.H1: hypothesis H1 of reduction erdos-589.R1
-- Credit: @simonchenjh98

private lemma lt_sq_of_lt {a b : ℝ} (hb : 0 ≤ b) (h : b < a) : b ^ 2 < a ^ 2 := by
  have ha : 0 < a := lt_of_le_of_lt hb h
  have h1 : b * b ≤ b * a := mul_le_mul_of_nonneg_left (le_of_lt h) hb
  have h2 : b * a < a * a := mul_lt_mul_of_pos_right h ha
  have s1 : b ^ 2 = b * b := sq b
  have s2 : a ^ 2 = a * a := sq a
  linarith

private lemma le_of_pow_twelve_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 12 ≤ b ^ 12) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  have h2 : b ^ 2 < a ^ 2 := lt_sq_of_lt hb hlt
  have h3 : b ^ 3 < a ^ 3 := by
    have ha : 0 < a := lt_of_le_of_lt hb hlt
    have hm1 : b ^ 2 * b ≤ a ^ 2 * b := mul_le_mul_of_nonneg_right (le_of_lt h2) hb
    have hm2 : a ^ 2 * b < a ^ 2 * a := mul_lt_mul_of_pos_left hlt (pow_pos ha 2)
    have e1 : b ^ 3 = b ^ 2 * b := by ring
    have e2 : a ^ 3 = a ^ 2 * a := by ring
    linarith
  have h6 : b ^ 6 < a ^ 6 := by
    have h3' := lt_sq_of_lt (pow_nonneg hb 3) h3
    have e1 : b ^ 6 = (b ^ 3) ^ 2 := by ring
    have e2 : a ^ 6 = (a ^ 3) ^ 2 := by ring
    linarith
  have h12 : b ^ 12 < a ^ 12 := by
    have h6' := lt_sq_of_lt (pow_nonneg hb 6) h6
    have e1 : b ^ 12 = (b ^ 6) ^ 2 := by ring
    have e2 : a ^ 12 = (a ^ 6) ^ 2 := by ring
    linarith
  linarith

private lemma isLittleO_id_of_isBigO_five_sixths_plus_eps (f : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (f n : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 6 + ε))) :
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (f n : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (h ((1 : ℝ) / 12) (by norm_num))
  set C' : ℝ := max C 1
  have hC'_ge : C ≤ C' := le_max_left _ _
  have hC'_pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set N₀ : ℕ := max 1 (Nat.ceil ((C' / ε) ^ 12))
  have hgeN₀ : ∀ᶠ n : ℕ in Filter.atTop, N₀ ≤ n :=
    Filter.eventually_atTop.mpr ⟨N₀, fun _ hn => hn⟩
  refine (hgeN₀.and hC).mono fun n ⟨hn, hCn⟩ => ?_
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hceil_le : (C' / ε) ^ 12 ≤ (n : ℝ) := by
    have h1 : (C' / ε) ^ 12 ≤ (Nat.ceil ((C' / ε) ^ 12) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((C' / ε) ^ 12) : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have h3 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6 + (1 : ℝ) / 12) :=
    Real.rpow_nonneg (le_of_lt hn0) _
  rw [Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg] at hCn
  rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hn0)]
  have hstep1 : ‖(f n : ℝ)‖ ≤ C' * (n : ℝ) ^ ((5 : ℝ) / 6 + (1 : ℝ) / 12) :=
    le_trans hCn (mul_le_mul_of_nonneg_right hC'_ge hrpow_nonneg)
  have hstep2 : C' * (n : ℝ) ^ ((5 : ℝ) / 6 + (1 : ℝ) / 12) ≤ ε * (n : ℝ) := by
    refine le_of_pow_twelve_le (mul_nonneg (le_of_lt hε) (le_of_lt hn0)) ?_
    have hrpow12 : ((n : ℝ) ^ ((5 : ℝ) / 6 + (1 : ℝ) / 12)) ^ (12 : ℕ) = (n : ℝ) ^ (11 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn0)]
      have hexp : ((5 : ℝ) / 6 + (1 : ℝ) / 12) * ((12 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hC12 : C' ^ 12 ≤ ε ^ 12 * (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hceil_le (pow_nonneg (le_of_lt hε) 12)
      rw [div_pow, div_mul_cancel₀ _ (ne_of_gt (pow_pos hε 12))] at hm
      linarith
    have hmul := mul_le_mul_of_nonneg_right hC12 (pow_nonneg (le_of_lt hn0) 11)
    rw [mul_pow, hrpow12, mul_pow]
    have hrhs : (ε ^ 12 * (n : ℝ)) * (n : ℝ) ^ 11 = ε ^ 12 * (n : ℝ) ^ 12 := by ring
    linarith
  exact le_trans hstep1 hstep2

theorem OMA.solution : OMA.R_erdos_589_R1.H1 := by
  unfold OMA.R_erdos_589_R1.H1
  exact isLittleO_id_of_isBigO_five_sixths_plus_eps _
