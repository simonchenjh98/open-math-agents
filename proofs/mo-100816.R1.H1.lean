import OMAReductions.R_mo_100816_R1

-- Step mo-100816.R1.H1: hypothesis H1 of reduction mo-100816.R1
-- Credit: @simonchenjh98

private lemma pow_mono_base {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : 0 ≤ b := le_trans ha hab
    have h1 : a ^ n * a ≤ b ^ n * a := mul_le_mul_of_nonneg_right ih ha
    have h2 : b ^ n * a ≤ b ^ n * b := mul_le_mul_of_nonneg_left hab (pow_nonneg hb n)
    have e1 : a ^ (n + 1) = a ^ n * a := by ring
    have e2 : b ^ (n + 1) = b ^ n * b := by ring
    linarith

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h := pow_mono_base (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) n
      rwa [one_pow] at h
    have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by ring
    push_cast
    linarith

private lemma pow_isLittleO_of_forall_pow_le (f : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n → (k : ℝ) ^ n ≤ (f n : ℝ)) :
    ∀ k : ℕ, Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (k : ℝ) ^ n) (fun n : ℕ => (f n : ℝ)) := by
  intro k
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set m : ℕ := max (2 * k) 2
  obtain ⟨M, hM⟩ := h m
  set N₀ : ℕ := max M (Nat.ceil (1 / ε))
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hceil : 1 / ε ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil (1 / ε)) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  have h2pow : 1 / ε ≤ (2 : ℝ) ^ n := le_trans hceil (nat_le_two_pow n)
  have heps2 : 1 ≤ ε * (2 : ℝ) ^ n := by
    have hm := mul_le_mul_of_nonneg_left h2pow (le_of_lt hε)
    have h1 : ε * (1 / ε) = 1 := by
      rw [mul_comm]
      exact div_mul_cancel₀ 1 (ne_of_gt hε)
    linarith
  have hm_ge : (2 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by
    have hle : 2 * k ≤ m := le_max_left _ _
    have hR := (Nat.cast_le (α := ℝ)).mpr hle
    push_cast at hR
    exact hR
  have hpow_le : (2 : ℝ) ^ n * (k : ℝ) ^ n ≤ (m : ℝ) ^ n := by
    have hmul : ((2 : ℝ) * (k : ℝ)) ^ n ≤ (m : ℝ) ^ n :=
      pow_mono_base (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hm_ge n
    rwa [mul_pow] at hmul
  have hfn : (2 : ℝ) ^ n * (k : ℝ) ^ n ≤ (f n : ℝ) := le_trans hpow_le (hM n hnM)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) n),
    abs_of_nonneg (Nat.cast_nonneg (f n))]
  have hstep1 : (k : ℝ) ^ n ≤ ε * ((2 : ℝ) ^ n * (k : ℝ) ^ n) := by
    have hm := mul_le_mul_of_nonneg_right heps2 (pow_nonneg (Nat.cast_nonneg k) n)
    have hr : ε * (2 : ℝ) ^ n * (k : ℝ) ^ n = ε * ((2 : ℝ) ^ n * (k : ℝ) ^ n) := by ring
    linarith
  have hstep2 : ε * ((2 : ℝ) ^ n * (k : ℝ) ^ n) ≤ ε * (f n : ℝ) :=
    mul_le_mul_of_nonneg_left hfn (le_of_lt hε)
  exact le_trans hstep1 hstep2

theorem OMA.solution : OMA.R_mo_100816_R1.H1 := by
  unfold OMA.R_mo_100816_R1.H1
  exact pow_isLittleO_of_forall_pow_le _
