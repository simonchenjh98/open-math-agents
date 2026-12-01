import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1

namespace OMA.Buchi_M5_R1_H2_R1_H1

private noncomputable def f0 (D t : ℝ) : ℝ := Real.sqrt (t ^ 2 - D)
private noncomputable def f1 (D t : ℝ) : ℝ := t / f0 D t
private noncomputable def f2 (D t : ℝ) : ℝ := (-D) / (f0 D t) ^ 3
private noncomputable def f3 (D t : ℝ) : ℝ := (3 * D * t) / (f0 D t) ^ 5
private noncomputable def f4 (D t : ℝ) : ℝ := -(3 * D * (4 * t ^ 2 + D)) / (f0 D t) ^ 7

private lemma hasDerivAt_f0 {D t : ℝ} (hpos : 0 < t ^ 2 - D) :
    HasDerivAt (f0 D) (f1 D t) t := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
    have h := (hasDerivAt_id t).fun_pow 2
    exact h.congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2 - D) (2 * t) t := h1.sub_const D
  have h3 : HasDerivAt (f0 D) ((2 * t) / (2 * f0 D t)) t := h2.sqrt hpos.ne'
  refine h3.congr_deriv ?_
  unfold f1
  exact mul_div_mul_left t (f0 D t) (by norm_num : (2 : ℝ) ≠ 0)

private lemma hasDerivAt_f1 {D t : ℝ} (hpos : 0 < t ^ 2 - D) :
    HasDerivAt (f1 D) (f2 D t) t := by
  have hs_pos : 0 < f0 D t := Real.sqrt_pos.mpr hpos
  have hs_ne : f0 D t ≠ 0 := hs_pos.ne'
  have hsq : (f0 D t) ^ 2 = t ^ 2 - D := Real.sq_sqrt hpos.le
  have hs := hasDerivAt_f0 hpos
  have h := (hasDerivAt_id t).fun_div hs hs_ne
  refine h.congr_deriv ?_
  dsimp only [id_eq]
  unfold f1 f2
  have hnum : 1 * f0 D t - t * (t / f0 D t) = (-D) / f0 D t := by
    rw [eq_div_iff hs_ne]
    have hcancel : t * (t / f0 D t) * f0 D t = t ^ 2 := by
      rw [mul_assoc, div_mul_cancel₀ t hs_ne]
      ring
    nlinarith [hsq, hcancel]
  rw [hnum, div_div]
  congr 1
  ring

private lemma hasDerivAt_f2 {D t : ℝ} (hpos : 0 < t ^ 2 - D) :
    HasDerivAt (f2 D) (f3 D t) t := by
  have hs_pos : 0 < f0 D t := Real.sqrt_pos.mpr hpos
  have hs_ne : f0 D t ≠ 0 := hs_pos.ne'
  have hs := hasDerivAt_f0 hpos
  have hpow : HasDerivAt (fun y : ℝ => (f0 D y) ^ 3) (3 * (f0 D t) ^ 2 * f1 D t) t := by
    have h := hs.fun_pow 3
    exact h.congr_deriv (by push_cast; ring)
  have h := (hasDerivAt_const t (-D)).fun_div hpow (pow_ne_zero 3 hs_ne)
  refine h.congr_deriv ?_
  unfold f1 f3
  have hcancel : (f0 D t) ^ 2 * (t / f0 D t) = f0 D t * t := by
    rw [show (f0 D t) ^ 2 * (t / f0 D t) = f0 D t * (f0 D t * (t / f0 D t)) by ring,
      mul_div_cancel₀ t hs_ne]
  have hnum : 0 * (f0 D t) ^ 3 - (-D) * (3 * (f0 D t) ^ 2 * (t / f0 D t)) =
      3 * D * t * f0 D t := by
    have hmul : 3 * (f0 D t) ^ 2 * (t / f0 D t) = 3 * ((f0 D t) ^ 2 * (t / f0 D t)) := by ring
    rw [hmul, hcancel]
    ring
  rw [hnum, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hs_ne)) (pow_ne_zero 5 hs_ne)]
  ring

private lemma hasDerivAt_f3 {D t : ℝ} (hpos : 0 < t ^ 2 - D) :
    HasDerivAt (f3 D) (f4 D t) t := by
  have hs_pos : 0 < f0 D t := Real.sqrt_pos.mpr hpos
  have hs_ne : f0 D t ≠ 0 := hs_pos.ne'
  have hsq : (f0 D t) ^ 2 = t ^ 2 - D := Real.sq_sqrt hpos.le
  have hs := hasDerivAt_f0 hpos
  have hnum : HasDerivAt (fun y : ℝ => 3 * D * y) (3 * D) t := by
    have h := (hasDerivAt_id t).const_mul (3 * D)
    exact h.congr_deriv (mul_one _)
  have hpow : HasDerivAt (fun y : ℝ => (f0 D y) ^ 5) (5 * (f0 D t) ^ 4 * f1 D t) t := by
    have h := hs.fun_pow 5
    exact h.congr_deriv (by push_cast; ring)
  have h := hnum.fun_div hpow (pow_ne_zero 5 hs_ne)
  refine h.congr_deriv ?_
  unfold f1 f4
  have hcancel : (f0 D t) ^ 4 * (t / f0 D t) = (f0 D t) ^ 3 * t := by
    rw [show (f0 D t) ^ 4 * (t / f0 D t) = (f0 D t) ^ 3 * (f0 D t * (t / f0 D t)) by ring,
      mul_div_cancel₀ t hs_ne]
  have hstep : 3 * D * (f0 D t) ^ 5 - 3 * D * t * (5 * (f0 D t) ^ 4 * (t / f0 D t)) =
      -(3 * D * (4 * t ^ 2 + D)) * (f0 D t) ^ 3 := by
    have h5 : (f0 D t) ^ 5 = (f0 D t) ^ 3 * (f0 D t) ^ 2 := by ring
    have hmul : 5 * (f0 D t) ^ 4 * (t / f0 D t) = 5 * ((f0 D t) ^ 4 * (t / f0 D t)) := by ring
    rw [hmul, hcancel, h5, hsq]
    ring
  rw [hstep, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 5 hs_ne)) (pow_ne_zero 7 hs_ne)]
  ring

private def delta (g : ℝ → ℝ) (t : ℝ) : ℝ := g (t + 1) - g t

private lemma hasDerivAt_delta {g g' : ℝ → ℝ} {t : ℝ}
    (h0 : HasDerivAt g (g' t) t) (h1 : HasDerivAt g (g' (t + 1)) (t + 1)) :
    HasDerivAt (delta g) (delta g' t) t := by
  have hshift : HasDerivAt (fun y : ℝ => g (y + 1)) (g' (t + 1)) t := by
    have hcomp := h1.comp t ((hasDerivAt_id t).add_const (1 : ℝ))
    exact hcomp.congr_deriv (mul_one _)
  exact hshift.fun_sub h0

private lemma hasDerivAt_delta_ge {g g' : ℝ → ℝ} {a : ℝ}
    (h : ∀ t : ℝ, a ≤ t → HasDerivAt g (g' t) t) :
    ∀ t : ℝ, a ≤ t → HasDerivAt (delta g) (delta g' t) t :=
  fun t ht => hasDerivAt_delta (h t ht) (h (t + 1) (by linarith))

private lemma mvt_delta {g g' : ℝ → ℝ} {a : ℝ}
    (h : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt g (g' t) t) :
    ∃ c ∈ Set.Ioo a (a + 1), delta g a = g' c := by
  have hcont : ContinuousOn g (Set.Icc a (a + 1)) :=
    fun t ht => (h t ht).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo a (a + 1), HasDerivAt g (g' t) t :=
    fun t ht => h t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope g g' (by linarith : a < a + 1) hcont hdiff
  refine ⟨c, hc, ?_⟩
  rw [hslope, show a + 1 - a = 1 by ring, div_one]
  rfl

private lemma delta4_eq (g : ℝ → ℝ) (t : ℝ) :
    delta (delta (delta (delta g))) t =
      g (t + 1 + 1 + 1 + 1) - 4 * g (t + 1 + 1 + 1) + 6 * g (t + 1 + 1) -
        4 * g (t + 1) + g t := by
  simp only [delta]
  ring

private lemma pow7_le_pow7 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 7 ≤ b ^ 7 := by
  have hb : 0 ≤ b := ha.trans hab
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  have h3 : a ^ 3 ≤ b ^ 3 := by
    rw [show a ^ 3 = a ^ 2 * a by ring, show b ^ 3 = b ^ 2 * b by ring]
    exact mul_le_mul h2 hab ha (by positivity)
  have h4 : a ^ 4 ≤ b ^ 4 := by
    rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring, show b ^ 4 = b ^ 2 * b ^ 2 by ring]
    exact mul_le_mul h2 h2 (by positivity) (by positivity)
  rw [show a ^ 7 = a ^ 4 * a ^ 3 by ring, show b ^ 7 = b ^ 4 * b ^ 3 by ring]
  exact mul_le_mul h4 h3 (by positivity) (by positivity)

private lemma h1_proof : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H1 := by
  intro x D y0 y1 y2 y3 y4 hx hD hy0 hy1 hy2 hy3 hy4 e0 e1 e2 e3 e4
  by_cases hy0_zero : y0 = 0
  · subst hy0_zero
    have : (0 : ℤ) ≤ (x + 4) ^ 4 := by positivity
    linarith
  have hy0_pos : 0 < y0 := by omega
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hy0R : (0 : ℝ) < (y0 : ℝ) := by exact_mod_cast hy0_pos
  have he0R : (y0 : ℝ) ^ 2 = (x : ℝ) ^ 2 - (D : ℝ) := by exact_mod_cast e0
  have hpos_ge : ∀ t : ℝ, (x : ℝ) ≤ t → 0 < t ^ 2 - (D : ℝ) := by
    intro t ht
    nlinarith [he0R, hy0R, hxR, ht]
  have hd0 : ∀ t : ℝ, (x : ℝ) ≤ t → HasDerivAt (f0 (D : ℝ)) (f1 (D : ℝ) t) t :=
    fun t ht => hasDerivAt_f0 (hpos_ge t ht)
  have hd1 : ∀ t : ℝ, (x : ℝ) ≤ t → HasDerivAt (f1 (D : ℝ)) (f2 (D : ℝ) t) t :=
    fun t ht => hasDerivAt_f1 (hpos_ge t ht)
  have hd2 : ∀ t : ℝ, (x : ℝ) ≤ t → HasDerivAt (f2 (D : ℝ)) (f3 (D : ℝ) t) t :=
    fun t ht => hasDerivAt_f2 (hpos_ge t ht)
  have hd3 : ∀ t : ℝ, (x : ℝ) ≤ t → HasDerivAt (f3 (D : ℝ)) (f4 (D : ℝ) t) t :=
    fun t ht => hasDerivAt_f3 (hpos_ge t ht)
  obtain ⟨t1, ht1, heq1⟩ := mvt_delta (a := (x : ℝ)) (fun t ht =>
    hasDerivAt_delta_ge (hasDerivAt_delta_ge (hasDerivAt_delta_ge hd0)) t ht.1)
  obtain ⟨t2, ht2, heq2⟩ := mvt_delta (a := t1) (fun t ht =>
    hasDerivAt_delta_ge (hasDerivAt_delta_ge hd1) t (by linarith [ht1.1, ht.1]))
  obtain ⟨t3, ht3, heq3⟩ := mvt_delta (a := t2) (fun t ht =>
    hasDerivAt_delta_ge hd2 t (by linarith [ht1.1, ht2.1, ht.1]))
  obtain ⟨t4, ht4, heq4⟩ := mvt_delta (a := t3) (fun t ht =>
    hd3 t (by linarith [ht1.1, ht2.1, ht3.1, ht.1]))
  have hchain : delta (delta (delta (delta (f0 (D : ℝ))))) (x : ℝ) = f4 (D : ℝ) t4 :=
    heq1.trans (heq2.trans (heq3.trans heq4))
  have hf0_0 : f0 (D : ℝ) (x : ℝ) = (y0 : ℝ) := by
    unfold f0
    rw [← he0R, Real.sqrt_sq (by exact_mod_cast hy0)]
  have hf0_1 : f0 (D : ℝ) ((x : ℝ) + 1) = (y1 : ℝ) := by
    have hcast : (y1 : ℝ) ^ 2 = ((x : ℝ) + 1) ^ 2 - (D : ℝ) := by exact_mod_cast e1
    unfold f0
    rw [← hcast, Real.sqrt_sq (by exact_mod_cast hy1)]
  have hf0_2 : f0 (D : ℝ) ((x : ℝ) + 1 + 1) = (y2 : ℝ) := by
    have hcast : (y2 : ℝ) ^ 2 = ((x : ℝ) + 1 + 1) ^ 2 - (D : ℝ) := by
      have h : (y2 : ℝ) ^ 2 = ((x : ℝ) + 2) ^ 2 - (D : ℝ) := by exact_mod_cast e2
      linarith
    unfold f0
    rw [← hcast, Real.sqrt_sq (by exact_mod_cast hy2)]
  have hf0_3 : f0 (D : ℝ) ((x : ℝ) + 1 + 1 + 1) = (y3 : ℝ) := by
    have hcast : (y3 : ℝ) ^ 2 = ((x : ℝ) + 1 + 1 + 1) ^ 2 - (D : ℝ) := by
      have h : (y3 : ℝ) ^ 2 = ((x : ℝ) + 3) ^ 2 - (D : ℝ) := by exact_mod_cast e3
      linarith
    unfold f0
    rw [← hcast, Real.sqrt_sq (by exact_mod_cast hy3)]
  have hf0_4 : f0 (D : ℝ) ((x : ℝ) + 1 + 1 + 1 + 1) = (y4 : ℝ) := by
    have hcast : (y4 : ℝ) ^ 2 = ((x : ℝ) + 1 + 1 + 1 + 1) ^ 2 - (D : ℝ) := by
      have h : (y4 : ℝ) ^ 2 = ((x : ℝ) + 4) ^ 2 - (D : ℝ) := by exact_mod_cast e4
      linarith
    unfold f0
    rw [← hcast, Real.sqrt_sq (by exact_mod_cast hy4)]
  let k : ℤ := y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0
  have hk_eq : (k : ℝ) = f4 (D : ℝ) t4 := by
    rw [← hchain, delta4_eq, hf0_4, hf0_3, hf0_2, hf0_1, hf0_0]
    dsimp only [k]
    push_cast
    ring
  have ht4_gt : (x : ℝ) < t4 := by linarith [ht1.1, ht2.1, ht3.1, ht4.1]
  have ht4_lt : t4 < (x : ℝ) + 4 := by linarith [ht1.2, ht2.2, ht3.2, ht4.2]
  have hs_pos : 0 < f0 (D : ℝ) t4 := Real.sqrt_pos.mpr (hpos_ge t4 ht4_gt.le)
  have hden_pos : 0 < (f0 (D : ℝ) t4) ^ 7 := pow_pos hs_pos 7
  have hnum_pos : 0 < 3 * (D : ℝ) * (4 * t4 ^ 2 + (D : ℝ)) := by nlinarith [hDR]
  have hf4_neg : f4 (D : ℝ) t4 < 0 := by
    unfold f4
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hk_negR : (k : ℝ) < 0 := by linarith
  have hk_negZ : k < 0 := by exact_mod_cast hk_negR
  have hk_le_neg1Z : k ≤ -1 := by omega
  have hf4_le_neg1 : f4 (D : ℝ) t4 ≤ -1 := by
    have hk_leR : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le_neg1Z
    linarith
  have hden_le_num : (f0 (D : ℝ) t4) ^ 7 ≤ 3 * (D : ℝ) * (4 * t4 ^ 2 + (D : ℝ)) := by
    unfold f4 at hf4_le_neg1
    have hmul := (div_le_iff₀ hden_pos).mp hf4_le_neg1
    linarith
  have hy0_le_s : (y0 : ℝ) ≤ f0 (D : ℝ) t4 := by
    rw [← hf0_0]
    unfold f0
    exact Real.sqrt_le_sqrt (by nlinarith [hxR, ht4_gt])
  have hy0_pow7 : (y0 : ℝ) ^ 7 ≤ (f0 (D : ℝ) t4) ^ 7 := pow7_le_pow7 hy0R.le hy0_le_s
  have hD_le : (D : ℝ) ≤ ((x : ℝ) + 4) ^ 2 := by nlinarith [he0R, hxR]
  have ht4_sq : t4 ^ 2 ≤ ((x : ℝ) + 4) ^ 2 := by nlinarith [hxR, ht4_gt, ht4_lt]
  have h4t_le : 4 * t4 ^ 2 + (D : ℝ) ≤ 5 * ((x : ℝ) + 4) ^ 2 := by linarith
  have hprod_le : (D : ℝ) * (4 * t4 ^ 2 + (D : ℝ)) ≤
      ((x : ℝ) + 4) ^ 2 * (5 * ((x : ℝ) + 4) ^ 2) :=
    mul_le_mul hD_le h4t_le (by positivity) (by positivity)
  have hreal_final : (y0 : ℝ) ^ 7 ≤ 15 * ((x : ℝ) + 4) ^ 4 := by
    have h3eq : 3 * (D : ℝ) * (4 * t4 ^ 2 + (D : ℝ)) =
        3 * ((D : ℝ) * (4 * t4 ^ 2 + (D : ℝ))) := by ring
    have h5eq : ((x : ℝ) + 4) ^ 2 * (5 * ((x : ℝ) + 4) ^ 2) = 5 * ((x : ℝ) + 4) ^ 4 := by ring
    linarith
  exact_mod_cast hreal_final

end OMA.Buchi_M5_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H1 :=
  OMA.Buchi_M5_R1_H2_R1_H1.h1_proof
