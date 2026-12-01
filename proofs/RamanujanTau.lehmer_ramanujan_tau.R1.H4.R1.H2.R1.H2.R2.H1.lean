import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace OMA.P_RamanujanTau_R2_H1

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries Filter
open PowerSeries PowerSeries.WithPiTopology
open scoped ArithmeticFunction.sigma Topology

private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by
  have hspec (n : ℕ) (hn : n ≠ 0) :
      ∑ k ∈ Finset.range (n + 1),
        ((k + (n - k)).choose (n - k) : ℚ) / ((n - k : ℕ) + 1) * bernoulli k = 0 := by
    have h := bernoulli_spec' n
    rw [if_neg hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    exact h
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 1 / 6 := by simp [bernoulli_two]
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by norm_num)
  have h4 : bernoulli 4 = -1 / 30 := by
    have hs := hspec 4 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3] at hs
    norm_num [show Nat.choose 4 2 = 6 by decide] at hs
    linarith
  have h6 : bernoulli 6 = 1 / 42 := by
    have hs := hspec 6 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5] at hs
    norm_num [show Nat.choose 6 4 = 15 by decide, show Nat.choose 6 2 = 15 by decide] at hs
    linarith
  have hs := hspec 8 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7] at hs
  norm_num [show Nat.choose 8 6 = 28 by decide, show Nat.choose 8 4 = 70 by decide,
    show Nat.choose 8 2 = 28 by decide] at hs
  linarith

private lemma bernoulli_twelve : bernoulli 12 = -691 / 2730 := by
  have hspec (n : ℕ) (hn : n ≠ 0) :
      ∑ k ∈ Finset.range (n + 1),
        ((k + (n - k)).choose (n - k) : ℚ) / ((n - k : ℕ) + 1) * bernoulli k = 0 := by
    have h := bernoulli_spec' n
    rw [if_neg hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    exact h
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 1 / 6 := by simp [bernoulli_two]
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by norm_num)
  have h11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd ⟨5, rfl⟩ (by norm_num)
  have h4 : bernoulli 4 = -1 / 30 := by
    have hs := hspec 4 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3] at hs
    norm_num [show Nat.choose 4 2 = 6 by decide] at hs
    linarith
  have h6 : bernoulli 6 = 1 / 42 := by
    have hs := hspec 6 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5] at hs
    norm_num [show Nat.choose 6 4 = 15 by decide, show Nat.choose 6 2 = 15 by decide] at hs
    linarith
  have h8 : bernoulli 8 = -1 / 30 := bernoulli_eight
  have h10 : bernoulli 10 = 5 / 66 := by
    have hs := hspec 10 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8,
      h9] at hs
    norm_num [show Nat.choose 10 8 = 45 by decide, show Nat.choose 10 6 = 210 by decide,
      show Nat.choose 10 4 = 210 by decide, show Nat.choose 10 2 = 45 by decide] at hs
    linarith
  have hs := hspec 12 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11] at hs
  norm_num [show Nat.choose 12 10 = 66 by decide, show Nat.choose 12 8 = 495 by decide,
    show Nat.choose 12 6 = 924 by decide, show Nat.choose 12 4 = 495 by decide,
    show Nat.choose 12 2 = 66 by decide] at hs
  linarith

private lemma tendstoLocallyUniformlyOn_const_fun {ι : Type*} {l : Filter ι} {s : Set ℂ}
    (f : ℂ → ℂ) : TendstoLocallyUniformlyOn (fun _ : ι => f) f l s :=
  fun _ hu _ _ => ⟨s, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

private lemma tendstoLocallyUniformlyOn_pow {ι : Type*} {l : Filter ι} {s : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (k : ℕ)
    (hF : TendstoLocallyUniformlyOn F f l s) (hf : ContinuousOn f s) :
    TendstoLocallyUniformlyOn (fun n z => (F n z) ^ k) (fun z => (f z) ^ k) l s := by
  induction k with
  | zero =>
    simpa only [pow_zero] using tendstoLocallyUniformlyOn_const_fun (l := l) (s := s) (fun _ => (1 : ℂ))
  | succ k ih =>
    simp_rw [pow_succ]
    exact ih.mul₀ hF (hf.pow k) hf

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (m : ℕ)
    (hF : TendstoLocallyUniformlyOn F f l U)
    (hdiff : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv m (F n)) (iteratedDeriv m f) l U := by
  have hdiff_iter : ∀ k : ℕ, ∀ᶠ n in l, DifferentiableOn ℂ (iteratedDeriv k (F n)) U := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hdiff
    | succ k ih =>
      filter_upwards [ih] with n hn
      rw [iteratedDeriv_succ]
      exact (hn.analyticOnNhd hU).deriv.differentiableOn
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hF
  | succ m ih =>
    have hd := ih.deriv (hdiff_iter m) hU
    simpa only [iteratedDeriv_succ, Function.comp_def] using hd

private lemma poly_contDiffAt (p : Polynomial ℂ) (m : ℕ) (z : ℂ) :
    ContDiffAt ℂ m (fun w => p.eval w) z := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have : (fun w => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [this]
    exact ihp.add ihq
  | monomial k a =>
    have : (fun w => (Polynomial.monomial k a).eval w) = fun w => a * w ^ k := by
      ext w; exact Polynomial.eval_monomial
    rw [this]
    exact contDiffAt_const.mul (contDiffAt_id.pow k)

private lemma iteratedDeriv_poly_eval_zero (p : Polynomial ℂ) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (fun w => p.eval w) 0 = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hev : (fun w => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [hev, iteratedDeriv_fun_add (poly_contDiffAt p m 0) (poly_contDiffAt q m 0),
      mul_add, ihp, ihq, Polynomial.coeff_add]
  | monomial k a =>
    have hev : (fun w => (Polynomial.monomial k a).eval w) = fun w => a * w ^ k := by
      ext w; exact Polynomial.eval_monomial
    rw [hev, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Polynomial.coeff_monomial]
    by_cases hmk : k = m
    · subst hmk
      simp only [↓reduceIte]
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac]
    · have hne : m ≠ k := Ne.symm hmk
      simp [hmk, hne]

private lemma discriminant_qExpansion_coeff_eq_tau (m : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff m = (RamanujanTau.τ m : ℂ) := by
  let G : Finset ℕ → ℂ → ℂ := fun s q => ∏ i ∈ s, (1 - q ^ (i + 1))
  let g : ℂ → ℂ := fun q => ∏' i : ℕ, (1 - q ^ (i + 1))
  let F : Finset ℕ → ℂ → ℂ := fun s q => q * (G s q) ^ 24
  let f : ℂ → ℂ := fun q => q * (g q) ^ 24
  have hG : TendstoLocallyUniformlyOn G g atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hG24 : TendstoLocallyUniformlyOn (fun s q => (G s q) ^ 24) (fun q => (g q) ^ 24)
      atTop (Metric.ball (0 : ℂ) 1) :=
    tendstoLocallyUniformlyOn_pow 24 hG hg_cont
  have hF : TendstoLocallyUniformlyOn F f atTop (Metric.ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_const_fun (fun q : ℂ => q)).mul₀ hG24 continuousOn_id
      (hg_cont.pow 24)
  have hF_diff : ∀ᶠ s in atTop, DifferentiableOn ℂ (F s) (Metric.ball (0 : ℂ) 1) :=
    Eventually.of_forall fun s => by
      have hdG : DifferentiableOn ℂ (G s) (Metric.ball (0 : ℂ) 1) := by
        simpa [G, Finset.prod_fn] using
          DifferentiableOn.finsetProd (fun i (_ : i ∈ s) => (by fun_prop :
            DifferentiableOn ℂ (fun q : ℂ => 1 - q ^ (i + 1)) (Metric.ball (0 : ℂ) 1)))
      exact differentiableOn_id.mul (hdG.pow 24)
  have hiter := tendstoLocallyUniformlyOn_iteratedDeriv m hF hF_diff Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have htend1 : Tendsto (fun s : Finset ℕ => ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (F s) 0)
      atTop (𝓝 (((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0)) :=
    (hiter.tendsto_at h0).const_mul _
  have heqOn : Set.EqOn (cuspFunction 1 ModularForm.discriminant) f (Metric.ball (0 : ℂ) 1) := by
    intro q hq
    rw [ModularForm.discriminant_cuspFunction_eqOn hq]
    have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    dsimp [f, g]
    rw [(ModularForm.multipliable_one_sub_pow hq').tprod_pow 24]
  have hlim_eq : ((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0 =
      (qExpansion 1 ModularForm.discriminant).coeff m := by
    rw [qExpansion_coeff, heqOn.iteratedDeriv_of_isOpen Metric.isOpen_ball m h0]
  rw [hlim_eq] at htend1
  let P : Finset ℕ → Polynomial ℤ := fun s =>
    Polynomial.X * (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1))) ^ 24
  have hF_eval (s : Finset ℕ) :
      ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (F s) 0 = (((P s).coeff m : ℤ) : ℂ) := by
    have hfe : F s = fun q => ((P s).map (Int.castRingHom ℂ)).eval q := by
      ext q
      simp [F, G, P, Polynomial.map_prod, Polynomial.eval_prod]
    rw [hfe, iteratedDeriv_poly_eval_zero, Polynomial.coeff_map]
    rfl
  have hps_tend : Tendsto (fun s : Finset ℕ => ((P s : Polynomial ℤ) : PowerSeries ℤ))
      atTop (𝓝 RamanujanTau.Δ) := by
    rw [OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.euler_product]
    have hprod : Tendsto (fun s : Finset ℕ =>
        ∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)))
        atTop (𝓝 (pentagonalSeries ℤ)) :=
      hasProd_one_sub_X_pow (R := ℤ)
    have hpow : Tendsto (fun s : Finset ℕ =>
        PowerSeries.X * (∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1))) ^ 24)
        atTop (𝓝 (PowerSeries.X * pentagonalSeries ℤ ^ 24)) :=
      tendsto_const_nhds.mul (hprod.pow 24)
    refine hpow.congr fun s => ?_
    have hcast : ((P s : Polynomial ℤ) : PowerSeries ℤ) =
        PowerSeries.X * (∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1))) ^ 24 := by
      dsimp [P]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow, map_prod]
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    exact hcast.symm
  have hcoeff_tend : Tendsto (fun s : Finset ℕ => (((P s).coeff m : ℤ) : ℂ))
      atTop (𝓝 (RamanujanTau.τ m : ℂ)) := by
    have h1 : Tendsto (fun s : Finset ℕ => PowerSeries.coeff m ((P s : Polynomial ℤ) : PowerSeries ℤ))
        atTop (𝓝 (RamanujanTau.τ m)) :=
      ((PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) m).tendsto RamanujanTau.Δ).comp hps_tend
    have h2 : Tendsto (fun s : Finset ℕ => (P s).coeff m) atTop (𝓝 (RamanujanTau.τ m)) :=
      h1.congr fun s => Polynomial.coeff_coe (P s) m
    exact ((continuous_of_discreteTopology (f := (Int.cast : ℤ → ℂ))).tendsto _).comp h2
  have htend1' : Tendsto (fun s : Finset ℕ => (((P s).coeff m : ℤ) : ℂ))
      atTop (𝓝 ((qExpansion 1 ModularForm.discriminant).coeff m)) :=
    htend1.congr hF_eval
  exact tendsto_nhds_unique htend1' hcoeff_tend

private noncomputable def E₈ : ModularForm 𝒮ℒ 8 := E (by norm_num : 3 ≤ 8)

private noncomputable def E₁₂ : ModularForm 𝒮ℒ 12 := E (by norm_num : 3 ≤ 12)

private noncomputable def E₄SqSubE₈ : ModularForm 𝒮ℒ 8 :=
  ModularForm.mcast (by decide) (E₄.pow 2) - E₈

private noncomputable def E₄CubeSubE₁₂ : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - E₁₂

private lemma E₄SqSubE₈_qExpansion_eq :
    qExpansion 1 E₄SqSubE₈ = qExpansion 1 E₄ ^ 2 - qExpansion 1 E₈ := by
  simp only [E₄SqSubE₈, FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma E₄CubeSubE₁₂_qExpansion_eq :
    qExpansion 1 E₄CubeSubE₁₂ = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₁₂ := by
  simp only [E₄CubeSubE₁₂, FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma E₄_qExpansion_coeff (m : ℕ) :
    (qExpansion 1 E₄).coeff m = if m = 0 then 1 else 240 * (σ 3 m : ℂ) := by
  have h := E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ m
  change (qExpansion 1 E₄).coeff m = _ at h
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  rw [h, hb4]
  split_ifs
  · rfl
  · norm_num

private lemma E₈_qExpansion_coeff (m : ℕ) :
    (qExpansion 1 E₈).coeff m = if m = 0 then 1 else 480 * (σ 7 m : ℂ) := by
  have h := E_qExpansion_coeff (by norm_num : 3 ≤ 8) ⟨4, rfl⟩ m
  change (qExpansion 1 E₈).coeff m = _ at h
  rw [h, bernoulli_eight]
  split_ifs
  · rfl
  · norm_num

private lemma E₁₂_qExpansion_coeff (m : ℕ) :
    (qExpansion 1 E₁₂).coeff m =
      if m = 0 then 1 else (65520 / 691 : ℂ) * (σ 11 m : ℂ) := by
  have h := E_qExpansion_coeff (by norm_num : 3 ≤ 12) ⟨6, rfl⟩ m
  change (qExpansion 1 E₁₂).coeff m = _ at h
  rw [h, bernoulli_twelve]
  split_ifs
  · rfl
  · norm_num

private lemma E₄SqSubE₈_isCuspForm : IsCuspForm E₄SqSubE₈ := by
  rw [isCuspForm_iff_coeffZero_eq_zero, E₄SqSubE₈_qExpansion_eq, map_sub]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have h4 : PowerSeries.constantCoeff (qExpansion 1 E₄) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  have h8 : PowerSeries.constantCoeff (qExpansion 1 E₈) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact E_qExpansion_coeff_zero (by norm_num : 3 ≤ 8) ⟨4, rfl⟩
  rw [h4, h8]
  norm_num

private lemma qExpansion_E₄_sq_eq_E₈ :
    qExpansion 1 E₄ ^ 2 = qExpansion 1 E₈ := by
  obtain ⟨g, hg⟩ := E₄SqSubE₈_isCuspForm
  have hg0 : g = 0 :=
    rank_zero_iff_forall_zero.mp
      (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 8) (by norm_num)) g
  have hE0_mf : E₄SqSubE₈ = 0 := by
    apply DFunLike.coe_injective
    have hgE : (g : ℍ → ℂ) = E₄SqSubE₈ := congrArg DFunLike.coe hg
    rw [← hgE, hg0]
    ext z
    simp
  have hq0 : qExpansion 1 (0 : ModularForm 𝒮ℒ 8) = 0 := by
    have hsub0 : (E₈ - E₈ : ModularForm 𝒮ℒ 8) = 0 := sub_self E₈
    rw [← hsub0, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      sub_self]
  have hsub := E₄SqSubE₈_qExpansion_eq
  rw [hE0_mf, hq0] at hsub
  exact sub_eq_zero.mp hsub.symm

private lemma E₄CubeSubE₁₂_isCuspForm : IsCuspForm E₄CubeSubE₁₂ := by
  rw [isCuspForm_iff_coeffZero_eq_zero, E₄CubeSubE₁₂_qExpansion_eq, map_sub]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have h4 : PowerSeries.constantCoeff (qExpansion 1 E₄) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  have h12 : PowerSeries.constantCoeff (qExpansion 1 E₁₂) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact E_qExpansion_coeff_zero (by norm_num : 3 ≤ 12) ⟨6, rfl⟩
  rw [h4, h12]
  norm_num

private lemma E₄CubeSubE₁₂_qExpansion_coeff_one :
    (qExpansion 1 E₄CubeSubE₁₂).coeff 1 = 432000 / 691 := by
  rw [E₄CubeSubE₁₂_qExpansion_eq, map_sub, pow_succ, pow_two]
  have h12 : (qExpansion 1 E₁₂).coeff 1 = 65520 / 691 := by
    rw [E₁₂_qExpansion_coeff 1]
    norm_num [ArithmeticFunction.sigma_apply]
  rw [h12]
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]

private lemma qExpansion_relation :
    (432000 / 691 : ℂ) • qExpansion 1 ModularForm.discriminant =
      qExpansion 1 E₄ ^ 3 - qExpansion 1 E₁₂ := by
  obtain ⟨g, hg⟩ := E₄CubeSubE₁₂_isCuspForm
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hgE : (g : ℍ → ℂ) = E₄CubeSubE₁₂ := congrArg DFunLike.coe hg
  have hcΔ : (c • CuspForm.discriminant : ℍ → ℂ) = g := congrArg DFunLike.coe hc
  have hq : qExpansion 1 E₄CubeSubE₁₂ = c • qExpansion 1 ModularForm.discriminant := by
    have hsmul := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
      CuspForm.discriminant
    rw [hcΔ, hgE] at hsmul
    simpa [CuspForm.coe_discriminant] using hsmul
  have hc_eq : c = 432000 / 691 := by
    have h1 := congr_arg (PowerSeries.coeff 1) hq
    rw [E₄CubeSubE₁₂_qExpansion_coeff_one, PowerSeries.coeff_smul,
      ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul, mul_one] at h1
    exact h1.symm
  rw [← hc_eq, ← hq, E₄CubeSubE₁₂_qExpansion_eq]

private noncomputable def E₄Int : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else 240 * (σ 3 m : ℤ)

private noncomputable def E₈Int : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else 480 * (σ 7 m : ℤ)

private noncomputable def AInt : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (σ 3 m : ℤ)

private lemma E₄_qExpansion_eq_map_E₄Int :
    qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) E₄Int := by
  ext m
  rw [E₄_qExpansion_coeff m, PowerSeries.coeff_map, E₄Int, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma E₈_qExpansion_eq_map_E₈Int :
    qExpansion 1 E₈ = PowerSeries.map (Int.castRingHom ℂ) E₈Int := by
  ext m
  rw [E₈_qExpansion_coeff m, PowerSeries.coeff_map, E₈Int, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma E₄Int_sq_eq_E₈Int : E₄Int ^ 2 = E₈Int := by
  ext m
  have h := congr_arg (PowerSeries.coeff m) qExpansion_E₄_sq_eq_E₈
  rw [E₄_qExpansion_eq_map_E₄Int, E₈_qExpansion_eq_map_E₈Int, ← map_pow,
    PowerSeries.coeff_map, PowerSeries.coeff_map] at h
  exact_mod_cast h

private lemma E₄Int_eq_one_add : E₄Int = 1 + PowerSeries.C 240 * AInt := by
  ext m
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, E₄Int, AInt,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs <;> ring

private lemma E₄Int_cube_eq :
    E₄Int ^ 3 = 1 - PowerSeries.C 3 * E₄Int + PowerSeries.C 3 * E₈Int +
      PowerSeries.C 13824000 * AInt ^ 3 := by
  rw [← E₄Int_sq_eq_E₈Int, E₄Int_eq_one_add]
  have h240 : (PowerSeries.C (240 : ℤ)) ^ 3 = PowerSeries.C 13824000 := by
    rw [← map_pow, show (240 : ℤ) ^ 3 = 13824000 by norm_num]
  have h3 : PowerSeries.C (3 : ℤ) = (3 : PowerSeries ℤ) := by
    rw [show (3 : ℤ) = (1 : ℤ) + 1 + 1 by norm_num, map_add, map_add, map_one]
    ring
  rw [h3, ← h240]
  ring

private noncomputable def pr3 (n : ℕ) :
    PowerSeries (ZMod 3) →+*
      (PowerSeries (ZMod 3) ⧸ Ideal.span {(PowerSeries.X : PowerSeries (ZMod 3)) ^ (n + 1)}) :=
  Ideal.Quotient.mk _

private lemma pr3_eq_of_coeff (n : ℕ) (f g : PowerSeries (ZMod 3))
    (h : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    pr3 n f = pr3 n g := by
  rw [pr3, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro d hd
  rw [map_sub, h d (by omega), sub_self]

private lemma pr3_coeff_eq (n : ℕ) (f g : PowerSeries (ZMod 3)) (h : pr3 n f = pr3 n g) :
    PowerSeries.coeff n f = PowerSeries.coeff n g := by
  rw [pr3, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h
  have h' := h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h'

private lemma add_cube_zmod3 (f g : PowerSeries (ZMod 3)) :
    (f + g) ^ 3 = f ^ 3 + g ^ 3 := by
  have h3 : (3 : PowerSeries (ZMod 3)) = 0 := by
    have h1 : (3 : PowerSeries (ZMod 3)) = PowerSeries.C (3 : ZMod 3) := by
      rw [show (3 : ZMod 3) = (1 : ZMod 3) + 1 + 1 by decide, map_add, map_add, map_one]
      ring
    rw [h1, show (3 : ZMod 3) = 0 by decide, map_zero]
  calc (f + g) ^ 3 = f ^ 3 + g ^ 3 + 3 * (f ^ 2 * g + f * g ^ 2) := by ring
    _ = f ^ 3 + g ^ 3 + 0 * (f ^ 2 * g + f * g ^ 2) := by rw [h3]
    _ = f ^ 3 + g ^ 3 := by ring

private lemma finset_sum_cube_zmod3 {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries (ZMod 3)) :
    (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, (f i) ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_cube_zmod3, ih, Finset.sum_insert ha]

private lemma coeff_cube_zmod3_eq_zero (B : PowerSeries (ZMod 3)) (n : ℕ) (hn : ¬ 3 ∣ n) :
    PowerSeries.coeff n (B ^ 3) = 0 := by
  let T : PowerSeries (ZMod 3) :=
    ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k B) * PowerSeries.X ^ k
  have hagree : ∀ m ≤ n, PowerSeries.coeff m B = PowerSeries.coeff m T := by
    intro m hm
    dsimp only [T]
    rw [map_sum]
    have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single m]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
    · intro k _ hkm
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hkm), mul_zero]
    · intro hnot
      exact absurd hm_mem hnot
  have hpr : pr3 n B = pr3 n T := pr3_eq_of_coeff n B T hagree
  have hpr3 : pr3 n (B ^ 3) = pr3 n (T ^ 3) := by rw [map_pow, map_pow, hpr]
  rw [pr3_coeff_eq n _ _ hpr3]
  dsimp only [T]
  rw [finset_sum_cube_zmod3, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have hne : n ≠ k * 3 := fun heq => hn ⟨k, by omega⟩
  rw [if_neg hne, mul_zero]

private lemma three_dvd_coeff_AInt_cube (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    (3 : ℤ) ∣ PowerSeries.coeff p (AInt ^ 3) := by
  have hndvd : ¬ 3 ∣ p := by
    intro h3p
    have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp h3p
    exact hp3 heq.symm
  have hmod3 : ((PowerSeries.coeff p (AInt ^ 3) : ℤ) : ZMod 3) = 0 := by
    change (Int.castRingHom (ZMod 3)) (PowerSeries.coeff p (AInt ^ 3)) = 0
    rw [← PowerSeries.coeff_map, map_pow]
    exact coeff_cube_zmod3_eq_zero _ p hndvd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hmod3

private lemma sigma_prime (k p : ℕ) (hp : p.Prime) : σ k p = 1 + p ^ k := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := k) (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul,
    pow_zero, one_mul] at h
  exact h

theorem main_H1 :
    OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2.H1 := by
  intro p hp hp3
  have hp0 : p ≠ 0 := hp.ne_zero
  have hrel := congr_arg (PowerSeries.coeff p) qExpansion_relation
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, discriminant_qExpansion_coeff_eq_tau p,
    E₁₂_qExpansion_coeff p, if_neg hp0, E₄_qExpansion_eq_map_E₄Int, ← map_pow,
    PowerSeries.coeff_map] at hrel
  set a : ℤ := PowerSeries.coeff p (E₄Int ^ 3)
  have hC : (432000 : ℂ) * (RamanujanTau.τ p : ℂ) =
      (691 : ℂ) * (a : ℂ) - (65520 : ℂ) * (σ 11 p : ℂ) := by
    have h691 : (691 : ℂ) ≠ 0 := by norm_num
    have := congr_arg (fun z : ℂ => 691 * z) hrel
    dsimp at this
    field_simp [h691] at this
    linear_combination this
  have hZ : (432000 : ℤ) * RamanujanTau.τ p = 691 * a - 65520 * (σ 11 p : ℤ) := by
    exact_mod_cast hC
  have ha_eq : a = -720 * (σ 3 p : ℤ) + 1440 * (σ 7 p : ℤ) +
      13824000 * PowerSeries.coeff p (AInt ^ 3) := by
    dsimp only [a]
    rw [E₄Int_cube_eq, map_add, map_add, map_sub, PowerSeries.coeff_one, if_neg hp0,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      E₄Int, E₈Int, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg hp0, if_neg hp0]
    ring
  obtain ⟨c, hc⟩ := three_dvd_coeff_AInt_cube p hp hp3
  have hs3 : (σ 3 p : ℤ) = 1 + (p : ℤ) ^ 3 := by exact_mod_cast sigma_prime 3 p hp
  have hs7 : (σ 7 p : ℤ) = 1 + (p : ℤ) ^ 7 := by exact_mod_cast sigma_prime 7 p hp
  have hs11 : (σ 11 p : ℤ) = 1 + (p : ℤ) ^ 11 := by exact_mod_cast sigma_prime 11 p hp
  rw [ha_eq, hc, hs3, hs7, hs11] at hZ
  refine ⟨c, ?_⟩
  linarith

end OMA.P_RamanujanTau_R2_H1

theorem OMA.solution :
    OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2.H1 :=
  OMA.P_RamanujanTau_R2_H1.main_H1
