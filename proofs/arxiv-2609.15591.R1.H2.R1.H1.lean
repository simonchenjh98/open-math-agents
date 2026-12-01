import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

open OMA.S_arxiv_2609_15591

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h2 d hd V _ _ G _ hram hnbip
  obtain ⟨σ, hsig, hsq⟩ := h2 d hd V G hram hnbip
  refine ⟨σ, hsig, ?_⟩
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_sq : ((Matrix.toLin' (signedAdj G σ)) ^ 2).HasEigenvector (μ ^ 2) v := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨hv.pow_apply 2, hv.2⟩
  have hμ_sq : μ ^ 2 ≤ 4 * ((d : ℝ) - 1) :=
    hsq (μ ^ 2) (Module.End.hasEigenvalue_of_hasEigenvector hv_sq)
  have hsqrt : Real.sqrt (μ ^ 2) ≤ Real.sqrt (4 * ((d : ℝ) - 1)) := Real.sqrt_le_sqrt hμ_sq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hsqrt
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4] at hsqrt
  exact hsqrt
