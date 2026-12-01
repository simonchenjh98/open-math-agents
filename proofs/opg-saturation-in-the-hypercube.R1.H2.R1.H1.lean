import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C hs
  let a : ℕ → ℝ := fun n => ((s n : ℝ) + (C : ℝ)) / (2 : ℝ) ^ n
  have ha_anti : Antitone a := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    dsimp [a]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle : (s (n + 1) : ℝ) ≤ 2 * (s n : ℝ) + (C : ℝ) := by exact_mod_cast hs n
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    have hstep : (s (n + 1) : ℝ) + (C : ℝ) ≤ 2 * ((s n : ℝ) + (C : ℝ)) := by linarith
    have hmul : ((s (n + 1) : ℝ) + (C : ℝ)) * (2 : ℝ) ^ n ≤
        ((s n : ℝ) + (C : ℝ)) * (2 * (2 : ℝ) ^ n) := by
      have h1 := mul_le_mul_of_nonneg_right hstep hpow.le
      linarith
    rw [pow_succ', div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ n) hpow]
    exact hmul
  have ha_bdd : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [a]
    positivity
  have ha_lim : Tendsto a atTop (𝓝 (⨅ n : ℕ, a n)) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hhalf : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hC_lim : Tendsto (fun n : ℕ => (C : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (C : ℝ) * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 ((C : ℝ) * 0)) :=
      hhalf.const_mul (C : ℝ)
    rw [mul_zero] at h1
    refine h1.congr (fun n => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hsub : Tendsto (fun n : ℕ => a n - (C : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 ((⨅ n : ℕ, a n) - 0)) :=
    ha_lim.sub hC_lim
  rw [sub_zero] at hsub
  refine ⟨⨅ n : ℕ, a n, hsub.congr (fun n => ?_)⟩
  dsimp [a]
  rw [add_div, add_sub_cancel_right]
