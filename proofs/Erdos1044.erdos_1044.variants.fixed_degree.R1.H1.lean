import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1
import Mathlib

open Polynomial ENNReal Erdos1044

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1.H1 := by
  intro n hn
  refine ⟨X ^ n - 1, ?_, ?_, rfl⟩
  · refine ⟨n, hn,
      fun i : Fin n => Complex.exp (((2 * Real.pi * (i.val : ℝ) / (n : ℝ)) : ℝ) * Complex.I),
      ?_, ?_⟩
    · intro i
      rw [Complex.norm_exp_ofReal_mul_I]
      exact le_rfl
    · set z : Fin n → ℂ :=
        fun i => Complex.exp (((2 * Real.pi * (i.val : ℝ) / (n : ℝ)) : ℝ) * Complex.I)
      have hn_ne : (n : ℕ) ≠ 0 := Nat.ne_of_gt hn
      have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
      have h1C : (1 : ℂ[X]) = C (1 : ℂ) := (map_one C).symm
      have hz_inj : Function.Injective z := by
        intro i j hij
        rw [Complex.exp_eq_exp_iff_exists_int] at hij
        obtain ⟨k, hk⟩ := hij
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hre : (2 * Real.pi * (i.val : ℝ) / (n : ℝ) : ℝ) =
            (2 * Real.pi * (j.val : ℝ) / (n : ℝ) : ℝ) + (k : ℝ) * (2 * Real.pi) := by
          have hk' : (((2 * Real.pi * (i.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I =
              (((2 * Real.pi * (j.val : ℝ) / (n : ℝ) + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) *
                Complex.I := by
            push_cast at hk ⊢
            linear_combination hk
          exact Complex.ofReal_injective (mul_right_cancel₀ hI hk')
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        have hdiv : (i.val : ℝ) / (n : ℝ) = (j.val : ℝ) / (n : ℝ) + (k : ℝ) := by
          have h1 : 2 * Real.pi * ((i.val : ℝ) / (n : ℝ)) =
              2 * Real.pi * ((j.val : ℝ) / (n : ℝ) + (k : ℝ)) := by linarith
          exact mul_left_cancel₀ (ne_of_gt h2pi_pos) h1
        have hmul : (i.val : ℝ) = (j.val : ℝ) + (k : ℝ) * (n : ℝ) := by
          have h1 := congrArg (fun x : ℝ => x * (n : ℝ)) hdiv
          dsimp only at h1
          rw [div_mul_cancel₀ _ (ne_of_gt hnR_pos), add_mul,
            div_mul_cancel₀ _ (ne_of_gt hnR_pos)] at h1
          exact h1
        have hi_lt : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.isLt
        have hj_lt : (j.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
        have hi_nonneg : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
        have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
        have hk_lt1 : (k : ℝ) < 1 := by nlinarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
        have hk0 : k = 0 := by
          have h1 : k < 1 := by exact_mod_cast hk_lt1
          have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          omega
        subst hk0
        have hij_val : i.val = j.val := by
          have : (i.val : ℝ) = (j.val : ℝ) := by linarith
          exact_mod_cast this
        exact Fin.ext hij_val
      have hdvd_each : ∀ i ∈ (Finset.univ : Finset (Fin n)), X - C (z i) ∣ (X ^ n - 1 : ℂ[X]) := by
        intro i _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        have hpow : z i ^ n = 1 := by
          change Complex.exp (((2 * Real.pi * (i.val : ℝ) / (n : ℝ)) : ℝ) * Complex.I) ^ n = 1
          rw [← Complex.exp_nat_mul]
          have harg : (n : ℂ) * ((((2 * Real.pi * (i.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
              (i.val : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp [hnC_ne]
            ring
          rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
        rw [hpow, sub_self]
      have hcop : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
          (fun i j => IsCoprime (X - C (z i)) (X - C (z j))) := by
        intro i _ j _ hij
        apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun heq => hij (hz_inj heq)))
      have hdvd : (∏ i : Fin n, (X - C (z i))) ∣ (X ^ n - 1 : ℂ[X]) :=
        Finset.prod_dvd_of_coprime hcop hdvd_each
      have hp_monic : (X ^ n - 1 : ℂ[X]).Monic := by
        rw [h1C]
        exact Polynomial.monic_X_pow_sub_C (1 : ℂ) hn_ne
      have hq_monic : (∏ i : Fin n, (X - C (z i))).Monic :=
        Polynomial.monic_prod_of_monic Finset.univ _ (fun i _ => Polynomial.monic_X_sub_C (z i))
      have hp_deg : (X ^ n - 1 : ℂ[X]).natDegree = n := by
        rw [h1C]
        exact Polynomial.natDegree_X_pow_sub_C
      have hq_deg : (∏ i : Fin n, (X - C (z i))).natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic Finset.univ _
          (fun i _ => Polynomial.monic_X_sub_C (z i))]
        simp [Polynomial.natDegree_X_sub_C]
      obtain ⟨r, hr⟩ := hdvd
      have hq_ne : (∏ i : Fin n, (X - C (z i))) ≠ 0 := hq_monic.ne_zero
      have hp_ne : (X ^ n - 1 : ℂ[X]) ≠ 0 := hp_monic.ne_zero
      have hr_ne : r ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hr
        exact hp_ne hr
      have hr_deg : r.natDegree = 0 := by
        have h := congrArg Polynomial.natDegree hr
        rw [Polynomial.natDegree_mul hq_ne hr_ne, hp_deg, hq_deg] at h
        omega
      have hr_eqC : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
      have hr_lc : r.coeff 0 = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hr
        rw [hp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul,
          hr_eqC, Polynomial.leadingCoeff_C] at hlc
        exact hlc.symm
      rw [hr, hr_eqC, hr_lc, map_one, mul_one]
  · have h1C : (1 : ℂ[X]) = C (1 : ℂ) := (map_one C).symm
    rw [h1C]
    exact Polynomial.natDegree_X_pow_sub_C
