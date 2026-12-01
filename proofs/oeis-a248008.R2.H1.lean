import OMAReductions.R_oeis_a248008_R2

theorem OMA.solution : OMA.R_oeis_a248008_R2.H1 := by
  intro n D hnD hcop hdiv
  refine ⟨D - n, Nat.sub_pos_of_lt hnD, ?_⟩
  have hadd : D - n + n = D := Nat.sub_add_cancel hnD.le
  rw [hadd]
  have hcop_sub : Nat.Coprime (D - n) n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdD : Nat.gcd (D - n) n ∣ D := by
      rw [← hadd]
      exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd1 : Nat.gcd (D - n) n ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hdD (Nat.gcd_dvd_right _ _)
    exact Nat.eq_one_of_dvd_one hd1
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_sub]
  exact dvd_mul_of_dvd_right hdiv _
