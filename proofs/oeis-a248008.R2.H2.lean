import OMAReductions.R_oeis_a248008_R2

theorem OMA.solution : OMA.R_oeis_a248008_R2.H2 := by
  intro l a c u V R hl hlV hlR hVR hV hlu hcu hsV hpos
  let n : ℕ := l ^ a * V * R
  let S : ℕ := ArithmeticFunction.sigma 1 (l ^ (a + c))
  let D : ℕ := S * ArithmeticFunction.sigma 1 V
  let m : ℕ := D - n
  have hadd : m + n = D := Nat.sub_add_cancel hpos.le
  refine ⟨m, Nat.sub_pos_of_lt hpos, ?_⟩
  change m + n ∣ ArithmeticFunction.sigma 1 (m * n)
  rw [hadd]
  have hgeom : ∀ k : ℕ, (l - 1) * ArithmeticFunction.sigma 1 (l ^ k) + 1 = l ^ (k + 1) := by
    intro k
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hl]
    have hl1 : 1 ≤ l := hl.one_lt.le
    induction k with
    | zero =>
      simp only [Finset.sum_range_one, pow_zero, pow_one, mul_one]
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ']
      have h1l : 1 + (l - 1) = l := by omega
      calc
        l ^ (k + 1) + (l - 1) * l ^ (k + 1)
            = (1 + (l - 1)) * l ^ (k + 1) := by rw [add_mul, one_mul]
        _ = l * l ^ (k + 1) := by rw [h1l]
  have hlm_eq : (l - 1) * m + l ^ c * u = l ^ (a + c + 1) * ArithmeticFunction.sigma 1 V := by
    have h1 : (l - 1) * m + (l - 1) * n = (l - 1) * D := by
      rw [← mul_add, hadd]
    have h2 : (l - 1) * S + 1 = l ^ (a + c + 1) := hgeom (a + c)
    have h3 : (l - 1) * D + ArithmeticFunction.sigma 1 V =
        l ^ (a + c + 1) * ArithmeticFunction.sigma 1 V := by
      calc
        (l - 1) * D + ArithmeticFunction.sigma 1 V
            = ((l - 1) * S + 1) * ArithmeticFunction.sigma 1 V := by dsimp [D]; ring
        _ = l ^ (a + c + 1) * ArithmeticFunction.sigma 1 V := by rw [h2]
    calc
      (l - 1) * m + l ^ c * u
          = (l - 1) * m + (ArithmeticFunction.sigma 1 V + (l - 1) * n) := by rw [← hcu]
      _ = ((l - 1) * m + (l - 1) * n) + ArithmeticFunction.sigma 1 V := by ring
      _ = (l - 1) * D + ArithmeticFunction.sigma 1 V := by rw [h1]
      _ = l ^ (a + c + 1) * ArithmeticFunction.sigma 1 V := h3
  have hpow_fac : l ^ (a + c + 1) * ArithmeticFunction.sigma 1 V =
      l ^ c * (l ^ (a + 1) * ArithmeticFunction.sigma 1 V) := by
    have hexp : a + c + 1 = c + (a + 1) := by omega
    rw [hexp, pow_add, mul_assoc]
  have hlc_pos : 0 < l ^ c := pow_pos hl.pos c
  have hu_le : u ≤ l ^ (a + 1) * ArithmeticFunction.sigma 1 V := by
    apply Nat.le_of_mul_le_mul_left _ hlc_pos
    rw [← hpow_fac, ← hlm_eq]
    exact Nat.le_add_left _ _
  have hlc_dvd_lm : l ^ c ∣ (l - 1) * m := by
    refine ⟨l ^ (a + 1) * ArithmeticFunction.sigma 1 V - u, ?_⟩
    have heq : (l - 1) * m + l ^ c * u =
        l ^ c * (l ^ (a + 1) * ArithmeticFunction.sigma 1 V - u) + l ^ c * u := by
      rw [hlm_eq, hpow_fac, ← mul_add, Nat.sub_add_cancel hu_le]
    exact Nat.add_right_cancel heq
  have hcop_l_sub : Nat.Coprime l (l - 1) := by
    refine hl.coprime_iff_not_dvd.mpr ?_
    have hl2 : 2 ≤ l := hl.two_le
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hlc_dvd_m : l ^ c ∣ m := (hcop_l_sub.pow_left c).dvd_of_dvd_mul_left hlc_dvd_lm
  obtain ⟨m', hm'⟩ := hlc_dvd_m
  have hm'_eq : (l - 1) * m' + u = l ^ (a + 1) * ArithmeticFunction.sigma 1 V := by
    apply Nat.eq_of_mul_eq_mul_left hlc_pos
    calc
      l ^ c * ((l - 1) * m' + u) = (l - 1) * (l ^ c * m') + l ^ c * u := by ring
      _ = (l - 1) * m + l ^ c * u := by rw [← hm']
      _ = l ^ (a + c + 1) * ArithmeticFunction.sigma 1 V := hlm_eq
      _ = l ^ c * (l ^ (a + 1) * ArithmeticFunction.sigma 1 V) := hpow_fac
  have hlm'_not_dvd : ¬ l ∣ m' := by
    intro hlm'
    obtain ⟨k, hk⟩ := hlm'
    have hmul_le : (l - 1) * k ≤ l ^ a * ArithmeticFunction.sigma 1 V := by
      apply Nat.le_of_mul_le_mul_left _ hl.pos
      have hlhs : l * ((l - 1) * k) = (l - 1) * m' := by rw [hk]; ring
      have hrhs : l * (l ^ a * ArithmeticFunction.sigma 1 V) =
          l ^ (a + 1) * ArithmeticFunction.sigma 1 V := by rw [pow_succ', mul_assoc]
      rw [hlhs, hrhs, ← hm'_eq]
      exact Nat.le_add_right _ _
    apply hlu
    refine ⟨l ^ a * ArithmeticFunction.sigma 1 V - (l - 1) * k, ?_⟩
    have heq : (l - 1) * m' + u =
        (l - 1) * m' + l * (l ^ a * ArithmeticFunction.sigma 1 V - (l - 1) * k) := by
      have hrhs : (l - 1) * m' + l * (l ^ a * ArithmeticFunction.sigma 1 V - (l - 1) * k) =
          l * ((l - 1) * k + (l ^ a * ArithmeticFunction.sigma 1 V - (l - 1) * k)) := by
        rw [hk]; ring
      rw [hrhs, Nat.add_sub_of_le hmul_le, hm'_eq, pow_succ', mul_assoc]
    exact Nat.add_left_cancel heq
  have hcop_l_V : Nat.Coprime (l ^ (a + c)) V := (hl.coprime_iff_not_dvd.mpr hlV).pow_left (a + c)
  have hcop_l_mR : Nat.Coprime (l ^ (a + c)) (m' * R) :=
    ((hl.coprime_iff_not_dvd.mpr hlm'_not_dvd).pow_left (a + c)).mul_right
      ((hl.coprime_iff_not_dvd.mpr hlR).pow_left (a + c))
  have hcop_V_D : Nat.Coprime V D := hsV.symm.mul_right hV
  have hcop_V_m' : Nat.Coprime V m' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdV : Nat.gcd V m' ∣ V := Nat.gcd_dvd_left V m'
    have hdm : Nat.gcd V m' ∣ m := by
      rw [hm']
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right V m') _
    have hdn : Nat.gcd V m' ∣ n := by
      dsimp [n]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdV _) _
    have hdD : Nat.gcd V m' ∣ D := by
      rw [← hadd]
      exact dvd_add hdm hdn
    have hd1 : Nat.gcd V m' ∣ 1 := by
      rw [← hcop_V_D.gcd_eq_one]
      exact Nat.dvd_gcd hdV hdD
    exact Nat.eq_one_of_dvd_one hd1
  have hcop_V_mR : Nat.Coprime V (m' * R) := hcop_V_m'.mul_right hVR
  have hcop_lV_mR : Nat.Coprime (l ^ (a + c) * V) (m' * R) := hcop_l_mR.mul_left hcop_V_mR
  have hmn : m * n = (l ^ (a + c) * V) * (m' * R) := by
    dsimp [n]
    rw [hm', pow_add]
    ring
  rw [hmn,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_lV_mR,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_l_V]
  exact dvd_mul_right _ _
