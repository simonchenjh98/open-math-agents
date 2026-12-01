import OMAReductions.R_oeis_a193072_R2

/-!
Proof of `OMA.R_oeis_a193072_R2.H1`: every term `N` of OEIS A193072 satisfies
`1 < N` and is not a prime power.

If `N = 0` or `N = 1`, then `sigma 1 (N ^ 2) ≤ 1`, contradicting `1 < sigma 1 (N ^ 2)`.
If `N = p ^ e` with `p` prime and `e > 0`, then `N ^ 2 = p ^ (e * 2)`, so
`sigma 1 (N ^ 2) = p * (∑ i ∈ Finset.range (e * 2), p ^ i) + 1`, which is not
divisible by `p`. Hence `gcd (sigma 1 (N ^ 2)) (N ^ 2) = 1`, so the prime
numerator `sigma 1 (N ^ 2) / gcd (sigma 1 (N ^ 2)) (N ^ 2)` equals `sigma 1 (N ^ 2)`,
contradicting that `sigma 1 (N ^ 2)` is not prime.
-/

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  unfold OMA.R_oeis_a193072_R2.H1
  intro N hN
  rcases hN with ⟨_hodd, hnum, hgt, hnp⟩
  refine ⟨?_, ?_⟩
  · by_contra hle
    have h01 : N = 0 ∨ N = 1 := by omega
    rcases h01 with rfl | rfl
    · have h0 : ArithmeticFunction.sigma 1 0 = 0 := ArithmeticFunction.map_zero
      rw [show (0 : ℕ) ^ 2 = 0 from rfl, h0] at hgt
      omega
    · have h1 : ArithmeticFunction.sigma 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
      rw [show (1 : ℕ) ^ 2 = 1 from rfl, h1] at hgt
      omega
  · intro hpp
    obtain ⟨p, e, hp, _he, rfl⟩ := (isPrimePow_nat_iff N).mp hpp
    have hsum :
        ∑ i ∈ Finset.range (e * 2 + 1), p ^ i =
          p * (∑ i ∈ Finset.range (e * 2), p ^ i) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    have hndvd : ¬ p ∣ ArithmeticFunction.sigma 1 ((p ^ e) ^ 2) := by
      rw [← pow_mul, ArithmeticFunction.sigma_one_apply_prime_pow hp, hsum]
      intro hdvd
      exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right p _)).mp hdvd))
    have hcop_p : Nat.Coprime p (ArithmeticFunction.sigma 1 ((p ^ e) ^ 2)) :=
      hp.coprime_iff_not_dvd.mpr hndvd
    have hcop : Nat.Coprime (ArithmeticFunction.sigma 1 ((p ^ e) ^ 2)) ((p ^ e) ^ 2) :=
      ((hcop_p.pow_left e).pow_left 2).symm
    have hgcd : Nat.gcd (ArithmeticFunction.sigma 1 ((p ^ e) ^ 2)) ((p ^ e) ^ 2) = 1 := hcop
    rw [hgcd, Nat.div_one] at hnum
    exact hnp hnum
