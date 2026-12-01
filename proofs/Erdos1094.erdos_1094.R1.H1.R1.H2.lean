import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1

namespace OMA.Erdos1094_R1_H1_R1_H2

private lemma sub_dvd_descFactorial (n : ℕ) :
    ∀ (k i : ℕ), i < k → (n - i) ∣ n.descFactorial k
  | 0, _, hi => (Nat.not_lt_zero _ hi).elim
  | k + 1, i, hi => by
      rw [Nat.descFactorial_succ]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact dvd_mul_right (n - k) _
      · exact dvd_mul_of_dvd_right (sub_dvd_descFactorial n k i hlt) (n - k)

private lemma h2_proof : OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H2 := by
  intro n k hk h2k hmin
  let m : ℕ := k * (n / k)
  have hmod_lt : n % k < k := Nat.mod_lt n hk
  have hdiv_mod : m + n % k = n := Nat.div_add_mod n k
  have hm_eq : n - n % k = m := by omega
  have hm_dvd_desc : m ∣ n.descFactorial k := by
    rw [← hm_eq]
    exact sub_dvd_descFactorial n k (n % k) hmod_lt
  have hm_dvd_mul : m ∣ k.factorial * n.choose k := by
    rwa [Nat.descFactorial_eq_factorial_mul_choose] at hm_dvd_desc
  have hdiv_pos : 0 < n / k := Nat.div_pos (by omega) hk
  have hcop : Nat.Coprime m (n.choose k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_left m (n.choose k))
    have hpc : p ∣ n.choose k := hpdvd.trans (Nat.gcd_dvd_right m (n.choose k))
    have hmin_le : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpc
    have hpk_or : p ∣ k ∨ p ∣ n / k := hp.dvd_mul.mp hpm
    rcases hpk_or with hpk | hpdiv
    · have hle : p ≤ k := Nat.le_of_dvd hk hpk
      have hmax : k ≤ max (n / k) k := le_max_right (n / k) k
      omega
    · have hle : p ≤ n / k := Nat.le_of_dvd hdiv_pos hpdiv
      have hmax : n / k ≤ max (n / k) k := le_max_left (n / k) k
      omega
  have hm_dvd_fac : m ∣ k.factorial := hcop.dvd_of_dvd_mul_right hm_dvd_mul
  have hm_le_fac : m ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hm_dvd_fac
  omega

end OMA.Erdos1094_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H2 :=
  OMA.Erdos1094_R1_H1_R1_H2.h2_proof
