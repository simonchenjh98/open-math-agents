import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2
import Mathlib

open Finset
open scoped BigOperators

private lemma prod_factorization_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  exact Nat.factorization_prod_pow_eq_self hn

private lemma unitary_sum_eq_prod {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  let g : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p ^ n.factorization p
  have hg_compl : ∀ T ⊆ n.primeFactors, g T * g (n.primeFactors \ T) = n := by
    intro T hT
    have hdisj : Disjoint T (n.primeFactors \ T) := Finset.disjoint_sdiff
    have hunion : T ∪ (n.primeFactors \ T) = n.primeFactors := Finset.union_sdiff_of_subset hT
    dsimp only [g]
    rw [← Finset.prod_union hdisj, hunion]
    exact prod_factorization_eq_self (by omega)
  have hg_dvd_iff : ∀ T ⊆ n.primeFactors, ∀ p ∈ n.primeFactors, p ∣ g T ↔ p ∈ T := by
    intro T hT p hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    constructor
    · intro hdvd
      obtain ⟨q, hqT, hqp⟩ := (hpPrime.prime.dvd_finset_prod_iff _).mp hdvd
      have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors (hT hqT)
      have hpq : p ∣ q := hpPrime.dvd_of_dvd_pow hqp
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp hpq
      exact heq ▸ hqT
    · intro hpT
      have hpSup : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
      have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpSup)
      have hp1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
      exact dvd_trans hp1 (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hpT)
  symm
  refine Finset.sum_bij (fun T _ => g T) ?_ ?_ ?_ ?_
  · intro T hTpow
    have hT : T ⊆ n.primeFactors := Finset.mem_powerset.mp hTpow
    have hmul : g T * g (n.primeFactors \ T) = n := hg_compl T hT
    have hgT_pos : 0 < g T := by
      by_contra h0
      have hze : g T = 0 := by omega
      rw [hze, zero_mul] at hmul
      omega
    have hdvd : g T ∣ n := ⟨g (n.primeFactors \ T), hmul.symm⟩
    have hle : g T ≤ n := Nat.le_of_dvd hn hdvd
    have hdiv : n / g T = g (n.primeFactors \ T) := by
      rw [← hmul, Nat.mul_div_cancel_left _ hgT_pos]
    have hcop : (g T).Coprime (n / g T) := by
      rw [hdiv, Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hqPrime, hqGcd⟩ := Nat.exists_prime_and_dvd hne
      have hq1 : q ∣ g T := dvd_trans hqGcd (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ g (n.primeFactors \ T) := dvd_trans hqGcd (Nat.gcd_dvd_right _ _)
      have hqn : q ∣ n := dvd_trans hq1 hdvd
      have hqPF : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqPrime, hqn, by omega⟩
      have h1 : q ∈ T := (hg_dvd_iff T hT q hqPF).mp hq1
      have h2 : q ∈ n.primeFactors \ T := (hg_dvd_iff _ Finset.sdiff_subset q hqPF).mp hq2
      exact (Finset.mem_sdiff.mp h2).2 h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgT_pos, hle⟩, hdvd, hcop⟩
  · intro T₁ hT₁pow T₂ hT₂pow heq
    have hT₁ : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₁pow
    have hT₂ : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₂pow
    ext p
    constructor
    · intro hp
      have hpn : p ∈ n.primeFactors := hT₁ hp
      have hdvd : p ∣ g T₂ := heq ▸ (hg_dvd_iff T₁ hT₁ p hpn).mpr hp
      exact (hg_dvd_iff T₂ hT₂ p hpn).mp hdvd
    · intro hp
      have hpn : p ∈ n.primeFactors := hT₂ hp
      have hdvd : p ∣ g T₁ := heq.symm ▸ (hg_dvd_iff T₂ hT₂ p hpn).mpr hp
      exact (hg_dvd_iff T₁ hT₁ p hpn).mp hdvd
  · intro d hd
    obtain ⟨hdIcc, hdvd, hcop⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
    have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd (by omega)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
    have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd_pos
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_ndiv : ¬ (p ∣ n / d) := by
        intro hpq
        have hpgcd : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd hpq
        rw [hcop.gcd_eq_one] at hpgcd
        exact hpPrime.not_dvd_one hpgcd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hadd : n.factorization p = d.factorization p + (n / d).factorization p := by
        rw [← hmul, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      have hzero : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndiv
      omega
    dsimp only [g]
    rw [Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])]
    exact prod_factorization_eq_self (by omega)
  · intro _ _; rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2.H2 := by
  intro n q p ⟨hsum_prop, hn_pos⟩ hqmem hpPrime hpne2 hpdvd
  have hunit_eq : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_Ico]
    by_cases hdn : d = n
    · subst hdn
      have hdiv : n / n = 1 := Nat.div_self hn_pos
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨⟨by omega, le_rfl⟩, dvd_rfl, by rw [hdiv]; exact Nat.coprime_one_right n⟩
    · constructor
      · rintro ⟨⟨h1, h2⟩, hdvd, hcop⟩
        right
        exact ⟨⟨h1, by omega⟩, hdvd, hcop⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hdvd, hcop⟩)
        · exact absurd rfl hdn
        · exact ⟨⟨h1, by omega⟩, hdvd, hcop⟩
  have hn_notmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hbal : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n := by
    rw [← unitary_sum_eq_prod hn_pos, hunit_eq, Finset.sum_insert hn_notmem, hsum_prop]
    omega
  have hq_dvd : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hqmem
  have hp_dvd2n : p ∣ 2 * n := dvd_trans (by rwa [add_comm]) hq_dvd
  have hp_dvd_n : p ∣ n := by
    rcases hpPrime.dvd_mul.mp hp_dvd2n with hp2 | hpn
    · exfalso
      exact hpne2 ((Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp hp2)
    · exact hpn
  exact Nat.mem_primeFactors.mpr ⟨hpPrime, hp_dvd_n, by omega⟩
