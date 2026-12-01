import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R2_H2_R1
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R2_H2_R1.H1 := by
  intro n ⟨hsum_prop, hn_pos⟩
  have hunit_eq : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_Ico]
    by_cases hdn : d = n
    · subst hdn
      have hdiv : n / n = 1 := Nat.div_self hn_pos
      simp [hn_pos, hdiv]
    · constructor
      · rintro ⟨⟨h1, h2⟩, hdvd, hcop⟩
        right
        exact ⟨⟨h1, by omega⟩, hdvd, hcop⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hdvd, hcop⟩)
        · exact absurd rfl hdn
        · exact ⟨⟨h1, by omega⟩, hdvd, hcop⟩
  have hn_notmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← unitary_sum_eq_prod hn_pos, hunit_eq, Finset.sum_insert hn_notmem, hsum_prop]
    omega
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have h2_each : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ hp_dvd)
      have hp_odd : Odd p := hpPrime.odd_of_ne_two hp_ne2
      have hpow_odd : Odd (p ^ n.factorization p) := hp_odd.pow
      obtain ⟨k, hk⟩ := hpow_odd
      exact ⟨k + 1, by omega⟩
    have hpow2 : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      have h := Finset.prod_dvd_prod_of_dvd (fun _ => 2) (fun p => 1 + p ^ n.factorization p) h2_each
      simpa only [Finset.prod_const] using h
    rw [hbal] at hpow2
    have hcard_le1 : n.primeFactors.card ≤ 1 := by
      by_contra hge2
      have h2le : 2 ≤ n.primeFactors.card := by omega
      have h4dvd : 4 ∣ 2 * n := dvd_trans (pow_dvd_pow 2 h2le) hpow2
      obtain ⟨k, hk⟩ := h4dvd
      exact hodd ⟨k, by omega⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with hc0 | hc1
    · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
      rw [hempty, Finset.prod_empty] at hbal
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
      have hprod_n : p ^ n.factorization p = n := by
        have h := prod_factorization_eq_self (by omega : n ≠ 0)
        rwa [hp_eq, Finset.prod_singleton] at h
      rw [hp_eq, Finset.prod_singleton, hprod_n] at hbal
      have hne1 : n ≠ 1 := by
        intro h1
        subst h1
        simp at hp_eq
      omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by omega⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_pos : 0 < padicValNat 2 n := by
    have h2sup : 2 ∈ n.factorization.support := by rwa [Nat.support_factorization]
    rw [← hfac2]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h2sup)
  refine ⟨ha_pos, ?_⟩
  set a : ℕ := padicValNat 2 n
  have h1a_dvd : 2 ^ a + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    rw [hbal, hfac2, add_comm] at h
    exact h
  have h2a_dvd : 2 ^ a ∣ n := pow_padicValNat_dvd
  have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' h2a_dvd
  have h1a_dvd' : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
    have h : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
      rw [← hn_eq, pow_succ]
      ring
    rwa [← h]
  have hcop : (2 ^ a + 1).Coprime (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
    intro h2
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    obtain ⟨k1, hk1⟩ := h2pow
    obtain ⟨k2, hk2⟩ := h2
    omega
  exact hcop.dvd_of_dvd_mul_left h1a_dvd'
