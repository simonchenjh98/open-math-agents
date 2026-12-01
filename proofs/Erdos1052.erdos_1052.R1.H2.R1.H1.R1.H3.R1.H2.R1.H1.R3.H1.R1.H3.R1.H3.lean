import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1
import Mathlib

namespace OMA.Erdos1052_R1H3R1_H3_Proof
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
  · intro T1 hT1pow T2 hT2pow heq
    have hT1 : T1 ⊆ n.primeFactors := Finset.mem_powerset.mp hT1pow
    have hT2 : T2 ⊆ n.primeFactors := Finset.mem_powerset.mp hT2pow
    ext p
    constructor
    · intro hp
      have hpn : p ∈ n.primeFactors := hT1 hp
      have hdvd : p ∣ g T2 := heq ▸ (hg_dvd_iff T1 hT1 p hpn).mp hp
      exact (hg_dvd_iff T2 hT2 p hpn).mp hdvd
    · intro hp
      have hpn : p ∈ n.primeFactors := hT2 hp
      have hdvd : p ∣ g T1 := heq.symm ▸ (hg_dvd_iff T2 hT2 p hpn).mp hp
      exact (hg_dvd_iff T1 hT1 p hpn).mp hdvd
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

private lemma euler_prod_of_unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum_prop, hn_pos⟩ := hn
  refine ⟨hn_pos, ?_⟩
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
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
    intro h
    omega
  rw [← unitary_sum_eq_prod hn_pos, hunit_eq, Finset.sum_insert hn_not_mem, hsum_prop]
  omega

private lemma two_pow_card_dvd_prod {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ S, 2 ∣ f p) : 2 ^ S.card ∣ ∏ p ∈ S, f p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, show (insert a s).card = s.card + 1 by simp [ha], pow_succ']
    have h1 : 2 ∣ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 2 ^ s.card ∣ ∏ p ∈ s, f p :=
      ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    exact mul_dvd_mul h1 h2

private lemma two_dvd_one_add_odd_pow {p e : ℕ} (hp : p % 2 = 1) : 2 ∣ 1 + p ^ e := by
  have hpow : p ^ e % 2 = 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih, hp]
      decide
  omega

private theorem main_H3 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1.H3 := by
  intro n hup
  obtain ⟨hn_pos, hprod⟩ := euler_prod_of_unitary_perfect hup
  let S : Finset ℕ := n.primeFactors.erase 2
  have h2_each : ∀ p ∈ S, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_pf : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_odd : p % 2 = 1 := by
      rcases hpPrime.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp_ne2
      · exact hodd
    exact two_dvd_one_add_odd_pow hp_odd
  have hpow_dvd_S : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) :=
    two_pow_card_dvd_prod h2_each
  have hS_dvd_all :
      (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2]
      exact dvd_mul_left _ _
    · have hSeq : S = n.primeFactors := by
        ext x
        simp only [S, Finset.mem_erase]
        exact ⟨fun h => h.2, fun hx => ⟨fun h => h2 (h ▸ hx), hx⟩⟩
      rw [hSeq]
  have hpow_dvd_2n : 2 ^ S.card ∣ 2 * n := by
    rw [← hprod]
    exact dvd_trans hpow_dvd_S hS_dvd_all
  have hle_fac : S.card ≤ (2 * n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hpow_dvd_2n
  have hfac2 : (2 : ℕ).factorization 2 = 1 := by
    have hge : 1 ≤ (2 : ℕ).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (2 : ℕ) ≠ 0)).mp (by decide)
    have hlt : ¬ 2 ≤ (2 : ℕ).factorization 2 := by
      intro h2
      have hd : 2 ^ 2 ∣ 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (2 : ℕ) ≠ 0)).mpr h2
      exact absurd hd (by decide)
    omega
  have hfac_2n : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply, hfac2]
  have hfac_padic : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  omega

end OMA.Erdos1052_R1H3R1_H3_Proof

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1.H3 :=
  OMA.Erdos1052_R1H3R1_H3_Proof.main_H3
