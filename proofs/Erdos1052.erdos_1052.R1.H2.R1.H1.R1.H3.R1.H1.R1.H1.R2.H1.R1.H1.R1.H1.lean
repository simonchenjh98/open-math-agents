import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

namespace OMA.P_E1052_R1_H1_R1_H1
open Finset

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
      have hdvd : p ∣ g T₂ := heq ▸ (hg_dvd_iff T₁ hT₁ p hpn).mp hp
      exact (hg_dvd_iff T₂ hT₂ p hpn).mp hdvd
    · intro hp
      have hpn : p ∈ n.primeFactors := hT₂ hp
      have hdvd : p ∣ g T₁ := heq.symm ▸ (hg_dvd_iff T₂ hT₂ p hpn).mp hp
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

private lemma prod_one_add_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rcases hn with ⟨hsum_prop, hn_pos⟩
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

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then powModAux fuel ((a * a) % m) (e / 2) m
    else (a * powModAux fuel ((a * a) % m) (e / 2) m) % m

private lemma powModAux_lt (fuel a e m : ℕ) (hm : 0 < m) :
    powModAux fuel a e m < m := by
  induction fuel generalizing a e with
  | zero => exact Nat.mod_lt 1 hm
  | succ fuel ih =>
    simp only [powModAux]
    split_ifs
    · exact Nat.mod_lt 1 hm
    · exact ih ((a * a) % m) (e / 2)
    · exact Nat.mod_lt _ hm

private lemma powModAux_spec (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    ((powModAux fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing a e with
  | zero =>
    have he : e = 0 := by simp at hfuel; omega
    subst he
    rw [powModAux, ZMod.natCast_mod, Nat.cast_one, pow_zero]
  | succ fuel ih =>
    simp only [powModAux]
    split_ifs with he0 he2
    · subst he0
      rw [ZMod.natCast_mod, Nat.cast_one, pow_zero]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hfuel
        omega
      rw [ih ((a * a) % m) (e / 2) hlt]
      have hsq : (((a * a) % m : ℕ) : ZMod m) = (a : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ← sq]
      rw [hsq, ← pow_mul]
      congr 1
      omega
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hfuel
        omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih ((a * a) % m) (e / 2) hlt]
      have hsq : (((a * a) % m : ℕ) : ZMod m) = (a : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ← sq]
      rw [hsq, ← pow_mul, ← pow_succ']
      congr 1
      omega

private lemma zmod_pow_eq_one_of_powMod (fuel p a e : ℕ)
    (hfuel : e < 2 ^ fuel) (h : powModAux fuel a e p = 1) :
    (a : ZMod p) ^ e = 1 := by
  rw [← powModAux_spec fuel a e p hfuel, h, Nat.cast_one]

private lemma zmod_pow_ne_one_of_powMod (fuel p a e : ℕ)
    (hp : 1 < p) (hfuel : e < 2 ^ fuel)
    (h : powModAux fuel a e p ≠ 1) :
    (a : ZMod p) ^ e ≠ 1 := by
  rw [← powModAux_spec fuel a e p hfuel]
  intro heq
  have h1 : ((powModAux fuel a e p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa only [Nat.cast_one] using heq
  have hval := congrArg ZMod.val h1
  have hlt : powModAux fuel a e p < p := powModAux_lt fuel a e p (by omega)
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hp] at hval
  exact h hval

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: xs => x.1 ^ x.2 * prodPow xs

private lemma exists_mem_of_prime_dvd_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ (facs : List (ℕ × ℕ)),
      (∀ x ∈ facs, x.1.Prime) →
      q ∣ prodPow facs →
      ∃ x ∈ facs, x.1 = q
  | [], _, hd => by
    simp only [prodPow] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    have h2 := hq.two_le
    omega
  | x :: xs, hpr, hd => by
    simp only [prodPow] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
      have hxp : x.1.Prime := hpr x (by simp)
      have heq : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq hxp).mp hqx
      exact ⟨x, by simp, heq.symm⟩
    · obtain ⟨y, hy, hyq⟩ :=
        exists_mem_of_prime_dvd_prodPow hq xs (fun z hz => hpr z (by simp [hz])) h2
      exact ⟨y, by simp [hy], hyq⟩

private def checkPratt (fuel p a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs =>
    if powModAux fuel a ((p - 1) / x.1) p = 1 then false
    else checkPratt fuel p a xs

private lemma checkPratt_sound (fuel p a : ℕ) :
    ∀ (facs : List (ℕ × ℕ)), checkPratt fuel p a facs = true →
      ∀ x ∈ facs, powModAux fuel a ((p - 1) / x.1) p ≠ 1
  | [], _, _, hx => by simp at hx
  | x :: xs, hc, y, hy => by
    simp only [checkPratt] at hc
    split_ifs at hc with h1
    · cases hc
    · simp at hy
      rcases hy with rfl | hy
      · exact h1
      · exact checkPratt_sound fuel p a xs hc y hy

private lemma prime_of_pratt (fuel p a : ℕ) (facs : List (ℕ × ℕ))
    (hp : 1 < p)
    (hfuel : p - 1 < 2 ^ fuel)
    (hprod : prodPow facs = p - 1)
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (ha : powModAux fuel a (p - 1) p = 1)
    (hcheck : checkPratt fuel p a facs = true) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p)
    (zmod_pow_eq_one_of_powMod fuel p a (p - 1) hfuel ha) ?_
  intro q hq hqd
  have hqd' : q ∣ prodPow facs := hprod.symm ▸ hqd
  obtain ⟨x, hx, hxq⟩ := exists_mem_of_prime_dvd_prodPow hq facs hprimes hqd'
  have hne : powModAux fuel a ((p - 1) / x.1) p ≠ 1 :=
    checkPratt_sound fuel p a facs hcheck x hx
  rw [← hxq]
  exact zmod_pow_ne_one_of_powMod fuel p a ((p - 1) / x.1) hp
    (lt_of_le_of_lt (Nat.div_le_self _ _) hfuel) hne

private lemma pr_2 : Nat.Prime 2 := by norm_num
private lemma pr_3 : Nat.Prime 3 := by norm_num
private lemma pr_5 : Nat.Prime 5 := by norm_num
private lemma pr_7 : Nat.Prime 7 := by norm_num
private lemma pr_11 : Nat.Prime 11 := by norm_num
private lemma pr_13 : Nat.Prime 13 := by norm_num
private lemma pr_17 : Nat.Prime 17 := by norm_num
private lemma pr_19 : Nat.Prime 19 := by norm_num
private lemma pr_23 : Nat.Prime 23 := by norm_num
private lemma pr_29 : Nat.Prime 29 := by norm_num
private lemma pr_31 : Nat.Prime 31 := by norm_num
private lemma pr_37 : Nat.Prime 37 := by norm_num
private lemma pr_41 : Nat.Prime 41 := by norm_num
private lemma pr_43 : Nat.Prime 43 := by norm_num
private lemma pr_53 : Nat.Prime 53 := by norm_num
private lemma pr_59 : Nat.Prime 59 := by norm_num
private lemma pr_61 : Nat.Prime 61 := by norm_num
private lemma pr_67 : Nat.Prime 67 := by norm_num
private lemma pr_73 : Nat.Prime 73 := by norm_num
private lemma pr_79 : Nat.Prime 79 := by norm_num
private lemma pr_83 : Nat.Prime 83 := by norm_num
private lemma pr_97 : Nat.Prime 97 := by norm_num
private lemma pr_103 : Nat.Prime 103 := by norm_num
private lemma pr_139 : Nat.Prime 139 := by norm_num
private lemma pr_151 : Nat.Prime 151 := by norm_num
private lemma pr_193 : Nat.Prime 193 := by norm_num
private lemma pr_223 : Nat.Prime 223 := by norm_num
private lemma pr_229 : Nat.Prime 229 := by norm_num
private lemma pr_239 : Nat.Prime 239 := by norm_num
private lemma pr_271 : Nat.Prime 271 := by norm_num
private lemma pr_293 : Nat.Prime 293 := by norm_num
private lemma pr_307 : Nat.Prime 307 := by norm_num
private lemma pr_463 : Nat.Prime 463 := by norm_num

private lemma pr_769 : Nat.Prime 769 := by
  refine prime_of_pratt 10 769 11 [(2, 8), (3, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact pr_2
  · exact pr_3
private lemma pr_821 : Nat.Prime 821 := by
  refine prime_of_pratt 10 821 2 [(2, 2), (5, 1), (41, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_41
private lemma pr_1021 : Nat.Prime 1021 := by
  refine prime_of_pratt 10 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_17
private lemma pr_1423 : Nat.Prime 1423 := by
  refine prime_of_pratt 11 1423 3 [(2, 1), (3, 2), (79, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_79
private lemma pr_2017 : Nat.Prime 2017 := by
  refine prime_of_pratt 11 2017 5 [(2, 5), (3, 2), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_7
private lemma pr_2243 : Nat.Prime 2243 := by
  refine prime_of_pratt 12 2243 2 [(2, 1), (19, 1), (59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_19
  · exact pr_59
private lemma pr_2593 : Nat.Prime 2593 := by
  refine prime_of_pratt 12 2593 7 [(2, 5), (3, 4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact pr_2
  · exact pr_3
private lemma pr_2749 : Nat.Prime 2749 := by
  refine prime_of_pratt 12 2749 6 [(2, 2), (3, 1), (229, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_229
private lemma pr_2851 : Nat.Prime 2851 := by
  refine prime_of_pratt 12 2851 2 [(2, 1), (3, 1), (5, 2), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_19
private lemma pr_3067 : Nat.Prime 3067 := by
  refine prime_of_pratt 12 3067 2 [(2, 1), (3, 1), (7, 1), (73, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_7
  · exact pr_73
private lemma pr_5501 : Nat.Prime 5501 := by
  refine prime_of_pratt 13 5501 2 [(2, 2), (5, 3), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_11
private lemma pr_6373 : Nat.Prime 6373 := by
  refine prime_of_pratt 13 6373 2 [(2, 2), (3, 3), (59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_59
private lemma pr_6709 : Nat.Prime 6709 := by
  refine prime_of_pratt 13 6709 2 [(2, 2), (3, 1), (13, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_13
  · exact pr_43
private lemma pr_8069 : Nat.Prime 8069 := by
  refine prime_of_pratt 13 8069 2 [(2, 2), (2017, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact pr_2
  · exact pr_2017
private lemma pr_8539 : Nat.Prime 8539 := by
  refine prime_of_pratt 14 8539 2 [(2, 1), (3, 1), (1423, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_1423
private lemma pr_10453 : Nat.Prime 10453 := by
  refine prime_of_pratt 14 10453 5 [(2, 2), (3, 1), (13, 1), (67, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_13
  · exact pr_67
private lemma pr_16493 : Nat.Prime 16493 := by
  refine prime_of_pratt 15 16493 2 [(2, 2), (7, 1), (19, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_7
  · exact pr_19
  · exact pr_31
private lemma pr_18427 : Nat.Prime 18427 := by
  refine prime_of_pratt 15 18427 2 [(2, 1), (3, 1), (37, 1), (83, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_37
  · exact pr_83
private lemma pr_26713 : Nat.Prime 26713 := by
  refine prime_of_pratt 15 26713 10 [(2, 3), (3, 2), (7, 1), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_7
  · exact pr_53
private lemma pr_38239 : Nat.Prime 38239 := by
  refine prime_of_pratt 16 38239 13 [(2, 1), (3, 1), (6373, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_6373
private lemma pr_53831 : Nat.Prime 53831 := by
  refine prime_of_pratt 16 53831 7 [(2, 1), (5, 1), (7, 1), (769, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_7
  · exact pr_769
private lemma pr_68311 : Nat.Prime 68311 := by
  refine prime_of_pratt 17 68311 6 [(2, 1), (3, 3), (5, 1), (11, 1), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_11
  · exact pr_23
private lemma pr_107671 : Nat.Prime 107671 := by
  refine prime_of_pratt 17 107671 6 [(2, 1), (3, 1), (5, 1), (37, 1), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_37
  · exact pr_97
private lemma pr_267131 : Nat.Prime 267131 := by
  refine prime_of_pratt 19 267131 2 [(2, 1), (5, 1), (26713, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_26713
private lemma pr_570461 : Nat.Prime 570461 := by
  refine prime_of_pratt 20 570461 7 [(2, 2), (5, 1), (11, 1), (2593, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_11
  · exact pr_2593
private lemma pr_956353 : Nat.Prime 956353 := by
  refine prime_of_pratt 20 956353 7 [(2, 6), (3, 1), (17, 1), (293, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_17
  · exact pr_293
private lemma pr_10630441 : Nat.Prime 10630441 := by
  refine prime_of_pratt 24 10630441 7 [(2, 3), (3, 4), (5, 1), (17, 1), (193, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_17
  · exact pr_193
private lemma pr_17163827 : Nat.Prime 17163827 := by
  refine prime_of_pratt 25 17163827 2 [(2, 1), (821, 1), (10453, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_821
  · exact pr_10453
private lemma pr_21260881 : Nat.Prime 21260881 := by
  refine prime_of_pratt 25 21260881 21 [(2, 4), (3, 4), (5, 1), (17, 1), (193, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_17
  · exact pr_193
private lemma pr_22996651 : Nat.Prime 22996651 := by
  refine prime_of_pratt 25 22996651 2 [(2, 1), (3, 1), (5, 2), (19, 1), (8069, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_19
  · exact pr_8069
private lemma pr_42521761 : Nat.Prime 42521761 := by
  refine prime_of_pratt 26 42521761 11 [(2, 5), (3, 4), (5, 1), (17, 1), (193, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_17
  · exact pr_193
private lemma pr_56737873 : Nat.Prime 56737873 := by
  refine prime_of_pratt 26 56737873 5 [(2, 4), (3, 2), (23, 1), (37, 1), (463, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_23
  · exact pr_37
  · exact pr_463
private lemma pr_1743831169 : Nat.Prime 1743831169 := by
  refine prime_of_pratt 31 1743831169 7 [(2, 7), (3, 1), (17, 1), (267131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_17
  · exact pr_267131
private lemma pr_374857981681 : Nat.Prime 374857981681 := by
  refine prime_of_pratt 39 374857981681 11 [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1), (17163827, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_7
  · exact pr_13
  · exact pr_17163827

private lemma add_one_dvd_pow_odd_add_one (x : ℕ) : ∀ k : ℕ, x + 1 ∣ x ^ (2 * k + 1) + 1
  | 0 => by simp
  | k + 1 => by
    have ih := Int.natCast_dvd_natCast.mpr (add_one_dvd_pow_odd_add_one x k)
    rw [← Int.natCast_dvd_natCast]
    push_cast at ih ⊢
    obtain ⟨m, hm⟩ := ih
    refine ⟨(x : ℤ) ^ 2 * m - ((x : ℤ) - 1), ?_⟩
    have hpow : (x : ℤ) ^ (2 * (k + 1) + 1) + 1 =
        (x : ℤ) ^ 2 * ((x : ℤ) ^ (2 * k + 1) + 1) - ((x : ℤ) + 1) * ((x : ℤ) - 1) := by ring
    rw [hpow, hm]
    ring

private lemma three_pow_add_one_dvd (d e : ℕ) (hd : e % (2 * d) = d) :
    3 ^ d + 1 ∣ 1 + 3 ^ e := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hdiv := Nat.div_add_mod e (2 * d)
    rw [hd] at hdiv
    rw [← hdiv]
    ring
  rw [he, pow_mul, add_comm 1]
  exact add_one_dvd_pow_odd_add_one (3 ^ d) (e / (2 * d))

private lemma odd_prime_dvd_of_dvd_two_mul {q n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 * n) : q ∣ n := by
  rcases hq.dvd_mul.mp hd with h2 | hn
  · exfalso
    have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
    have hge := hq.two_le
    omega
  · exact hn

private lemma odd_prime_sq_dvd_of_dvd_two_mul {q n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ^ 2 ∣ 2 * n) : q ^ 2 ∣ n := by
  have hcop : Nat.Coprime (q ^ 2) 2 :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left 2
  exact hcop.dvd_of_dvd_mul_left hd

private lemma fac_eq_one_of_mem_ne {n c p : ℕ} (hn : 0 < n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3 ∨ q = c)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpc : p ≠ c) :
    n.factorization p = 1 := by
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hge1 : 1 ≤ n.factorization p := by
    have hne : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    omega
  have hnsq : ¬ p ^ 2 ∣ n := by
    intro hsq
    rcases (hS p).mp ⟨hpPrime, hp2, hsq⟩ with rfl | rfl
    · exact hp3 rfl
    · exact hpc rfl
  have hlt2 : n.factorization p < 2 := by
    by_contra hge2
    have hpow : p ^ 2 ∣ p ^ n.factorization p := pow_dvd_pow p (by omega)
    have hd2 : p ^ n.factorization p ∣ n := by
      rw [← prod_factorization_eq_self (by omega : n ≠ 0)]
      exact Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp
    exact hnsq (dvd_trans hpow hd2)
  omega

private lemma mem_pf_of_dvd_factor {n r q : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hr : r ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + r ^ n.factorization r) :
    q ∈ n.primeFactors := by
  have hfdvd : (1 + r ^ n.factorization r) ∣ 2 * n := by
    rw [← hup]
    exact Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hr
  have hqn : q ∣ n := odd_prime_dvd_of_dvd_two_mul hq hq2 (dvd_trans hd hfdvd)
  exact Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩

private lemma mem_pf_of_dvd_three_pow {n q : ℕ} (d : ℕ) (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % (2 * d) = d)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 3 ^ d + 1) :
    q ∈ n.primeFactors :=
  mem_pf_of_dvd_factor hn hup h3 hq hq2 (dvd_trans hd (three_pow_add_one_dvd d _ he))

private lemma step_p {n c p q : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpc : p ≠ c)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p + 1) :
    q ∈ n.primeFactors := by
  have hfac := fac_eq_one_of_mem_ne hn hS hp hp2 hp3 hpc
  have hd' : q ∣ 1 + p ^ n.factorization p := by
    rw [hfac, pow_one, add_comm]
    exact hd
  exact mem_pf_of_dvd_factor hn hup hp hq hq2 hd'

private lemma eq_c_of_sq_p {n c p q : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpc : p ≠ c)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hd : q ^ 2 ∣ p + 1) :
    c = q := by
  have hfac := fac_eq_one_of_mem_ne hn hS hp hp2 hp3 hpc
  have hfdvd : (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hup]
    exact Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hp
  rw [hfac, pow_one, add_comm] at hfdvd
  have hq2n : q ^ 2 ∣ n := odd_prime_sq_dvd_of_dvd_two_mul hq hq2 (dvd_trans hd hfdvd)
  rcases (hS q).mp ⟨hq, hq2, hq2n⟩ with h3 | hc
  · exact absurd h3 hq3
  · exact hc.symm

private lemma eq_c_of_two_sources {n c r₁ r₂ q : ℕ}
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (hr₁ : r₁ ∈ n.primeFactors) (hr₂ : r₂ ∈ n.primeFactors) (hne : r₁ ≠ r₂)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd₁ : q ∣ 1 + r₁ ^ n.factorization r₁) (hd₂ : q ∣ 1 + r₂ ^ n.factorization r₂) :
    c = q := by
  have hsub : ({r₁, r₂} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr₁
    · exact hr₂
  have hprod_dvd : (∏ t ∈ ({r₁, r₂} : Finset ℕ), (1 + t ^ n.factorization t)) ∣ 2 * n := by
    rw [← hup, ← Finset.prod_sdiff hsub]
    exact dvd_mul_left _ _
  rw [Finset.prod_insert (by simp [hne]), Finset.prod_singleton] at hprod_dvd
  have hq2_dvd : q ^ 2 ∣ (1 + r₁ ^ n.factorization r₁) * (1 + r₂ ^ n.factorization r₂) := by
    rw [sq]
    exact mul_dvd_mul hd₁ hd₂
  have hq2_n : q ^ 2 ∣ n :=
    odd_prime_sq_dvd_of_dvd_two_mul hq hq2 (dvd_trans hq2_dvd hprod_dvd)
  rcases (hS q).mp ⟨hq, hq2, hq2_n⟩ with h3 | hc
  · exact absurd h3 hq3
  · exact hc.symm

private lemma eq_c_of_three_and_p {n c p q : ℕ} (d : ℕ) (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % (2 * d) = d)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpc : p ≠ c)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd3 : q ∣ 3 ^ d + 1) (hdp : q ∣ p + 1) :
    c = q := by
  have hfac := fac_eq_one_of_mem_ne hn hS hp hp2 hp3 hpc
  have hd1 : q ∣ 1 + 3 ^ n.factorization 3 := dvd_trans hd3 (three_pow_add_one_dvd d _ he)
  have hd2 : q ∣ 1 + p ^ n.factorization p := by
    rw [hfac, pow_one, add_comm]
    exact hdp
  exact eq_c_of_two_sources hup hS h3 hp hp3.symm hq hq2 hq3 hd1 hd2

private lemma eq_c_of_two_p {n c p₁ p₂ q : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors) (hne : p₁ ≠ p₂)
    (hp₁2 : p₁ ≠ 2) (hp₁3 : p₁ ≠ 3) (hp₁c : p₁ ≠ c)
    (hp₂2 : p₂ ≠ 2) (hp₂3 : p₂ ≠ 3) (hp₂c : p₂ ≠ c)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd₁ : q ∣ p₁ + 1) (hd₂ : q ∣ p₂ + 1) :
    c = q := by
  have hf1 := fac_eq_one_of_mem_ne hn hS hp₁ hp₁2 hp₁3 hp₁c
  have hf2 := fac_eq_one_of_mem_ne hn hS hp₂ hp₂2 hp₂3 hp₂c
  have h1 : q ∣ 1 + p₁ ^ n.factorization p₁ := by rw [hf1, pow_one, add_comm]; exact hd₁
  have h2 : q ∣ 1 + p₂ ^ n.factorization p₂ := by rw [hf2, pow_one, add_comm]; exact hd₂
  exact eq_c_of_two_sources hup hS hp₁ hp₂ hne hq hq2 hq3 h1 h2

private lemma case_34 {n c : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % 68 = 34) : False := by
  have h956353 : 956353 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 34 hn hup h3 he pr_956353 (by decide) ⟨17438311690, by norm_num⟩
  have h1743831169 : 1743831169 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 34 hn hup h3 he pr_1743831169 (by decide) ⟨9563530, by norm_num⟩
  by_cases hc5 : c = 5
  · have h68311 : 68311 ∈ n.primeFactors :=
      step_p hn hup hS h956353 (by decide) (by decide) (by omega) pr_68311 (by decide) ⟨14, by norm_num⟩
    have h8539 : 8539 ∈ n.primeFactors :=
      step_p hn hup hS h68311 (by decide) (by decide) (by omega) pr_8539 (by decide) ⟨8, by norm_num⟩
    have hc7 : c = 7 := eq_c_of_two_p hn hup hS h956353 h8539 (by decide)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
      pr_7 (by decide) (by decide) ⟨136622, by norm_num⟩ ⟨1220, by norm_num⟩
    omega
  · by_cases hcb : c = 1743831169
    · have h68311 : 68311 ∈ n.primeFactors :=
        step_p hn hup hS h956353 (by decide) (by decide) (by omega) pr_68311 (by decide) ⟨14, by norm_num⟩
      have h8539 : 8539 ∈ n.primeFactors :=
        step_p hn hup hS h68311 (by decide) (by decide) (by omega) pr_8539 (by decide) ⟨8, by norm_num⟩
      have h5 : c = 5 := eq_c_of_three_and_p 34 hn hup hS h3 he h8539
        (by decide) (by decide) (by omega) pr_5 (by decide) (by decide)
        ⟨3335436339933314, by norm_num⟩ ⟨1708, by norm_num⟩
      omega
    · have h5 : c = 5 := eq_c_of_three_and_p 34 hn hup hS h3 he h1743831169
        (by decide) (by decide) (by omega) pr_5 (by decide) (by decide)
        ⟨3335436339933314, by norm_num⟩ ⟨348766234, by norm_num⟩
      exact hc5 h5

private lemma case_37 {n c : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % 74 = 37) : False := by
  have h18427 : 18427 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 37 hn hup h3 he pr_18427 (by decide) ⟨24436094095132, by norm_num⟩
  have h107671 : 107671 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 37 hn hup h3 he pr_107671 (by decide) ⟨4182035143084, by norm_num⟩
  have h56737873 : 56737873 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 37 hn hup h3 he pr_56737873 (by decide) ⟨7936214068, by norm_num⟩
  by_cases hc17 : c = 17
  · have h43 : 43 ∈ n.primeFactors :=
      step_p hn hup hS h107671 (by decide) (by decide) (by omega) pr_43 (by decide) ⟨2504, by norm_num⟩
    have h53831 : 53831 ∈ n.primeFactors :=
      step_p hn hup hS h56737873 (by decide) (by decide) (by omega) pr_53831 (by decide) ⟨1054, by norm_num⟩
    have h2243 : 2243 ∈ n.primeFactors :=
      step_p hn hup hS h53831 (by decide) (by decide) (by omega) pr_2243 (by decide) ⟨24, by norm_num⟩
    have hc11 : c = 11 := eq_c_of_two_p hn hup hS h43 h2243 (by decide)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
      pr_11 (by decide) (by decide) ⟨4, by norm_num⟩ ⟨204, by norm_num⟩
    omega
  · by_cases hca : c = 18427
    · have h53831 : 53831 ∈ n.primeFactors :=
        step_p hn hup hS h56737873 (by decide) (by decide) (by omega) pr_53831 (by decide) ⟨1054, by norm_num⟩
      have h2243 : 2243 ∈ n.primeFactors :=
        step_p hn hup hS h53831 (by decide) (by decide) (by omega) pr_2243 (by decide) ⟨24, by norm_num⟩
      have h17 : c = 17 := eq_c_of_two_p hn hup hS h56737873 h2243 (by decide)
        (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
        pr_17 (by decide) (by decide) ⟨3337522, by norm_num⟩ ⟨132, by norm_num⟩
      omega
    · by_cases hcb : c = 56737873
      · have h271 : 271 ∈ n.primeFactors :=
          step_p hn hup hS h18427 (by decide) (by decide) (by omega) pr_271 (by decide) ⟨68, by norm_num⟩
        have h17 : c = 17 := eq_c_of_two_p hn hup hS h18427 h271 (by decide)
          (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
          pr_17 (by decide) (by decide) ⟨1084, by norm_num⟩ ⟨16, by norm_num⟩
        omega
      · have h17 : c = 17 := eq_c_of_two_p hn hup hS h18427 h56737873 (by decide)
          (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
          pr_17 (by decide) (by decide) ⟨1084, by norm_num⟩ ⟨3337522, by norm_num⟩
        exact hc17 h17

private lemma case_14 {n c : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % 28 = 14) : c = 5 := by
  have h29 : 29 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 14 hn hup h3 he pr_29 (by decide) ⟨164930, by norm_num⟩
  have h16493 : 16493 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 14 hn hup h3 he pr_16493 (by decide) ⟨290, by norm_num⟩
  by_cases hc29 : c = 29
  · have h2749 : 2749 ∈ n.primeFactors :=
      step_p hn hup hS h16493 (by decide) (by decide) (by omega) pr_2749 (by decide) ⟨6, by norm_num⟩
    have hc5 : c = 5 := eq_c_of_sq_p hn hup hS h2749 (by decide) (by decide) (by omega)
      pr_5 (by decide) (by decide) ⟨110, by norm_num⟩
    omega
  · exact eq_c_of_three_and_p 14 hn hup hS h3 he h29
      (by decide) (by decide) (by omega) pr_5 (by decide) (by decide)
      ⟨956594, by norm_num⟩ ⟨6, by norm_num⟩

private lemma case_17 {n c : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % 34 = 17) : c = 7 := by
  have h103 : 103 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 17 hn hup h3 he pr_103 (by decide) ⟨1253788, by norm_num⟩
  have h307 : 307 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 17 hn hup h3 he pr_307 (by decide) ⟨420652, by norm_num⟩
  have h1021 : 1021 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 17 hn hup h3 he pr_1021 (by decide) ⟨126484, by norm_num⟩
  by_cases hc307 : c = 307
  · have h13 : 13 ∈ n.primeFactors :=
      step_p hn hup hS h103 (by decide) (by decide) (by omega) pr_13 (by decide) ⟨8, by norm_num⟩
    have hc7 : c = 7 := eq_c_of_two_p hn hup hS h13 h1021 (by decide)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
      pr_7 (by decide) (by decide) ⟨2, by norm_num⟩ ⟨146, by norm_num⟩
    omega
  · by_cases hc1021 : c = 1021
    · have h13 : 13 ∈ n.primeFactors :=
        step_p hn hup hS h103 (by decide) (by decide) (by omega) pr_13 (by decide) ⟨8, by norm_num⟩
      have hc7 : c = 7 := eq_c_of_two_p hn hup hS h13 h307 (by decide)
        (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
        pr_7 (by decide) (by decide) ⟨2, by norm_num⟩ ⟨44, by norm_num⟩
      omega
    · exact eq_c_of_two_p hn hup hS h307 h1021 (by decide)
        (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
        pr_7 (by decide) (by decide) ⟨44, by norm_num⟩ ⟨146, by norm_num⟩

private lemma case_20 {n c : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % 40 = 20) :
    c ∈ ([42521761, 21260881, 10630441] : List ℕ) := by
  by_contra hnot
  have hc1 : c ≠ 42521761 := fun h => hnot (by simp [h])
  have hc2 : c ≠ 21260881 := fun h => hnot (by simp [h])
  have hc3 : c ≠ 10630441 := fun h => hnot (by simp [h])
  have h41 : 41 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 20 hn hup h3 he pr_41 (by decide) ⟨85043522, by norm_num⟩
  have h42521761 : 42521761 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 20 hn hup h3 he pr_42521761 (by decide) ⟨82, by norm_num⟩
  have h21260881 : 21260881 ∈ n.primeFactors :=
    step_p hn hup hS h42521761 (by decide) (by decide) (by omega) pr_21260881 (by decide) ⟨2, by norm_num⟩
  have h10630441 : 10630441 ∈ n.primeFactors :=
    step_p hn hup hS h21260881 (by decide) (by decide) (by omega) pr_10630441 (by decide) ⟨2, by norm_num⟩
  have h139 : 139 ∈ n.primeFactors :=
    step_p hn hup hS h10630441 (by decide) (by decide) (by omega) pr_139 (by decide) ⟨76478, by norm_num⟩
  have h38239 : 38239 ∈ n.primeFactors :=
    step_p hn hup hS h10630441 (by decide) (by decide) (by omega) pr_38239 (by decide) ⟨278, by norm_num⟩
  by_cases hc7 : c = 7
  · have hc5 : c = 5 := eq_c_of_two_p hn hup hS h139 h38239 (by decide)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
      pr_5 (by decide) (by decide) ⟨28, by norm_num⟩ ⟨7648, by norm_num⟩
    omega
  · by_cases hc41 : c = 41
    · have hc5 : c = 5 := eq_c_of_two_p hn hup hS h139 h38239 (by decide)
        (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
        pr_5 (by decide) (by decide) ⟨28, by norm_num⟩ ⟨7648, by norm_num⟩
      omega
    · by_cases hc139 : c = 139
      · have h239 : 239 ∈ n.primeFactors :=
          step_p hn hup hS h38239 (by decide) (by decide) (by omega) pr_239 (by decide) ⟨160, by norm_num⟩
        have hc5 : c = 5 := eq_c_of_two_p hn hup hS h38239 h239 (by decide)
          (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
          pr_5 (by decide) (by decide) ⟨7648, by norm_num⟩ ⟨48, by norm_num⟩
        omega
      · have h7 : c = 7 := eq_c_of_two_p hn hup hS h41 h139 (by decide)
          (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
          pr_7 (by decide) (by decide) ⟨6, by norm_num⟩ ⟨20, by norm_num⟩
        exact hc7 h7

private lemma case_22 {n c : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % 44 = 22) :
    c ∈ ([570461, 3067] : List ℕ) := by
  by_contra hnot
  have hc1 : c ≠ 570461 := fun h => hnot (by simp [h])
  have hc2 : c ≠ 3067 := fun h => hnot (by simp [h])
  have h5501 : 5501 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 22 hn hup h3 he pr_5501 (by decide) ⟨5704610, by norm_num⟩
  have h570461 : 570461 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 22 hn hup h3 he pr_570461 (by decide) ⟨55010, by norm_num⟩
  have h3067 : 3067 ∈ n.primeFactors :=
    step_p hn hup hS h570461 (by decide) (by decide) (by omega) pr_3067 (by decide) ⟨186, by norm_num⟩
  have h13 : 13 ∈ n.primeFactors :=
    step_p hn hup hS h3067 (by decide) (by decide) (by omega) pr_13 (by decide) ⟨236, by norm_num⟩
  have h59 : 59 ∈ n.primeFactors :=
    step_p hn hup hS h3067 (by decide) (by decide) (by omega) pr_59 (by decide) ⟨52, by norm_num⟩
  by_cases hc5 : c = 5
  · have hc7 : c = 7 := eq_c_of_two_p hn hup hS h5501 h13 (by decide)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
      pr_7 (by decide) (by decide) ⟨786, by norm_num⟩ ⟨2, by norm_num⟩
    omega
  · by_cases hc59 : c = 59
    · have hc7 : c = 7 := eq_c_of_two_p hn hup hS h5501 h13 (by decide)
        (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
        pr_7 (by decide) (by decide) ⟨786, by norm_num⟩ ⟨2, by norm_num⟩
      omega
    · have h5 : c = 5 := eq_c_of_three_and_p 22 hn hup hS h3 he h59
        (by decide) (by decide) (by omega) pr_5 (by decide) (by decide)
        ⟨6276211922, by norm_num⟩ ⟨12, by norm_num⟩
      exact hc5 h5

private lemma case_25 {n c : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % 50 = 25) :
    c = 22996651 := by
  by_contra hc1
  have h151 : 151 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 25 hn hup h3 he pr_151 (by decide) ⟨5611182844, by norm_num⟩
  have h22996651 : 22996651 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 25 hn hup h3 he pr_22996651 (by decide) ⟨36844, by norm_num⟩
  have h29 : 29 ∈ n.primeFactors :=
    step_p hn hup hS h22996651 (by decide) (by decide) (by omega) pr_29 (by decide) ⟨792988, by norm_num⟩
  have h223 : 223 ∈ n.primeFactors :=
    step_p hn hup hS h22996651 (by decide) (by decide) (by omega) pr_223 (by decide) ⟨103124, by norm_num⟩
  by_cases hc7 : c = 7
  · have h19 : 19 ∈ n.primeFactors :=
      step_p hn hup hS h151 (by decide) (by decide) (by omega) pr_19 (by decide) ⟨8, by norm_num⟩
    have hc5 : c = 5 := eq_c_of_two_p hn hup hS h19 h29 (by decide)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
      pr_5 (by decide) (by decide) ⟨4, by norm_num⟩ ⟨6, by norm_num⟩
    omega
  · by_cases hc223 : c = 223
    · have h19 : 19 ∈ n.primeFactors :=
        step_p hn hup hS h151 (by decide) (by decide) (by omega) pr_19 (by decide) ⟨8, by norm_num⟩
      have hc5 : c = 5 := eq_c_of_two_p hn hup hS h19 h29 (by decide)
        (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
        pr_5 (by decide) (by decide) ⟨4, by norm_num⟩ ⟨6, by norm_num⟩
      omega
    · have h7 : c = 7 := eq_c_of_two_p hn hup hS h22996651 h223 (by decide)
        (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
        pr_7 (by decide) (by decide) ⟨3285236, by norm_num⟩ ⟨32, by norm_num⟩
      exact hc7 h7

private lemma case_35 {n c : ℕ} (hn : 0 < n)
    (hup : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 % 70 = 35) :
    c = 374857981681 := by
  by_contra hc1
  have h61 : 61 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 35 hn hup h3 he pr_61 (by decide) ⟨820189263918028, by norm_num⟩
  have h374857981681 : 374857981681 ∈ n.primeFactors :=
    mem_pf_of_dvd_three_pow 35 hn hup h3 he pr_374857981681 (by decide) ⟨133468, by norm_num⟩
  have h239 : 239 ∈ n.primeFactors :=
    step_p hn hup hS h374857981681 (by decide) (by decide) (by omega) pr_239 (by decide) ⟨1568443438, by norm_num⟩
  have h2851 : 2851 ∈ n.primeFactors :=
    step_p hn hup hS h374857981681 (by decide) (by decide) (by omega) pr_2851 (by decide) ⟨131482982, by norm_num⟩
  have h6709 : 6709 ∈ n.primeFactors :=
    step_p hn hup hS h374857981681 (by decide) (by decide) (by omega) pr_6709 (by decide) ⟨55873898, by norm_num⟩
  by_cases hc61 : c = 61
  · have hc5 : c = 5 := eq_c_of_two_p hn hup hS h239 h6709 (by decide)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
      pr_5 (by decide) (by decide) ⟨48, by norm_num⟩ ⟨1342, by norm_num⟩
    omega
  · by_cases hc6709 : c = 6709
    · have hc31 : c = 31 := eq_c_of_two_p hn hup hS h61 h2851 (by decide)
        (by decide) (by decide) (by omega) (by decide) (by decide) (by omega)
        pr_31 (by decide) (by decide) ⟨2, by norm_num⟩ ⟨92, by norm_num⟩
      omega
    · have h61c : c = 61 := eq_c_of_three_and_p 35 hn hup hS h3 he h6709
        (by decide) (by decide) (by omega) pr_61 (by decide) (by decide)
        ⟨820189263918028, by norm_num⟩ ⟨110, by norm_num⟩
      exact hc61 h61c

theorem main_H1 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro n hn c _hc _hc5 _hcCap hS
  have hn_pos : 0 < n := hn.2
  have hup := prod_one_add_eq_two_mul hn
  have h3spec : Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ 3 ^ 2 ∣ n := (hS 3).mpr (Or.inl rfl)
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h3spec.1, dvd_trans (dvd_pow_self 3 (by decide : 2 ≠ 0)) h3spec.2.2, by omega⟩
  exact ⟨case_34 hn_pos hup hS h3, case_37 hn_pos hup hS h3, case_14 hn_pos hup hS h3,
    case_17 hn_pos hup hS h3, case_20 hn_pos hup hS h3, case_22 hn_pos hup hS h3,
    case_25 hn_pos hup hS h3, case_35 hn_pos hup hS h3⟩

end OMA.P_E1052_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 :=
  OMA.P_E1052_R1_H1_R1_H1.main_H1
