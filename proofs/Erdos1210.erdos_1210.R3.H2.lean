import OMAReductions.R_Erdos1210_erdos_1210_R3
import Mathlib

namespace OMA.E1210H2

open Finset

private lemma sum_partition {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (g : α → β) (f : α → ℝ)
    (hg : ∀ x ∈ s, g x ∈ t) :
    ∑ x ∈ s, f x = ∑ y ∈ t, ∑ x ∈ s.filter (fun x => g x = y), f x := by
  have h1 : ∀ y ∈ t, ∑ x ∈ s.filter (fun x => g x = y), f x =
      ∑ x ∈ s, if g x = y then f x else 0 := fun _ _ => Finset.sum_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  symm
  rw [Finset.sum_eq_single (g x)]
  · simp
  · intro y _ hy
    exact if_neg (Ne.symm hy)
  · intro hnot
    exact absurd (hg x hx) hnot

private lemma sum_double_le_of_inj {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (t : Finset β) (u : Finset γ) (g : α → β → γ) (f : γ → ℝ)
    (hf : ∀ c ∈ u, 0 ≤ f c)
    (hmaps : ∀ a ∈ s, ∀ b ∈ t, g a b ∈ u)
    (hinj : ∀ a1 ∈ s, ∀ b1 ∈ t, ∀ a2 ∈ s, ∀ b2 ∈ t, g a1 b1 = g a2 b2 → a1 = a2 ∧ b1 = b2) :
    ∑ a ∈ s, ∑ b ∈ t, f (g a b) ≤ ∑ c ∈ u, f c := by
  have hdisj : (s : Set α).PairwiseDisjoint (fun a => t.image (g a)) := by
    intro a1 ha1 a2 ha2 hne
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨b2, hb2, heq⟩
    exact hne (hinj a2 ha2 b2 hb2 a1 ha1 b1 hb1 heq).1.symm
  have hsub : s.biUnion (fun a => t.image (g a)) ⊆ u := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨a, ha, hca⟩
    rcases Finset.mem_image.mp hca with ⟨b, hb, rfl⟩
    exact hmaps a ha b hb
  have h1 : ∑ a ∈ s, ∑ b ∈ t, f (g a b) = ∑ a ∈ s, ∑ c ∈ t.image (g a), f c := by
    refine Finset.sum_congr rfl fun a ha => (Finset.sum_image ?_).symm
    intro b1 hb1 b2 hb2 heq
    exact (hinj a ha b1 hb1 a ha b2 hb2 heq).2
  rw [h1, ← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c hc _ => hf c hc)

private lemma div_count_Ioc (L M q : ℕ) (hq : 0 < q) :
    |(((Finset.Ioc L (L + M)).filter (fun a => q ∣ a)).card : ℝ) - (M : ℝ) / (q : ℝ)| ≤ 1 := by
  have hLdiv : q * (L / q) + L % q = L := Nat.div_add_mod L q
  have hLmod : L % q < q := Nat.mod_lt L hq
  have hLMdiv : q * ((L + M) / q) + (L + M) % q = L + M := Nat.div_add_mod (L + M) q
  have hLMmod : (L + M) % q < q := Nat.mod_lt (L + M) hq
  have hfilt : (Finset.Ioc L (L + M)).filter (fun a => q ∣ a) =
      (Finset.Ioc (L / q) ((L + M) / q)).image (fun t => q * t) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hLa, haLM⟩, ⟨t, rfl⟩⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · by_contra h
        have hle : t ≤ L / q := Nat.le_of_not_lt h
        have hm := Nat.mul_le_mul_left q hle
        omega
      · by_contra h
        have hlt : (L + M) / q + 1 ≤ t := Nat.lt_of_not_ge h
        have hm := Nat.mul_le_mul_left q hlt
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right q t⟩
      · have h1 : L / q + 1 ≤ t := ht1
        have hm := Nat.mul_le_mul_left q h1
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      · have hm := Nat.mul_le_mul_left q ht2
        omega
  have hcard : ((Finset.Ioc L (L + M)).filter (fun a => q ∣ a)).card =
      (L + M) / q - L / q := by
    rw [hfilt, Finset.card_image_of_injective _ (fun t1 t2 h => Nat.mul_left_cancel hq h),
      Nat.card_Ioc]
  have hdiv_le : L / q ≤ (L + M) / q := Nat.div_le_div_right (Nat.le_add_right L M)
  have hN : (((Finset.Ioc L (L + M)).filter (fun a => q ∣ a)).card : ℝ) =
      (((L + M) / q : ℕ) : ℝ) - ((L / q : ℕ) : ℝ) := by
    rw [hcard, Nat.cast_sub hdiv_le]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) * ((L / q : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : q * (L / q) ≤ L)
  have h2 : (L : ℝ) < (q : ℝ) * ((L / q : ℕ) : ℝ) + (q : ℝ) := by
    exact_mod_cast (by omega : L < q * (L / q) + q)
  have h3 : (q : ℝ) * (((L + M) / q : ℕ) : ℝ) ≤ (L : ℝ) + (M : ℝ) := by
    exact_mod_cast (by omega : q * ((L + M) / q) ≤ L + M)
  have h4 : (L : ℝ) + (M : ℝ) < (q : ℝ) * (((L + M) / q : ℕ) : ℝ) + (q : ℝ) := by
    exact_mod_cast (by omega : L + M < q * ((L + M) / q) + q)
  have hmul : (q : ℝ) * ((((Finset.Ioc L (L + M)).filter (fun a => q ∣ a)).card : ℝ) -
      (M : ℝ) / (q : ℝ)) =
      (q : ℝ) * ((((L + M) / q : ℕ) : ℝ) - ((L / q : ℕ) : ℝ)) - (M : ℝ) := by
    rw [hN]
    field_simp [hqR.ne']
    ring
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

private def mu (n : ℕ) : ℝ := (-1 : ℝ) ^ n.primeFactors.card

private lemma mu_sq (n : ℕ) : mu n * mu n = 1 := by
  unfold mu
  rw [← pow_add, ← two_mul, pow_mul]
  have h : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [h, one_pow]

private lemma abs_mu (n : ℕ) : |mu n| = 1 := by
  unfold mu
  rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma mu_one : mu 1 = 1 := by
  simp [mu, Nat.primeFactors_one]

private lemma mu_prime {p : ℕ} (hp : p.Prime) : mu p = -1 := by
  simp [mu, hp.primeFactors]

private lemma mu_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    mu (a * b) = mu a * mu b := by
  unfold mu
  rw [Nat.primeFactors_mul ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Nat.mem_primeFactors] at hpa hpb
    have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa.2.1 hpb.2.1
    rw [hcop] at hd
    exact hpa.1.not_dvd_one hd
  rw [Finset.card_union_of_disjoint hdisj, pow_add]

private lemma prime_squarefree {p : ℕ} (hp : p.Prime) : Squarefree p := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hqq
  have hqp : q ∣ p := dvd_trans (dvd_mul_left q q) hqq
  rcases hp.eq_one_or_self_of_dvd q hqp with rfl | rfl
  · exact hq.ne_one rfl
  · have hle : q * q ≤ q := Nat.le_of_dvd hq.pos hqq
    have hq2 : 2 ≤ q := hq.two_le
    nlinarith

private lemma sum_mu_divisors {n : ℕ} (hsq : Squarefree n) :
    ∑ k ∈ n.divisors, mu k = if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    simp [Nat.divisors_one, mu_one]
  · rw [if_neg hn1]
    set p : ℕ := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    set m : ℕ := n / p
    have hm_eq : p * m = n := Nat.mul_div_cancel' hpn
    have hsq' : Squarefree (p * m) := by rwa [hm_eq]
    rcases Nat.squarefree_mul_iff.mp hsq' with ⟨hcop, _, hsqm⟩
    have hm0 : m ≠ 0 := hsqm.ne_zero
    have hn0 : n ≠ 0 := hsq.ne_zero
    have hdiv_eq : n.divisors = m.divisors ∪ m.divisors.image (fun k => p * k) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hdn, _⟩
        by_cases hpd : p ∣ d
        · right
          rcases hpd with ⟨k, rfl⟩
          rw [← hm_eq] at hdn
          have hkm : k ∣ m := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdn
          exact ⟨k, ⟨hkm, hm0⟩, rfl⟩
        · left
          refine ⟨?_, hm0⟩
          have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
          rw [← hm_eq] at hdn
          exact hcop_dp.dvd_of_dvd_mul_left hdn
      · rintro (⟨hdm, _⟩ | ⟨k, ⟨hkm, _⟩, rfl⟩)
        · exact ⟨dvd_trans hdm (by rw [← hm_eq]; exact dvd_mul_left m p), hn0⟩
        · exact ⟨by rw [← hm_eq]; exact mul_dvd_mul_left p hkm, hn0⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (fun k => p * k)) := by
      rw [Finset.disjoint_left]
      intro d hdm hdi
      rcases Finset.mem_image.mp hdi with ⟨k, _, rfl⟩
      have hpm : p ∣ m := dvd_trans (dvd_mul_right p k) (Nat.mem_divisors.mp hdm).1
      exact (hp.coprime_iff_not_dvd.mp hcop) hpm
    rw [hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.mul_left_cancel hp.pos h)]
    have hneg : ∑ k ∈ m.divisors, mu (p * k) = ∑ k ∈ m.divisors, (-mu k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
      have hk0 : k ≠ 0 := by
        intro h0
        subst h0
        exact hm0 (zero_dvd_iff.mp hkm)
      have hcop_pk : Nat.Coprime p k := (hcop.symm.coprime_dvd_left hkm).symm
      rw [mu_mul_of_coprime hp.ne_zero hk0 hcop_pk, mu_prime hp]
      ring
    rw [hneg, Finset.sum_neg_distrib, add_neg_cancel]

private lemma sum_inv_totient_divisors {d : ℕ} (hsq : Squarefree d) :
    ∑ t ∈ d.divisors, (1 : ℝ) / (t.totient : ℝ) = (d : ℝ) / (d.totient : ℝ) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hphid : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  rw [eq_div_iff hphid.ne', Finset.sum_mul]
  have hterm : ∑ t ∈ d.divisors, (1 : ℝ) / (t.totient : ℝ) * (d.totient : ℝ) =
      ∑ t ∈ d.divisors, ((d / t).totient : ℝ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htd : t ∣ d := (Nat.mem_divisors.mp ht).1
    have ht0 : 0 < t := Nat.pos_of_dvd_of_pos htd hd0
    have hphit : (0 : ℝ) < (t.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht0
    have hmul_eq : t * (d / t) = d := Nat.mul_div_cancel' htd
    have hsq' : Squarefree (t * (d / t)) := by rwa [hmul_eq]
    have hcop : Nat.Coprime t (d / t) := (Nat.squarefree_mul_iff.mp hsq').1
    have htot : d.totient = t.totient * (d / t).totient := by
      rw [← hmul_eq, Nat.totient_mul hcop]
    rw [htot, Nat.cast_mul]
    field_simp [hphit.ne']
    ring
  rw [hterm]
  have hbij : ∑ t ∈ d.divisors, ((d / t).totient : ℝ) = ∑ u ∈ d.divisors, (u.totient : ℝ) := by
    refine Finset.sum_bij (fun t _ => d / t) ?_ ?_ ?_ ?_
    · intro t ht
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp ht).1, hd0.ne'⟩
    · intro t1 ht1 t2 ht2 heq
      have h1 : t1 * (d / t1) = d := Nat.mul_div_cancel' (Nat.mem_divisors.mp ht1).1
      have h2 : t2 * (d / t2) = d := Nat.mul_div_cancel' (Nat.mem_divisors.mp ht2).1
      have hpos : 0 < d / t1 := by
        rcases Nat.eq_zero_or_pos (d / t1) with hz | hpos
        · rw [hz, mul_zero] at h1; omega
        · exact hpos
      rw [← heq] at h2
      exact Nat.mul_right_cancel hpos (h1.trans h2.symm)
    · intro u hu
      have hud : u ∣ d := (Nat.mem_divisors.mp hu).1
      have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hud hd0
      refine ⟨d / u, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hud, hd0.ne'⟩, ?_⟩
      have hmul : (d / u) * u = d := Nat.div_mul_cancel hud
      have hdu0 : 0 < d / u := by
        rcases Nat.eq_zero_or_pos (d / u) with hz | hpos
        · rw [hz, zero_mul] at hmul; omega
        · exact hpos
      have hdiv : d / (d / u) = u := by
        rw [← hmul, Nat.mul_div_cancel_left u hdu0]
      exact hdiv
    · intro _ _; rfl
  rw [hbij, ← Nat.cast_sum, Nat.sum_totient d]

private lemma totient_squarefree :
    ∀ r : ℕ, Squarefree r → (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hsq
    by_cases hr1 : r = 1
    · subst hr1
      simp [Nat.totient_one, Nat.primeFactors_one]
    · set p : ℕ := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr1
      have hpr : p ∣ r := Nat.minFac_dvd r
      set m : ℕ := r / p
      have hm_eq : p * m = r := Nat.mul_div_cancel' hpr
      have hsq' : Squarefree (p * m) := by rwa [hm_eq]
      rcases Nat.squarefree_mul_iff.mp hsq' with ⟨hcop, _, hsqm⟩
      have hm0 : m ≠ 0 := hsqm.ne_zero
      have hmlt : m < r := by
        rw [← hm_eq]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have him := ih m hmlt hsqm
      have hpf : r.primeFactors = insert p m.primeFactors := by
        rw [← hm_eq, Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
        ext q
        simp
      have hpnot : p ∉ m.primeFactors := by
        intro hmem
        exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
      rw [hpf, Finset.prod_insert hpnot, ← him, ← hm_eq, Nat.totient_mul hcop,
        Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]

private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → p ∣ m → ∃ e k : ℕ, 1 ≤ e ∧ 0 < k ∧ ¬ p ∣ k ∧ m = p ^ e * k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hpm
    rcases hpm with ⟨q, rfl⟩
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · omega
      · exact hpos
    by_cases hpq : p ∣ q
    · have hlt : q < p * q := lt_mul_of_one_lt_left hq0 hp.one_lt
      obtain ⟨e, k, he, hk, hpk, hqk⟩ := ih q hlt hq0 hpq
      refine ⟨e + 1, k, by omega, hk, hpk, ?_⟩
      rw [hqk, pow_succ']
      ring
    · exact ⟨1, q, le_rfl, hq0, hpq, by ring⟩

private lemma Icc_one_succ (z : ℕ) : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma geom_prime_sum_eq {p : ℕ} (hp : p.Prime) :
    ∀ z : ℕ, ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e =
      (1 - 1 / (p : ℝ) ^ z) / ((p : ℝ) - 1) := by
  intro z
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  induction z with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [hempty, Finset.sum_empty]
    simp
  | succ z ih =>
    have hnot : z + 1 ∉ Finset.Icc 1 z := by simp
    rw [Icc_one_succ, Finset.sum_insert hnot, ih, pow_succ]
    have hpz : (p : ℝ) ^ z ≠ 0 := pow_ne_zero z hp0
    field_simp [hp0, hp1, hpz]
    ring

private lemma geom_prime_sum_le {p : ℕ} (hp : p.Prime) (z : ℕ) :
    ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e ≤ 1 / ((p : ℝ) - 1) := by
  rw [geom_prime_sum_eq hp z]
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpow : (0 : ℝ) ≤ 1 / (p : ℝ) ^ z := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hp1.le

private lemma primeFactors_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ e).primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hqp, _⟩
    have hqd : q ∣ p := hq.dvd_of_dvd_pow hqp
    rcases hp.eq_one_or_self_of_dvd q hqd with rfl | rfl
    · exact absurd rfl hq.ne_one
    · rfl
  · rintro rfl
    exact ⟨hp, dvd_pow_self p (by omega : e ≠ 0), pow_ne_zero e hp.ne_zero⟩

private lemma primeFactors_prod_props (P : Finset ℕ) :
    (∀ p ∈ P, p.Prime) →
      Squarefree (∏ p ∈ P, p) ∧ (∏ p ∈ P, p).primeFactors = P := by
  induction P using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨squarefree_one, by simp [Nat.primeFactors_one]⟩
  | @insert p P hpnot ih =>
    intro hP
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨hsqP, hpfP⟩ := ih hP'
    set q : ℕ := ∏ r ∈ P, r
    have hq0 : q ≠ 0 := hsqP.ne_zero
    have hndvd : ¬ p ∣ q := by
      intro hdiv
      have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hq0⟩
      rw [hpfP] at hmem
      exact hpnot hmem
    have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hndvd
    rw [Finset.prod_insert hpnot]
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, prime_squarefree hp, hsqP⟩, ?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero hq0, hp.primeFactors, hpfP]
    ext r
    simp

private lemma sum_same_primeFactors_le (z : ℕ) (P : Finset ℕ) :
    (∀ p ∈ P, p.Prime) →
      ∑ m ∈ (Finset.Icc 1 z).filter (fun m => m.primeFactors = P), (1 : ℝ) / (m : ℝ) ≤
        1 / ∏ p ∈ P, ((p : ℝ) - 1) := by
  induction P using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, div_one]
    have hsub : (Finset.Icc 1 z).filter (fun m => m.primeFactors = ∅) ⊆ {1} := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_singleton]
      rcases Nat.primeFactors_eq_empty.mp hm.2 with rfl | rfl
      · omega
      · rfl
    calc ∑ m ∈ (Finset.Icc 1 z).filter (fun m => m.primeFactors = ∅), (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p P hpnot ih =>
    intro hP
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hih := ih hP'
    set S_P := (Finset.Icc 1 z).filter (fun k => k.primeFactors = P)
    set S_pP := (Finset.Icc 1 z).filter (fun m => m.primeFactors = insert p P)
    have hsub : S_pP ⊆ (Finset.Icc 1 z).biUnion (fun e => S_P.image (fun k => p ^ e * k)) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hpm : p ∣ m := by
        have hmem : p ∈ m.primeFactors := by rw [hm.2]; exact Finset.mem_insert_self p P
        exact (Nat.mem_primeFactors.mp hmem).2.1
      obtain ⟨e, k, he, hk, hpk, hmek⟩ := exists_prime_pow_mul_not_dvd hp m (by omega) hpm
      have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      have he_le : e ≤ z := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h3 : p ^ e ≤ p ^ e * k := Nat.le_mul_of_pos_right (p ^ e) hk
        omega
      have hk_le : k ≤ z := by
        have h1 : k ≤ p ^ e * k := Nat.le_mul_of_pos_left k hpe_pos
        omega
      have hkpf : k.primeFactors = P := by
        have hm_pf : m.primeFactors = insert p k.primeFactors := by
          rw [hmek, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hk.ne',
            primeFactors_prime_pow hp he]
          ext q
          simp
        have hpnotk : p ∉ k.primeFactors := fun h => hpk (Nat.mem_primeFactors.mp h).2.1
        ext q
        constructor
        · intro hq
          have hq1 : q ∈ insert p P := by
            rw [← hm.2, hm_pf]
            exact Finset.mem_insert_of_mem hq
          rcases Finset.mem_insert.mp hq1 with rfl | hqP
          · exact absurd hq hpnotk
          · exact hqP
        · intro hq
          have hq1 : q ∈ insert p k.primeFactors := by
            rw [← hm_pf, hm.2]
            exact Finset.mem_insert_of_mem hq
          rcases Finset.mem_insert.mp hq1 with rfl | hqk
          · exact absurd hq hpnot
          · exact hqk
      rw [Finset.mem_biUnion]
      refine ⟨e, Finset.mem_Icc.mpr ⟨he, he_le⟩, Finset.mem_image.mpr ?_⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hk_le⟩, hkpf⟩, hmek.symm⟩
    have hdisj : (Finset.Icc 1 z : Set ℕ).PairwiseDisjoint
        (fun e => S_P.image (fun k => p ^ e * k)) := by
      intro e1 _ e2 _ hne
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rcases Finset.mem_image.mp hm1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp hm2 with ⟨k2, hk2, heq⟩
      have hpk1 : ¬ p ∣ k1 := by
        intro hd
        have hk1_mem := Finset.mem_filter.mp hk1
        have hk1_0 : k1 ≠ 0 := by have := (Finset.mem_Icc.mp hk1_mem.1).1; omega
        have : p ∈ k1.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hk1_0⟩
        rw [hk1_mem.2] at this
        exact hpnot this
      have hpk2 : ¬ p ∣ k2 := by
        intro hd
        have hk2_mem := Finset.mem_filter.mp hk2
        have hk2_0 : k2 ≠ 0 := by have := (Finset.mem_Icc.mp hk2_mem.1).1; omega
        have : p ∈ k2.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hk2_0⟩
        rw [hk2_mem.2] at this
        exact hpnot this
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he2 : e2 = e1 + (e2 - e1) := by omega
        rw [he2, pow_add, mul_assoc] at heq
        have hc := Nat.mul_left_cancel (pow_pos hp.pos e1) heq
        have hpd : p ∣ p ^ (e2 - e1) := dvd_pow_self p (by omega : e2 - e1 ≠ 0)
        exact hpk1 (hc ▸ dvd_mul_of_dvd_left hpd k2)
      · have he1 : e1 = e2 + (e1 - e2) := by omega
        rw [he1, pow_add, mul_assoc] at heq
        have hc := Nat.mul_left_cancel (pow_pos hp.pos e2) heq.symm
        have hpd : p ∣ p ^ (e1 - e2) := dvd_pow_self p (by omega : e1 - e2 ≠ 0)
        exact hpk2 (hc ▸ dvd_mul_of_dvd_left hpd k1)
    have himg : ∀ e ∈ Finset.Icc 1 z,
        ∑ m ∈ S_P.image (fun k => p ^ e * k), (1 : ℝ) / (m : ℝ) =
          ∑ k ∈ S_P, (1 : ℝ) / (p : ℝ) ^ e * ((1 : ℝ) / (k : ℝ)) := by
      intro e _
      rw [Finset.sum_image (fun k1 _ k2 _ h => Nat.mul_left_cancel (pow_pos hp.pos e) h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_mul, Nat.cast_pow]
      ring
    have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    calc ∑ m ∈ S_pP, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ (Finset.Icc 1 z).biUnion (fun e => S_P.image (fun k => p ^ e * k)),
            (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ e ∈ Finset.Icc 1 z, ∑ m ∈ S_P.image (fun k => p ^ e * k), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_biUnion hdisj
      _ = ∑ e ∈ Finset.Icc 1 z, ∑ k ∈ S_P, (1 : ℝ) / (p : ℝ) ^ e * ((1 : ℝ) / (k : ℝ)) :=
          Finset.sum_congr rfl himg
      _ = (∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e) *
            (∑ k ∈ S_P, (1 : ℝ) / (k : ℝ)) :=
          (Finset.sum_mul_sum _ _ _ _).symm
      _ ≤ (1 / ((p : ℝ) - 1)) * (1 / ∏ q ∈ P, ((q : ℝ) - 1)) :=
          mul_le_mul (geom_prime_sum_le hp z) hih
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 1 / ∏ q ∈ insert p P, ((q : ℝ) - 1) := by
          rw [Finset.prod_insert hpnot]
          ring

private lemma harmonic_le_sum_inv_totient (z : ℕ) :
    ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∑ r ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (r.totient : ℝ) := by
  set D := (Finset.Icc 1 z).filter Squarefree
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  have hrad_mem : ∀ m ∈ Finset.Icc 1 z, rad m ∈ D := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hP : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
    have hprops := primeFactors_prod_props m.primeFactors hP
    have hdvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
    have hpos : 1 ≤ rad m := Nat.pos_of_ne_zero hprops.1.ne_zero
    have hle : rad m ≤ z := (Nat.le_of_dvd (by omega) hdvd).trans hm.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hprops.1⟩
  rw [sum_partition (Finset.Icc 1 z) D rad (fun m => (1 : ℝ) / (m : ℝ)) hrad_mem]
  refine Finset.sum_le_sum fun r hr => ?_
  have hsqr : Squarefree r := (Finset.mem_filter.mp hr).2
  have hP : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hsub : (Finset.Icc 1 z).filter (fun m => rad m = r) ⊆
      (Finset.Icc 1 z).filter (fun m => m.primeFactors = r.primeFactors) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    have hPm : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
    have hpf := (primeFactors_prod_props m.primeFactors hPm).2
    rw [← hpf, hm.2]
  calc ∑ m ∈ (Finset.Icc 1 z).filter (fun m => rad m = r), (1 : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ (Finset.Icc 1 z).filter (fun m => m.primeFactors = r.primeFactors),
          (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) :=
        sum_same_primeFactors_le z r.primeFactors hP
    _ = 1 / (r.totient : ℝ) := by rw [totient_squarefree r hsqr]

private lemma log_le_harmonic :
    ∀ z : ℕ, Real.log ((z : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) := by
  intro z
  induction z with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [hempty, Finset.sum_empty]
    simp
  | succ z ih =>
    have hnot : z + 1 ∉ Finset.Icc 1 z := by simp
    rw [Icc_one_succ, Finset.sum_insert hnot]
    have hz1 : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    have hz2 : (0 : ℝ) < (z : ℝ) + 2 := by positivity
    have hstep : Real.log ((z : ℝ) + 2) - Real.log ((z : ℝ) + 1) ≤ 1 / ((z : ℝ) + 1) := by
      rw [← Real.log_div hz2.ne' hz1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hz2 hz1)
      have heq : ((z : ℝ) + 2) / ((z : ℝ) + 1) - 1 = 1 / ((z : ℝ) + 1) := by
        field_simp [hz1.ne']
        ring
      linarith
    push_cast
    linarith

private lemma selberg_rough_bound (L M z : ℕ) (hz : 1 ≤ z) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.Ioc L (L + M))
    (hS_rough : ∀ a ∈ S, ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ a) :
    (S.card : ℝ) ≤ (M : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 := by
  classical
  set I := Finset.Ioc L (L + M)
  set D := (Finset.Icc 1 z).filter Squarefree
  have h1D : 1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  set G : ℝ := ∑ r ∈ D, (1 : ℝ) / (r.totient : ℝ) with hG_def
  have hlog_pos : 0 < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hG_ge_log : Real.log ((z : ℝ) + 1) ≤ G :=
    (log_le_harmonic z).trans (harmonic_le_sum_inv_totient z)
  have hG_pos : 0 < G := lt_of_lt_of_le hlog_pos hG_ge_log
  let y : ℕ → ℝ := fun r => mu r / (G * (r.totient : ℝ))
  let lam : ℕ → ℝ := fun d => (d : ℝ) * ∑ m ∈ D.filter (fun m => d ∣ m), mu (m / d) * y m
  have hlam1 : lam 1 = 1 := by
    have hf1 : D.filter (fun m => 1 ∣ m) = D := by
      ext m
      simp
    simp only [lam, hf1, Nat.cast_one, one_mul, Nat.div_one, y]
    have hterm : ∑ m ∈ D, mu m * (mu m / (G * (m.totient : ℝ))) =
        (∑ m ∈ D, (1 : ℝ) / (m.totient : ℝ)) / G := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmsq : mu m * mu m = 1 := mu_sq m
      calc mu m * (mu m / (G * (m.totient : ℝ)))
          = (mu m * mu m) / (G * (m.totient : ℝ)) := by ring
        _ = 1 / (G * (m.totient : ℝ)) := by rw [hmsq]
        _ = 1 / (m.totient : ℝ) / G := by ring
    rw [hterm, ← hG_def]
    exact div_self hG_pos.ne'
  have hdiag : ∀ r ∈ D, ∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ) = y r := by
    intro r hr
    have hsum1 : ∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ) =
        ∑ d ∈ D, ∑ m ∈ D, if r ∣ d ∧ d ∣ m then mu (m / d) * y m else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        exact_mod_cast (by omega : d ≠ 0)
      by_cases hrd : r ∣ d
      · rw [if_pos hrd]
        have hdiv : lam d / (d : ℝ) = ∑ m ∈ D.filter (fun m => d ∣ m), mu (m / d) * y m := by
          simp only [lam]
          exact mul_div_cancel_left₀ _ hd0
        rw [hdiv, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hdm : d ∣ m
        · rw [if_pos hdm, if_pos ⟨hrd, hdm⟩]
        · rw [if_neg hdm, if_neg (fun h => hdm h.2)]
      · rw [if_neg hrd]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [if_neg (fun h => hrd h.1)]
    rw [hsum1, Finset.sum_comm]
    have hinner : ∀ m ∈ D,
        (∑ d ∈ D, if r ∣ d ∧ d ∣ m then mu (m / d) * y m else 0) =
          if m = r then y r else 0 := by
      intro m hm
      have hm_mem := Finset.mem_filter.mp hm
      have hsqm : Squarefree m := hm_mem.2
      have hm_le : m ≤ z := (Finset.mem_Icc.mp hm_mem.1).2
      have hm0 : 0 < m := Nat.pos_of_ne_zero hsqm.ne_zero
      by_cases hrm : r ∣ m
      · set q : ℕ := m / r
        have hq_eq : r * q = m := Nat.mul_div_cancel' hrm
        have hsqq : Squarefree q := hsqm.squarefree_of_dvd (by rw [← hq_eq]; exact dvd_mul_left q r)
        have hq0 : q ≠ 0 := hsqq.ne_zero
        have hr0 : 0 < r := Nat.pos_of_ne_zero (Finset.mem_filter.mp hr).2.ne_zero
        have hfilt_eq :
            (∑ d ∈ D, if r ∣ d ∧ d ∣ m then mu (m / d) * y m else 0) =
              (∑ d ∈ D.filter (fun d => r ∣ d ∧ d ∣ m), mu (m / d)) * y m := by
          rw [← Finset.sum_filter, Finset.sum_mul]
        rw [hfilt_eq]
        have hbij : ∑ d ∈ D.filter (fun d => r ∣ d ∧ d ∣ m), mu (m / d) =
            ∑ k ∈ q.divisors, mu k := by
          refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
          · intro d hd
            have hd_f := (Finset.mem_filter.mp hd).2
            rcases hd_f.1 with ⟨t, rfl⟩
            rcases hd_f.2 with ⟨k, hk⟩
            have hmd : m / (r * t) = k := by
              have hrt0 : 0 < r * t := by
                rcases Nat.eq_zero_or_pos (r * t) with hz0 | hpos
                · rw [hz0, zero_mul] at hk; omega
                · exact hpos
              rw [hk, Nat.mul_div_cancel_left k hrt0]
            rw [hmd]
            have hkq : k ∣ q := by
              have hmul : r * (t * k) = r * q := by rw [hq_eq, hk]; ring
              exact ⟨t, (Nat.mul_left_cancel hr0 hmul).symm.trans (Nat.mul_comm t k)⟩
            exact Nat.mem_divisors.mpr ⟨hkq, hq0⟩
          · intro d1 hd1 d2 hd2 heq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd1).2.2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd2).2.2
            have hpos : 0 < m / d1 := by
              rcases Nat.eq_zero_or_pos (m / d1) with hz0 | hpos
              · rw [hz0, mul_zero] at h1; omega
              · exact hpos
            rw [← heq] at h2
            exact Nat.mul_right_cancel hpos (h1.trans h2.symm)
          · intro k hk
            have hkq : k ∣ q := (Nat.mem_divisors.mp hk).1
            have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkq (Nat.pos_of_ne_zero hq0)
            set d : ℕ := r * (q / k)
            have hdm_eq : d * k = m := by
              calc d * k = r * (q / k * k) := by ring
                _ = r * q := by rw [Nat.div_mul_cancel hkq]
                _ = m := hq_eq
            have hdm : d ∣ m := ⟨k, hdm_eq.symm⟩
            have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm0
            have hd_in_D : d ∈ D :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, (Nat.le_of_dvd hm0 hdm).trans hm_le⟩,
                hsqm.squarefree_of_dvd hdm⟩
            refine ⟨d, Finset.mem_filter.mpr ⟨hd_in_D, ⟨dvd_mul_right r (q / k), hdm⟩⟩, ?_⟩
            rw [← hdm_eq, Nat.mul_div_cancel_left k hd0]
          · intro _ _; rfl
        rw [hbij, sum_mu_divisors hsqq]
        by_cases hmr : m = r
        · subst hmr
          have hq1 : q = 1 := Nat.div_self hr0
          rw [if_pos hq1, if_pos rfl, one_mul]
        · have hqne1 : q ≠ 1 := by
            intro hq1
            rw [hq1, mul_one] at hq_eq
            exact hmr hq_eq.symm
          rw [if_neg hqne1, if_neg hmr, zero_mul]
      · have hne : m ≠ r := fun h => hrm (h ▸ dvd_rfl)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [if_neg (fun h => hrm (dvd_trans h.1 h.2))]
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single r]
    · simp
    · intro m _ hm; exact if_neg hm
    · intro hnot; exact absurd hr hnot
  have hmain : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) = 1 / G := by
    have hstep1 : ∀ d1 ∈ D, ∀ d2 ∈ D,
        lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) =
          ∑ r ∈ D, if r ∣ d1 ∧ r ∣ d2 then
            (r.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))
          else 0 := by
      intro d1 hd1 d2 hd2
      have hsq1 : Squarefree d1 := (Finset.mem_filter.mp hd1).2
      have hsq2 : Squarefree d2 := (Finset.mem_filter.mp hd2).2
      have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero hsq1.ne_zero
      have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero hsq2.ne_zero
      have hd1_le : d1 ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
      have hlcm_pos : 0 < Nat.lcm d1 d2 := Nat.lcm_pos hd1_pos hd2_pos
      have hgcd_pos : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 hd1_pos
      have hprod : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d1 d2
      have hlcm_inv : lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) =
          (Nat.gcd d1 d2 : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) := by
        have hd1R : (d1 : ℝ) ≠ 0 := by exact_mod_cast hd1_pos.ne'
        have hd2R : (d2 : ℝ) ≠ 0 := by exact_mod_cast hd2_pos.ne'
        have hlcmR : (Nat.lcm d1 d2 : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
        have hinv : (1 : ℝ) / (Nat.lcm d1 d2 : ℝ) =
            (Nat.gcd d1 d2 : ℝ) / ((d1 : ℝ) * (d2 : ℝ)) := by
          rw [div_eq_div_iff hlcmR (mul_ne_zero hd1R hd2R)]
          linarith [hprod]
        calc lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ)
            = lam d1 * lam d2 * (1 / (Nat.lcm d1 d2 : ℝ)) := by ring
          _ = lam d1 * lam d2 * ((Nat.gcd d1 d2 : ℝ) / ((d1 : ℝ) * (d2 : ℝ))) := by rw [hinv]
          _ = (Nat.gcd d1 d2 : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) := by ring
      rw [hlcm_inv]
      have hgcd_div : (Nat.gcd d1 d2).divisors = D.filter (fun r => r ∣ d1 ∧ r ∣ d2) := by
        ext r
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hr1, hr2⟩, _⟩
          have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr1 hd1_pos
          exact ⟨⟨⟨hr0, (Nat.le_of_dvd hd1_pos hr1).trans hd1_le⟩,
            hsq1.squarefree_of_dvd hr1⟩, ⟨hr1, hr2⟩⟩
        · rintro ⟨_, ⟨hr1, hr2⟩⟩
          exact ⟨⟨hr1, hr2⟩, hgcd_pos.ne'⟩
      have hsum_gcd : (Nat.gcd d1 d2 : ℝ) =
          ∑ r ∈ D.filter (fun r => r ∣ d1 ∧ r ∣ d2), (r.totient : ℝ) := by
        rw [← hgcd_div, ← Nat.cast_sum, Nat.sum_totient]
      rw [hsum_gcd, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    have hstep2 : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) =
        ∑ r ∈ D, (r.totient : ℝ) * (y r * y r) := by
      calc ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ)
          = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ r ∈ D,
              if r ∣ d1 ∧ r ∣ d2 then
                (r.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))
              else 0 :=
            Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => hstep1 d1 hd1 d2 hd2
        _ = ∑ d1 ∈ D, ∑ r ∈ D, ∑ d2 ∈ D,
              if r ∣ d1 ∧ r ∣ d2 then
                (r.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))
              else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D,
              if r ∣ d1 ∧ r ∣ d2 then
                (r.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))
              else 0 :=
            Finset.sum_comm
        _ = ∑ r ∈ D, (r.totient : ℝ) *
              ((∑ d1 ∈ D.filter (fun d => r ∣ d), lam d1 / (d1 : ℝ)) *
               (∑ d2 ∈ D.filter (fun d => r ∣ d), lam d2 / (d2 : ℝ))) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d1 _ => ?_
            by_cases hr1 : r ∣ d1
            · rw [if_pos hr1, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d2 _ => ?_
              by_cases hr2 : r ∣ d2
              · rw [if_pos hr2, if_pos ⟨hr1, hr2⟩]; ring
              · rw [if_neg hr2, if_neg (fun h => hr2 h.2)]
            · rw [if_neg hr1]
              refine Finset.sum_eq_zero fun d2 _ => ?_
              rw [if_neg (fun h => hr1 h.1)]
        _ = ∑ r ∈ D, (r.totient : ℝ) * (y r * y r) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [hdiag r hr]
    rw [hstep2]
    have hstep3 : ∑ r ∈ D, (r.totient : ℝ) * (y r * y r) =
        (∑ r ∈ D, (1 : ℝ) / (r.totient : ℝ)) / (G * G) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : 0 < r := Nat.pos_of_ne_zero (Finset.mem_filter.mp hr).2.ne_zero
      have hphiR : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr0).ne'
      simp only [y]
      have hnum : (r.totient : ℝ) * (mu r / (G * (r.totient : ℝ)) * (mu r / (G * (r.totient : ℝ)))) =
          (r.totient : ℝ) * (mu r * mu r) / ((G * (r.totient : ℝ)) * (G * (r.totient : ℝ))) := by ring
      rw [hnum, mu_sq r]
      field_simp [hG_pos.ne', hphiR]
      ring
    rw [hstep3, ← hG_def]
    field_simp [hG_pos.ne']
    ring
  have hlam_bound : ∀ d ∈ D, |lam d| ≤ 1 := by
    intro d hd
    have hsqd : Squarefree d := (Finset.mem_filter.mp hd).2
    have hd0 : 0 < d := Nat.pos_of_ne_zero hsqd.ne_zero
    have hphid_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
    set Kd := (Finset.Icc 1 (z / d)).filter (fun k => Squarefree k ∧ Nat.Coprime d k)
    have hsum_eq : ∑ m ∈ D.filter (fun m => d ∣ m), mu (m / d) * y m =
        (mu d / (G * (d.totient : ℝ))) * ∑ k ∈ Kd, (1 : ℝ) / (k.totient : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm
        have hm_f := Finset.mem_filter.mp hm
        have hm_D := Finset.mem_filter.mp hm_f.1
        have hm_le : m ≤ z := (Finset.mem_Icc.mp hm_D.1).2
        have hdm : d ∣ m := hm_f.2
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have hsq' : Squarefree (d * (m / d)) := by rwa [hmul]
        rcases Nat.squarefree_mul_iff.mp hsq' with ⟨hcop, _, hsqk⟩
        have hk0 : 1 ≤ m / d := Nat.pos_of_ne_zero hsqk.ne_zero
        have hk_le : m / d ≤ z / d := Nat.div_le_div_right hm_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, hk_le⟩, ⟨hsqk, hcop⟩⟩
      · intro m1 hm1 m2 hm2 heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm1).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm2).2
        rw [← h1, ← h2, heq]
      · intro k hk
        have hk_f := Finset.mem_filter.mp hk
        have hk_I := Finset.mem_Icc.mp hk_f.1
        have hsqk : Squarefree k := hk_f.2.1
        have hcop : Nat.Coprime d k := hk_f.2.2
        have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd0 hk_I.1
        have hdk_le : d * k ≤ z :=
          (Nat.mul_le_mul_left d hk_I.2).trans (Nat.mul_div_le z d)
        have hsq_dk : Squarefree (d * k) := Nat.squarefree_mul_iff.mpr ⟨hcop, hsqd, hsqk⟩
        refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hdk_pos, hdk_le⟩, hsq_dk⟩, dvd_mul_right d k⟩, ?_⟩
        exact Nat.mul_div_cancel_left k hd0
      · intro m hm
        have hdm : d ∣ m := (Finset.mem_filter.mp hm).2
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have hsqm : Squarefree m := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hsq' : Squarefree (d * (m / d)) := by rwa [hmul]
        rcases Nat.squarefree_mul_iff.mp hsq' with ⟨hcop, _, hsqk⟩
        have hk0 : m / d ≠ 0 := hsqk.ne_zero
        simp only [y]
        have hmu_m : mu m = mu d * mu (m / d) := by
          rw [← hmul, mu_mul_of_coprime hd0.ne' hk0 hcop]
        have htot_m : m.totient = d.totient * (m / d).totient := by
          rw [← hmul, Nat.totient_mul hcop]
        rw [hmu_m, htot_m, Nat.cast_mul]
        calc mu (m / d) * (mu d * mu (m / d) / (G * ((d.totient : ℝ) * ((m / d).totient : ℝ))))
            = (mu (m / d) * mu (m / d)) * mu d /
                (G * ((d.totient : ℝ) * ((m / d).totient : ℝ))) := by ring
          _ = 1 * mu d / (G * ((d.totient : ℝ) * ((m / d).totient : ℝ))) := by rw [mu_sq (m / d)]
          _ = mu d / (G * (d.totient : ℝ)) * (1 / ((m / d).totient : ℝ)) := by ring
    have hlam_eq : lam d = (mu d / G) * (((d : ℝ) / (d.totient : ℝ)) *
        ∑ k ∈ Kd, (1 : ℝ) / (k.totient : ℝ)) := by
      simp only [lam, hsum_eq]
      ring
    rw [hlam_eq, abs_mul, abs_div, abs_mu, abs_of_pos hG_pos]
    have hnonneg : 0 ≤ ((d : ℝ) / (d.totient : ℝ)) * ∑ k ∈ Kd, (1 : ℝ) / (k.totient : ℝ) := by
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    rw [abs_of_nonneg hnonneg, ← sum_inv_totient_divisors hsqd, Finset.sum_mul_sum]
    have hdouble : ∑ t ∈ d.divisors, ∑ k ∈ Kd,
        (1 : ℝ) / (t.totient : ℝ) * ((1 : ℝ) / (k.totient : ℝ)) =
        ∑ t ∈ d.divisors, ∑ k ∈ Kd, (1 : ℝ) / ((t * k).totient : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun k hk => ?_
      have htd : t ∣ d := (Nat.mem_divisors.mp ht).1
      have hcop_dk : Nat.Coprime d k := (Finset.mem_filter.mp hk).2.2
      have hcop_tk : Nat.Coprime t k := hcop_dk.coprime_dvd_left htd
      rw [Nat.totient_mul hcop_tk, Nat.cast_mul]
      ring
    rw [hdouble]
    have hle_G : ∑ t ∈ d.divisors, ∑ k ∈ Kd, (1 : ℝ) / ((t * k).totient : ℝ) ≤ G := by
      refine sum_double_le_of_inj d.divisors Kd D (fun t k => t * k)
        (fun r => (1 : ℝ) / (r.totient : ℝ)) (fun _ _ => by positivity) ?_ ?_
      · intro t ht k hk
        have htd : t ∣ d := (Nat.mem_divisors.mp ht).1
        have ht0 : 0 < t := Nat.pos_of_dvd_of_pos htd hd0
        have ht_le : t ≤ d := Nat.le_of_dvd hd0 htd
        have hk_f := Finset.mem_filter.mp hk
        have hk_I := Finset.mem_Icc.mp hk_f.1
        have hcop_tk : Nat.Coprime t k := hk_f.2.2.coprime_dvd_left htd
        have hsq_tk : Squarefree (t * k) :=
          Nat.squarefree_mul_iff.mpr ⟨hcop_tk, hsqd.squarefree_of_dvd htd, hk_f.2.1⟩
        have htk_le : t * k ≤ z :=
          (Nat.mul_le_mul ht_le hk_I.2).trans (Nat.mul_div_le z d)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ht0 hk_I.1, htk_le⟩, hsq_tk⟩
      · intro t1 ht1 k1 hk1 t2 ht2 k2 hk2 heq
        have ht1d : t1 ∣ d := (Nat.mem_divisors.mp ht1).1
        have ht2d : t2 ∣ d := (Nat.mem_divisors.mp ht2).1
        have hcop1 : Nat.Coprime k1 d := (Finset.mem_filter.mp hk1).2.2.symm
        have hcop2 : Nat.Coprime k2 d := (Finset.mem_filter.mp hk2).2.2.symm
        have hg1 : Nat.gcd (t1 * k1) d = t1 := by
          rw [hcop1.gcd_mul_right_cancel t1, Nat.gcd_eq_left ht1d]
        have hg2 : Nat.gcd (t2 * k2) d = t2 := by
          rw [hcop2.gcd_mul_right_cancel t2, Nat.gcd_eq_left ht2d]
        have ht_eq : t1 = t2 := by rw [← hg1, heq, hg2]
        refine ⟨ht_eq, ?_⟩
        rw [ht_eq] at heq
        exact Nat.mul_left_cancel (Nat.pos_of_dvd_of_pos ht2d hd0) heq
    calc 1 / G * ∑ t ∈ d.divisors, ∑ k ∈ Kd, (1 : ℝ) / ((t * k).totient : ℝ)
        ≤ 1 / G * G := mul_le_mul_of_nonneg_left hle_G (by positivity)
      _ = 1 := one_div_mul_cancel hG_pos.ne'
  have hS_one : ∀ a ∈ S, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2 = 1 := by
    intro a ha
    have hf : D.filter (fun d => d ∣ a) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hdD, hda⟩
        by_contra hd1
        have hd_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1
        have hp : d.minFac.Prime := Nat.minFac_prime hd1
        have hpd : d.minFac ∣ d := Nat.minFac_dvd d
        have hple : d.minFac ≤ z := (Nat.minFac_le (by omega)).trans hd_I.2
        exact hS_rough a ha d.minFac hp hple (dvd_trans hpd hda)
      · rintro rfl
        exact ⟨h1D, one_dvd a⟩
    rw [hf, Finset.sum_singleton, hlam1, one_pow]
  have hquad : (S.card : ℝ) ≤ ∑ a ∈ I, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2 := by
    calc (S.card : ℝ) = ∑ _a ∈ S, (1 : ℝ) := by simp
      _ = ∑ a ∈ S, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2 :=
          Finset.sum_congr rfl fun a ha => (hS_one a ha).symm
      _ ≤ ∑ a ∈ I, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ a ∈ I, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2 =
      ∑ d1 ∈ D, ∑ d2 ∈ D,
        lam d1 * lam d2 * (((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) := by
    have h1 : ∀ a ∈ I, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D, if Nat.lcm d1 d2 ∣ a then lam d1 * lam d2 else 0 := by
      intro a _
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      by_cases h1a : d1 ∣ a
      · rw [if_pos h1a, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d2 _ => ?_
        by_cases h2a : d2 ∣ a
        · rw [if_pos h2a, if_pos (Nat.lcm_dvd_iff.mpr ⟨h1a, h2a⟩)]
        · rw [if_neg h2a, if_neg (fun h => h2a (Nat.lcm_dvd_iff.mp h).2)]
      · rw [if_neg h1a]
        symm
        refine Finset.sum_eq_zero fun d2 _ => ?_
        rw [if_neg (fun h => h1a (Nat.lcm_dvd_iff.mp h).1)]
    calc ∑ a ∈ I, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
        = ∑ a ∈ I, ∑ d1 ∈ D, ∑ d2 ∈ D,
            if Nat.lcm d1 d2 ∣ a then lam d1 * lam d2 else 0 :=
          Finset.sum_congr rfl h1
      _ = ∑ d1 ∈ D, ∑ a ∈ I, ∑ d2 ∈ D,
            if Nat.lcm d1 d2 ∣ a then lam d1 * lam d2 else 0 := Finset.sum_comm
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ a ∈ I,
            if Nat.lcm d1 d2 ∣ a then lam d1 * lam d2 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
            lam d1 * lam d2 * (((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit : ∑ d1 ∈ D, ∑ d2 ∈ D,
      lam d1 * lam d2 * (((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) =
      (M : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ)) +
      ∑ d1 ∈ D, ∑ d2 ∈ D,
        lam d1 * lam d2 *
          ((((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) -
            (M : ℝ) / (Nat.lcm d1 d2 : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    ring
  have herr : ∑ d1 ∈ D, ∑ d2 ∈ D,
      lam d1 * lam d2 *
        ((((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) -
          (M : ℝ) / (Nat.lcm d1 d2 : ℝ)) ≤ (z : ℝ) ^ 2 := by
    have hterm : ∑ d1 ∈ D, ∑ d2 ∈ D,
        lam d1 * lam d2 *
          ((((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) -
            (M : ℝ) / (Nat.lcm d1 d2 : ℝ)) ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => ?_
      have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hd1).2.ne_zero
      have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hd2).2.ne_zero
      have hlcm_pos : 0 < Nat.lcm d1 d2 := Nat.lcm_pos hd1_pos hd2_pos
      have hrem := div_count_Ioc L M (Nat.lcm d1 d2) hlcm_pos
      have hl1 := hlam_bound d1 hd1
      have hl2 := hlam_bound d2 hd2
      calc lam d1 * lam d2 *
            ((((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) -
              (M : ℝ) / (Nat.lcm d1 d2 : ℝ))
          ≤ |lam d1 * lam d2 *
              ((((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) -
                (M : ℝ) / (Nat.lcm d1 d2 : ℝ))| := le_abs_self _
        _ = |lam d1| * |lam d2| *
              |(((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) -
                (M : ℝ) / (Nat.lcm d1 d2 : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * 1 := by
            have h12 : |lam d1| * |lam d2| ≤ 1 * 1 :=
              mul_le_mul hl1 hl2 (abs_nonneg _) zero_le_one
            exact mul_le_mul h12 hrem (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hDcard : (D.card : ℝ) ≤ (z : ℝ) := by
      have hc : D.card ≤ (Finset.Icc 1 z).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hc
      have hc2 : D.card ≤ z := by omega
      exact_mod_cast hc2
    calc ∑ d1 ∈ D, ∑ d2 ∈ D,
          lam d1 * lam d2 *
            ((((I.filter (fun a => Nat.lcm d1 d2 ∣ a)).card : ℝ)) -
              (M : ℝ) / (Nat.lcm d1 d2 : ℝ))
        ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (1 : ℝ) := hterm
      _ = (D.card : ℝ) ^ 2 := by simp [sq]
      _ ≤ (z : ℝ) ^ 2 := by
          have hD0 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
          nlinarith [hDcard, hD0]
  have hmain_le : (M : ℝ) * (1 / G) ≤ (M : ℝ) / Real.log ((z : ℝ) + 1) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hlog_pos hG_ge_log
  rw [hmain] at hsplit
  linarith [hquad, hexpand, hsplit, herr, hmain_le]

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by
    have h := Real.exp_one_lt_d9
    linarith
  have h1 : Real.log (Real.exp 1) < Real.log ((2 : ℝ) ^ 2) :=
    Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at h1
  norm_num at h1
  linarith

end OMA.E1210H2

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R3.H2 := by
  refine ⟨40, fun n A hA _hcop => ?_⟩
  classical
  by_cases hAe : A = ∅
  · subst hAe
    simp
  have hAn : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
  obtain ⟨a0, ha0⟩ := hAn
  have hn_pos : 0 < n := by
    rcases hA a0 ha0 with ⟨ha01, ha0n, _, _, _⟩
    omega
  set K : ℕ := Nat.log 2 n
  have h2K_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  let idx : ℕ → ℕ := fun a => Nat.log 2 (n - a)
  have hidx_mem : ∀ a ∈ A, idx a ∈ Finset.Icc (K / 2) K := by
    intro a ha
    rcases hA a ha with ⟨ha1, han, hsqn, _, _⟩
    have hma_pos : 0 < n - a := by omega
    have hlow : 2 ^ idx a ≤ n - a := Nat.pow_log_le_self 2 hma_pos.ne'
    have hhigh : n - a < 2 ^ (idx a + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - a)
    have hleK : idx a ≤ K := by
      have hpow : 2 ^ idx a < 2 ^ (K + 1) := lt_of_le_of_lt hlow (lt_trans (by omega : n - a < n) hn_lt)
      have hlt : idx a < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
      omega
    have hgeK2 : K / 2 ≤ idx a := by
      have hsq : n < (2 ^ (idx a + 1)) ^ 2 :=
        lt_trans hsqn (Nat.pow_lt_pow_left hhigh (by decide : 2 ≠ 0))
      have hpow : 2 ^ K < 2 ^ (2 * idx a + 2) := by
        calc 2 ^ K ≤ n := h2K_le
          _ < (2 ^ (idx a + 1)) ^ 2 := hsq
          _ = 2 ^ (2 * idx a + 2) := by rw [← pow_mul]; congr 1; omega
      have hlt : K < 2 * idx a + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
      omega
    exact Finset.mem_Icc.mpr ⟨hgeK2, hleK⟩
  rw [OMA.E1210H2.sum_partition A (Finset.Icc (K / 2) K) idx (fun a => 1 / ((n : ℝ) - a)) hidx_mem]
  have hblock_le : ∀ k ∈ Finset.Icc (K / 2) K,
      ∑ a ∈ A.filter (fun a => idx a = k), 1 / ((n : ℝ) - a) ≤
        (((A.filter (fun a => idx a = k)).card : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
    intro k _
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    calc ∑ a ∈ A.filter (fun a => idx a = k), 1 / ((n : ℝ) - a)
        ≤ ∑ _a ∈ A.filter (fun a => idx a = k), 1 / ((2 ^ k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haf := Finset.mem_filter.mp ha
          rcases hA a haf.1 with ⟨ha1, han, _, _, _⟩
          have hma_pos : 0 < n - a := by omega
          have hlow : 2 ^ k ≤ n - a := by
            rw [← haf.2]
            exact Nat.pow_log_le_self 2 hma_pos.ne'
          have hcast : ((n - a : ℕ) : ℝ) = (n : ℝ) - a := Nat.cast_sub han.le
          rw [← hcast]
          have hlowR : ((2 ^ k : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := by exact_mod_cast hlow
          exact one_div_le_one_div_of_le h2k_pos hlowR
      _ = (((A.filter (fun a => idx a = k)).card : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hsub_Ioc : ∀ k ∈ Finset.Icc (K / 2) K,
      A.filter (fun a => idx a = k) ⊆ Finset.Ioc (n - 2 * 2 ^ k) (n - 2 * 2 ^ k + 2 ^ k) := by
    intro k _ a ha
    have haf := Finset.mem_filter.mp ha
    rcases hA a haf.1 with ⟨ha1, han, _, _, _⟩
    have hma_pos : 0 < n - a := by omega
    have hlow : 2 ^ k ≤ n - a := by
      rw [← haf.2]
      exact Nat.pow_log_le_self 2 hma_pos.ne'
    have hhigh : n - a < 2 * 2 ^ k := by
      have h1 : n - a < 2 ^ (k + 1) := by
        rw [← haf.2]
        exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - a)
      rw [pow_succ'] at h1
      exact h1
    rw [Finset.mem_Ioc]
    omega
  by_cases hK : K < 12
  · calc ∑ k ∈ Finset.Icc (K / 2) K, ∑ a ∈ A.filter (fun a => idx a = k), 1 / ((n : ℝ) - a)
        ≤ ∑ k ∈ Finset.Icc (K / 2) K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => (hblock_le k hk).trans ?_
          have hcard : (A.filter (fun a => idx a = k)).card ≤ 2 ^ k := by
            have h1 := Finset.card_le_card (hsub_Ioc k hk)
            rw [Nat.card_Ioc] at h1
            omega
          have hcardR : (((A.filter (fun a => idx a = k)).card : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) := by
            exact_mod_cast hcard
          exact (div_le_one (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ))).mpr hcardR
      _ = ((Finset.Icc (K / 2) K).card : ℝ) := by simp
      _ ≤ 40 := by
          rw [Nat.card_Icc]
          have hle : K + 1 - K / 2 ≤ 40 := by omega
          exact_mod_cast hle
  · push_neg at hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    set q : ℕ := K / 6 with hq_def
    have hq_ge : 2 ≤ q := by omega
    have hper : ∀ k ∈ Finset.Icc (K / 2) K,
        (((A.filter (fun a => idx a = k)).card : ℝ)) / ((2 ^ k : ℕ) : ℝ) ≤
          24 / (K : ℝ) + (1 / 2 : ℝ) ^ q := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
      set M : ℕ := 2 ^ k
      set z : ℕ := 2 ^ (k / 3)
      have hz1 : 1 ≤ z := Nat.one_le_pow (k / 3) 2 (by decide)
      have hrough : ∀ a ∈ A.filter (fun a => idx a = k),
          ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ a := by
        intro a ha p hp hpz hpa
        have haf := Finset.mem_filter.mp ha
        rcases hA a haf.1 with ⟨ha1, han, _, _, hrough_a⟩
        have hma_pos : 0 < n - a := by omega
        have hlow : M ≤ n - a := by
          rw [← haf.2]
          exact Nat.pow_log_le_self 2 hma_pos.ne'
        have hlt := hrough_a p hp hpa
        have hp2 : p ^ 2 ≤ M := by
          calc p ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hpz 2
            _ = 2 ^ (2 * (k / 3)) := by
                dsimp only [z]
                rw [← pow_mul, mul_comm (k / 3) 2]
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * (k / 3) ≤ k)
        omega
      have hsel := OMA.E1210H2.selberg_rough_bound (n - 2 * M) M z hz1
        (A.filter (fun a => idx a = k)) (hsub_Ioc k hk) hrough
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hdiv_sel : (((A.filter (fun a => idx a = k)).card : ℝ)) / (M : ℝ) ≤
          1 / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 / (M : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hsel hM_pos.le
        have hlogz : (0 : ℝ) < Real.log ((z : ℝ) + 1) := by
          apply Real.log_pos
          have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
          linarith
        have heq : ((M : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2) / (M : ℝ) =
            1 / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 / (M : ℝ) := by
          field_simp [hM_pos.ne', hlogz.ne']
          ring
        linarith
      have hk3_ge : q ≤ k / 3 := by omega
      have hlog_ge : (K : ℝ) / 24 ≤ Real.log ((z : ℝ) + 1) := by
        have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
        have h1 : Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) :=
          Real.log_le_log hz_pos (by linarith)
        have h2 : Real.log (z : ℝ) = ((k / 3 : ℕ) : ℝ) * Real.log 2 := by
          dsimp only [z]
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have h3 : (K : ℝ) ≤ 12 * ((k / 3 : ℕ) : ℝ) := by
          have hnat : K ≤ 12 * (k / 3) := by omega
          exact_mod_cast hnat
        have hlog2 := OMA.E1210H2.half_le_log_two
        have hk3_nonneg : (0 : ℝ) ≤ ((k / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hmain_k : 1 / Real.log ((z : ℝ) + 1) ≤ 24 / (K : ℝ) := by
        have hK24 : (0 : ℝ) < (K : ℝ) / 24 := by positivity
        calc 1 / Real.log ((z : ℝ) + 1)
            ≤ 1 / ((K : ℝ) / 24) := one_div_le_one_div_of_le hK24 hlog_ge
          _ = 24 / (K : ℝ) := by ring
      have herr_k : (z : ℝ) ^ 2 / (M : ℝ) ≤ (1 / 2 : ℝ) ^ q := by
        have hpow_le : z ^ 2 * 2 ^ q ≤ M := by
          calc z ^ 2 * 2 ^ q
              = 2 ^ (2 * (k / 3)) * 2 ^ q := by
                  dsimp only [z]
                  rw [← pow_mul, mul_comm (k / 3) 2]
            _ = 2 ^ (2 * (k / 3) + q) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * (k / 3) + q ≤ k)
        have hpowR : (z : ℝ) ^ 2 * (2 : ℝ) ^ q ≤ (M : ℝ) := by exact_mod_cast hpow_le
        have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
        rw [div_le_iff₀ hM_pos]
        have h1 : (1 / 2 : ℝ) ^ q * (M : ℝ) = (M : ℝ) / (2 : ℝ) ^ q := by
          rw [one_div_pow]
          ring
        rw [h1, le_div_iff₀ h2q]
        exact hpowR
      change (((A.filter (fun a => idx a = k)).card : ℝ)) / (M : ℝ) ≤
        24 / (K : ℝ) + (1 / 2 : ℝ) ^ q
      linarith
    have hcard_le : ((Finset.Icc (K / 2) K).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Icc]
      have hnat : K + 1 - K / 2 ≤ K := by omega
      exact_mod_cast hnat
    have hKq_le : (K : ℝ) * (1 / 2 : ℝ) ^ q ≤ 9 := by
      have h1 : K ≤ 9 * q := by omega
      have h2 : q < 2 ^ q := Nat.lt_two_pow_self
      have h3 : K ≤ 9 * 2 ^ q := by omega
      have h3R : (K : ℝ) ≤ 9 * (2 : ℝ) ^ q := by exact_mod_cast h3
      have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      have heq : (K : ℝ) * (1 / 2 : ℝ) ^ q = (K : ℝ) / (2 : ℝ) ^ q := by
        rw [one_div_pow]
        ring
      rw [heq, div_le_iff₀ h2q]
      exact h3R
    calc ∑ k ∈ Finset.Icc (K / 2) K, ∑ a ∈ A.filter (fun a => idx a = k), 1 / ((n : ℝ) - a)
        ≤ ∑ _k ∈ Finset.Icc (K / 2) K, (24 / (K : ℝ) + (1 / 2 : ℝ) ^ q) :=
          Finset.sum_le_sum fun k hk => (hblock_le k hk).trans (hper k hk)
      _ = ((Finset.Icc (K / 2) K).card : ℝ) * (24 / (K : ℝ) + (1 / 2 : ℝ) ^ q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (24 / (K : ℝ) + (1 / 2 : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 24 + (K : ℝ) * (1 / 2 : ℝ) ^ q := by
          rw [mul_add, mul_div_cancel₀ _ hKpos.ne']
      _ ≤ 40 := by linarith
