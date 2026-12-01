import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2
import Mathlib

open Finset
open scoped BigOperators

private lemma nat_dvd_natAbs_iff {k : ℕ} {z : ℤ} : k ∣ z.natAbs ↔ (k : ℤ) ∣ z := by
  constructor
  · rintro ⟨t, ht⟩
    rcases Int.natAbs_eq z with hz | hz
    · exact ⟨(t : ℤ), by rw [hz, ht, Nat.cast_mul]⟩
    · exact ⟨-(t : ℤ), by rw [hz, ht, Nat.cast_mul]; ring⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.natAbs, by rw [ht, Int.natAbs_mul, Int.natAbs_natCast]⟩

private lemma eval_int_cast_complex (p : Polynomial ℤ) (k : ℤ) :
    ((p.eval k : ℤ) : ℂ) = (p.map (Int.castRingHom ℂ)).eval (k : ℂ) := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    simp
  · intro p₁ p₂ h₁ h₂
    simp [h₁, h₂]
  · intro n a _
    simp

private lemma cyclotomic_eval_nat_lower_bound {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q) :
    (q - 1) ^ n.totient ≤ ((Polynomial.cyclotomic n ℤ).eval (q : ℤ)).natAbs := by
  have hn0 : n ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp n hn0
  have hpoly : Polynomial.cyclotomic n ℂ =
      ∏ μ ∈ primitiveRoots n ℂ, (Polynomial.X - Polynomial.C μ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have heval : (((Polynomial.cyclotomic n ℤ).eval (q : ℤ) : ℤ) : ℂ) =
      ∏ μ ∈ primitiveRoots n ℂ, ((q : ℂ) - μ) := by
    rw [eval_int_cast_complex, Int.cast_natCast, Polynomial.map_cyclotomic_int, hpoly,
      Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun μ _ => ?_
    simp
  have hnorm_eq : (((Polynomial.cyclotomic n ℤ).eval (q : ℤ)).natAbs : ℝ) =
      ∏ μ ∈ primitiveRoots n ℂ, ‖(q : ℂ) - μ‖ := by
    have h1 := congrArg norm heval
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
      norm_prod] at h1
    exact h1
  have hfactor : ∀ μ ∈ primitiveRoots n ℂ, ((q - 1 : ℕ) : ℝ) ≤ ‖(q : ℂ) - μ‖ := by
    intro μ hμmem
    have hμ : IsPrimitiveRoot μ n := (mem_primitiveRoots hn).mp hμmem
    have hμ_pow : μ ^ n = 1 := hμ.pow_eq_one
    have hμ_norm_pow : ‖μ‖ ^ n = 1 := by
      rw [← norm_pow, hμ_pow, norm_one]
    have hμ_norm : ‖μ‖ = 1 := by
      rcases lt_trichotomy ‖μ‖ 1 with hlt | heq | hgt
      · exfalso
        have h1 : ‖μ‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (norm_nonneg μ) hn0
        rw [one_pow, hμ_norm_pow] at h1
        linarith
      · exact heq
      · exfalso
        have h1 : 1 ^ n < ‖μ‖ ^ n := pow_lt_pow_left₀ hgt (by positivity) hn0
        rw [one_pow, hμ_norm_pow] at h1
        linarith
    have hsub : ‖(q : ℂ)‖ - ‖μ‖ ≤ ‖(q : ℂ) - μ‖ := norm_sub_norm_le (q : ℂ) μ
    rw [Complex.norm_natCast, hμ_norm] at hsub
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    linarith
  have hprod_le : (((q - 1) ^ n.totient : ℕ) : ℝ) ≤
      (((Polynomial.cyclotomic n ℤ).eval (q : ℤ)).natAbs : ℝ) := by
    rw [hnorm_eq, Nat.cast_pow]
    calc ((q - 1 : ℕ) : ℝ) ^ n.totient
        = ((q - 1 : ℕ) : ℝ) ^ (primitiveRoots n ℂ).card := by rw [Complex.card_primitiveRoots]
      _ = ∏ _μ ∈ primitiveRoots n ℂ, ((q - 1 : ℕ) : ℝ) := (Finset.prod_const _).symm
      _ ≤ ∏ μ ∈ primitiveRoots n ℂ, ‖(q : ℂ) - μ‖ :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) hfactor
  exact_mod_cast hprod_le

private lemma prod_cyclotomic_sdiff_eq_pow_add_one {e q : ℕ} (he : 0 < e) (hq : 2 ≤ q) :
    ∏ d ∈ (2 * e).divisors \ e.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) =
      (q : ℤ) ^ e + 1 := by
  have hprod_n : ∏ d ∈ (2 * e).divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) =
      (q : ℤ) ^ (2 * e) - 1 := by
    have h := congrArg (Polynomial.eval (q : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * e) ℤ)
    simpa [Polynomial.eval_prod] using h
  have hprod_e : ∏ d ∈ e.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) =
      (q : ℤ) ^ e - 1 := by
    have h := congrArg (Polynomial.eval (q : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one he ℤ)
    simpa [Polynomial.eval_prod] using h
  have hsub : e.divisors ⊆ (2 * e).divisors :=
    Nat.divisors_subset_of_dvd (by omega) ⟨2, by ring⟩
  have hsplit : (∏ d ∈ (2 * e).divisors \ e.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) *
      (∏ d ∈ e.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) =
      ∏ d ∈ (2 * e).divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) :=
    Finset.prod_sdiff hsub
  rw [hprod_e, hprod_n] at hsplit
  have hfac : ((q : ℤ) ^ e + 1) * ((q : ℤ) ^ e - 1) = (q : ℤ) ^ (2 * e) - 1 := by
    rw [show 2 * e = e + e by omega, pow_add]
    ring
  have hne : (q : ℤ) ^ e - 1 ≠ 0 := by
    have hgt : (1 : ℤ) < (q : ℤ) ^ e := one_lt_pow₀ (by omega) (by omega)
    omega
  exact mul_right_cancel₀ hne (hsplit.trans hfac.symm)

private lemma cyclotomic_dvd_geom_sum {n r q : ℕ} (hn : 0 < n) (hr : r.Prime) (hrn : r ∣ n)
    (hq : 2 ≤ q) :
    (Polynomial.cyclotomic n ℤ).eval (q : ℤ) ∣
      ∑ j ∈ Finset.range r, ((q : ℤ) ^ (n / r)) ^ j := by
  set m := n / r
  have hmr : m * r = n := Nat.div_mul_cancel hrn
  have hr2 : 2 ≤ r := hr.two_le
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hmr
    omega
  have hm_lt : m < n := by
    have hlt : m * 1 < m * r := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
    rw [mul_one, hmr] at hlt
    exact hlt
  have hprod_n : ∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) =
      (q : ℤ) ^ n - 1 := by
    have h := congrArg (Polynomial.eval (q : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
    simpa [Polynomial.eval_prod] using h
  have hprod_m : ∏ d ∈ m.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) =
      (q : ℤ) ^ m - 1 := by
    have h := congrArg (Polynomial.eval (q : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ)
    simpa [Polynomial.eval_prod] using h
  have hsub : m.divisors ⊆ n.divisors :=
    Nat.divisors_subset_of_dvd (by omega) ⟨r, hmr.symm⟩
  have hsplit : (∏ d ∈ n.divisors \ m.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) *
      (∏ d ∈ m.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) =
      ∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) :=
    Finset.prod_sdiff hsub
  rw [hprod_m, hprod_n] at hsplit
  have hgeom : (∑ j ∈ Finset.range r, ((q : ℤ) ^ m) ^ j) * ((q : ℤ) ^ m - 1) =
      (q : ℤ) ^ n - 1 := by
    have hg := geom_sum_mul ((q : ℤ) ^ m) r
    rw [← pow_mul, hmr] at hg
    exact hg
  have hne : (q : ℤ) ^ m - 1 ≠ 0 := by
    have hgt : (1 : ℤ) < (q : ℤ) ^ m := one_lt_pow₀ (by omega) (by omega)
    omega
  have heq : ∏ d ∈ n.divisors \ m.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) =
      ∑ j ∈ Finset.range r, ((q : ℤ) ^ m) ^ j :=
    mul_right_cancel₀ hne (hsplit.trans hgeom.symm)
  have hn_mem : n ∈ n.divisors \ m.divisors := by
    rw [Finset.mem_sdiff]
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, ?_⟩
    intro hmem
    have hle := Nat.le_of_dvd hm_pos (Nat.mem_divisors.mp hmem).1
    omega
  rw [← heq]
  exact Finset.dvd_prod_of_mem (fun d => (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) hn_mem

private lemma not_sq_dvd_geom_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u : ℤ}
    (hdiv : (p : ℤ) ∣ u - 1) :
    ¬ ((p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, u ^ j) := by
  obtain ⟨t, ht⟩ := hdiv
  have hu : u = 1 + (p : ℤ) * t := by omega
  have hpow : ∀ j : ℕ, ∃ c : ℤ, u ^ j = 1 + (j : ℤ) * ((p : ℤ) * t) + (p : ℤ) ^ 2 * c := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨(j : ℤ) * t ^ 2 + c + c * (p : ℤ) * t, ?_⟩
      rw [pow_succ, hc, hu]
      push_cast
      ring
  have hsum : ∀ k : ℕ, ∃ C : ℤ,
      ∑ j ∈ Finset.range k, u ^ j =
        (k : ℤ) + (∑ j ∈ Finset.range k, (j : ℤ)) * ((p : ℤ) * t) + (p : ℤ) ^ 2 * C := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨c, hc⟩ := hpow k
      refine ⟨C + c, ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hC, hc]
      push_cast
      ring
  obtain ⟨C, hC⟩ := hsum p
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
  have hnat := Finset.sum_range_id_mul_two p
  have hsub : p - 1 = 2 * r := by omega
  rw [hsub] at hnat
  have hmul2 : (∑ i ∈ Finset.range p, i) * 2 = (p * r) * 2 := by
    rw [hnat]
    ring
  have hsum_nat : ∑ i ∈ Finset.range p, i = p * r :=
    Nat.eq_of_mul_eq_mul_right (by norm_num) hmul2
  have hsum_int : ∑ j ∈ Finset.range p, (j : ℤ) = (p : ℤ) * (r : ℤ) := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_mul]
  have hC2 : ∑ j ∈ Finset.range p, u ^ j = (p : ℤ) + (p : ℤ) ^ 2 * ((r : ℤ) * t + C) := by
    rw [hC, hsum_int]
    ring
  intro hdvd
  obtain ⟨K, hK⟩ := hdvd
  have hp2_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
    refine ⟨K - ((r : ℤ) * t + C), ?_⟩
    rw [mul_sub]
    linarith [hK, hC2]
  have hp2_nat : p ^ 2 ∣ p := by
    rw [← Nat.cast_pow] at hp2_dvd
    have hnatAbs := nat_dvd_natAbs_iff.mpr hp2_dvd
    simpa using hnatAbs
  have hle := Nat.le_of_dvd hp.pos hp2_nat
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  nlinarith

private lemma lt_two_pow_pred {p : ℕ} (hp : 3 ≤ p) : p < 2 ^ (p - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : k + 3 + 1 - 1 = (k + 3 - 1) + 1 := by omega
    rw [h1, pow_succ]
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2.H1 := by
  intro q e hq hq2 he3 heOdd
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqOdd : Odd q := hq.odd_of_ne_two hq2
  set n := 2 * e
  set z : ℤ := (Polynomial.cyclotomic n ℤ).eval (q : ℤ)
  set N : ℕ := z.natAbs
  have hN_lb : (q - 1) ^ n.totient ≤ N := cyclotomic_eval_nat_lower_bound (by omega) hq3
  have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hN_ge2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n.totient := Nat.pow_le_pow_right (by norm_num) htot_pos
      _ ≤ (q - 1) ^ n.totient := Nat.pow_le_pow_left (by omega) n.totient
      _ ≤ N := hN_lb
  have hprod_eq : ∏ d ∈ n.divisors \ e.divisors, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) =
      (q : ℤ) ^ e + 1 := prod_cyclotomic_sdiff_eq_pow_add_one (by omega) (by omega)
  have hn_sdiff : n ∈ n.divisors \ e.divisors := by
    rw [Finset.mem_sdiff]
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, ?_⟩
    intro hmem
    have hle := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hmem).1
    omega
  have hz_dvd : z ∣ (q : ℤ) ^ e + 1 := by
    rw [← hprod_eq]
    exact Finset.dvd_prod_of_mem (fun d => (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) hn_sdiff
  have hN_dvd : N ∣ q ^ e + 1 := by
    obtain ⟨t, ht⟩ := hz_dvd
    refine ⟨t.natAbs, ?_⟩
    have habs : ((q : ℤ) ^ e + 1).natAbs = q ^ e + 1 := by
      have hcast : (q : ℤ) ^ e + 1 = ((q ^ e + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, Int.natAbs_natCast]
    rw [← habs, ht, Int.natAbs_mul]
  have h2_ndvd_N : ¬ (2 ∣ N) := by
    have h2_sdiff : 2 ∈ n.divisors \ e.divisors := by
      rw [Finset.mem_sdiff]
      refine ⟨Nat.mem_divisors.mpr ⟨⟨e, by omega⟩, by omega⟩, ?_⟩
      intro hmem
      have h2e : 2 ∣ e := (Nat.mem_divisors.mp hmem).1
      obtain ⟨k, hk⟩ := heOdd
      omega
    have hmul_erase := Finset.mul_prod_erase (n.divisors \ e.divisors)
      (fun d => (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) h2_sdiff
    rw [hprod_eq, Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] at hmul_erase
    have hgeom_alt : ((q : ℤ) + 1) * (∑ j ∈ Finset.range e, (-(q : ℤ)) ^ j) = (q : ℤ) ^ e + 1 := by
      have hg := geom_sum_mul (-(q : ℤ)) e
      have hneg : ((q : ℤ) + 1) * (∑ j ∈ Finset.range e, (-(q : ℤ)) ^ j) =
          -((∑ j ∈ Finset.range e, (-(q : ℤ)) ^ j) * (-(q : ℤ) - 1)) := by ring
      rw [hneg, hg, heOdd.neg_pow]
      ring
    have hq1_ne : (q : ℤ) + 1 ≠ 0 := by omega
    have herase_eq : ∏ d ∈ (n.divisors \ e.divisors).erase 2,
        (Polynomial.cyclotomic d ℤ).eval (q : ℤ) = ∑ j ∈ Finset.range e, (-(q : ℤ)) ^ j :=
      mul_left_cancel₀ hq1_ne (hmul_erase.trans hgeom_alt.symm)
    have hn_erase : n ∈ (n.divisors \ e.divisors).erase 2 :=
      Finset.mem_erase.mpr ⟨by omega, hn_sdiff⟩
    have hz_dvd_alt : z ∣ ∑ j ∈ Finset.range e, (-(q : ℤ)) ^ j := by
      rw [← herase_eq]
      exact Finset.dvd_prod_of_mem (fun d => (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) hn_erase
    intro h2N
    have h2z : (2 : ℤ) ∣ z := nat_dvd_natAbs_iff.mp h2N
    have h2sum : (2 : ℤ) ∣ ∑ j ∈ Finset.range e, (-(q : ℤ)) ^ j := dvd_trans h2z hz_dvd_alt
    have hzero : ((∑ j ∈ Finset.range e, (-(q : ℤ)) ^ j : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2sum
    have hq_mod2 : ((-(q : ℤ) : ℤ) : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := hqOdd
      have h2m : ((-(q : ℤ) - 1 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨-(k : ℤ) - 1, by omega⟩
      rw [Int.cast_sub, Int.cast_one] at h2m
      exact sub_eq_zero.mp h2m
    have hsum_mod2 : ((∑ j ∈ Finset.range e, (-(q : ℤ)) ^ j : ℤ) : ZMod 2) = (e : ZMod 2) := by
      rw [Int.cast_sum]
      calc ∑ j ∈ Finset.range e, (((-(q : ℤ)) ^ j : ℤ) : ZMod 2)
          = ∑ j ∈ Finset.range e, (1 : ZMod 2) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Int.cast_pow, hq_mod2, one_pow]
        _ = (e : ZMod 2) := by simp
    rw [hsum_mod2] at hzero
    have h2e : 2 ∣ e := (ZMod.natCast_eq_zero_iff e 2).mp hzero
    obtain ⟨k, hk⟩ := heOdd
    omega
  have hprime_props : ∀ p : ℕ, p.Prime → p ∣ N →
      p ≠ 2 ∧ p ∣ q ^ e + 1 ∧ orderOf (q : ZMod p) ∣ n ∧
        ¬ (orderOf (q : ZMod p) ∣ e) ∧ orderOf (q : ZMod p) ∣ p - 1 := by
    intro p hp hpN
    have hp2 : p ≠ 2 := fun h => h2_ndvd_N (h ▸ hpN)
    have hpdvd : p ∣ q ^ e + 1 := dvd_trans hpN hN_dvd
    haveI : Fact p.Prime := ⟨hp⟩
    have hq_ne0 : (q : ZMod p) ≠ 0 := by
      intro hz0
      have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hz0
      have hpqe : p ∣ q ^ e := dvd_pow hpq (by omega)
      obtain ⟨a, ha⟩ := hpdvd
      obtain ⟨b, hb⟩ := hpqe
      have hp1 : p ∣ 1 := ⟨a - b, by rw [Nat.mul_sub_left_distrib]; omega⟩
      have hle := Nat.le_of_dvd (by norm_num) hp1
      have := hp.two_le
      omega
    have hqe_neg1 : (q : ZMod p) ^ e = -1 := by
      have hz0 : ((q ^ e + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpdvd
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz0
      exact eq_neg_of_add_eq_zero_left hz0
    have hqn_1 : (q : ZMod p) ^ n = 1 := by
      rw [show n = e * 2 by omega, pow_mul, hqe_neg1]
      ring
    have hord_n : orderOf (q : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one hqn_1
    have hord_ne : ¬ (orderOf (q : ZMod p) ∣ e) := by
      intro hd
      have h1 : (q : ZMod p) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [hqe_neg1] at h1
      have h2z : ((2 : ℕ) : ZMod p) = 0 := by
        have h11 : (1 : ZMod p) + 1 = 0 := by
          calc (1 : ZMod p) + 1 = -1 + 1 := by rw [← h1]
            _ = 0 := neg_add_cancel 1
        rw [show ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 by norm_num]
        exact h11
      have hp2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
      have hle := Nat.le_of_dvd (by norm_num) hp2d
      have := hp.two_le
      omega
    have hord_p1 : orderOf (q : ZMod p) ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq_ne0)
    exact ⟨hp2, hpdvd, hord_n, hord_ne, hord_p1⟩
  by_cases hgood : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ orderOf (q : ZMod p) = n
  · obtain ⟨p, hp, hpN, hord⟩ := hgood
    have hpdvd : p ∣ q ^ e + 1 := (hprime_props p hp hpN).2.1
    refine ⟨p, hp, hpdvd, ?_⟩
    intro j hj0 hje hpj
    have hqj_neg1 : (q : ZMod p) ^ j = -1 := by
      have hz0 : ((q ^ j + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpj
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz0
      exact eq_neg_of_add_eq_zero_left hz0
    have hq2j_1 : (q : ZMod p) ^ (2 * j) = 1 := by
      rw [show 2 * j = j * 2 by omega, pow_mul, hqj_neg1]
      ring
    have hdvd2j : n ∣ 2 * j := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hq2j_1
    have hle := Nat.le_of_dvd (by omega) hdvd2j
    omega
  · exfalso
    have hbad : ∀ p : ℕ, p.Prime → p ∣ N →
        p ∣ n ∧ orderOf (q : ZMod p) ∣ n / p ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ p := by
      intro p hp hpN
      obtain ⟨hp2, _, hord_n, hord_ne, hord_p1⟩ := hprime_props p hp hpN
      set d := orderOf (q : ZMod p)
      have hd_ne_n : d ≠ n := fun h => hgood ⟨p, hp, hpN, h⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hord_n (by omega)
      have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hord_n
      have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hord_n
      have hquot_gt1 : 1 < n / d := by
        by_contra hle1
        have hq1 : n / d = 0 ∨ n / d = 1 := by omega
        rcases hq1 with h0 | h1
        · rw [h0, mul_zero] at hdmul; omega
        · rw [h1, mul_one] at hdmul; exact hd_ne_n hdmul
      have hr_eq_p : ∀ r : ℕ, r.Prime → r ∣ n / d → r = p := by
        intro r hr hrq
        obtain ⟨t, ht⟩ := hrq
        have hrn : r ∣ n := ⟨d * t, by rw [← hdmul, ht]; ring⟩
        have hnr : n / r = d * t := by
          have hm : (d * t) * r = n := by rw [← hdmul, ht]; ring
          rw [← hm, Nat.mul_div_cancel _ hr.pos]
        have hd_nr : d ∣ n / r := ⟨t, hnr⟩
        have hq_nr : (q : ZMod p) ^ (n / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_nr
        have hz_geom := cyclotomic_dvd_geom_sum (by omega : 0 < n) hr hrn (by omega)
        have hpz : (p : ℤ) ∣ z := nat_dvd_natAbs_iff.mp hpN
        have hp_geom : (p : ℤ) ∣ ∑ j ∈ Finset.range r, ((q : ℤ) ^ (n / r)) ^ j :=
          dvd_trans hpz hz_geom
        have hzero : ((∑ j ∈ Finset.range r, ((q : ℤ) ^ (n / r)) ^ j : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_geom
        have hsum_eval : ((∑ j ∈ Finset.range r, ((q : ℤ) ^ (n / r)) ^ j : ℤ) : ZMod p) =
            (r : ZMod p) := by
          rw [Int.cast_sum]
          calc ∑ j ∈ Finset.range r, ((((q : ℤ) ^ (n / r)) ^ j : ℤ) : ZMod p)
              = ∑ j ∈ Finset.range r, (1 : ZMod p) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Int.cast_pow, Int.cast_pow, Int.cast_natCast, hq_nr, one_pow]
            _ = (r : ZMod p) := by simp
        rw [hsum_eval] at hzero
        have hpr : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hzero
        exact ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr).symm
      obtain ⟨r₀, hr₀, hr₀q⟩ := Nat.exists_prime_and_dvd (by omega : n / d ≠ 1)
      have hpq : p ∣ n / d := hr_eq_p r₀ hr₀ hr₀q ▸ hr₀q
      obtain ⟨t₀, ht₀⟩ := hpq
      have hpn : p ∣ n := ⟨d * t₀, by rw [← hdmul, ht₀]; ring⟩
      have hd_np : d ∣ n / p := by
        have hm : (d * t₀) * p = n := by rw [← hdmul, ht₀]; ring
        exact ⟨t₀, by rw [← hm, Nat.mul_div_cancel _ hp.pos]⟩
      refine ⟨hpn, hd_np, ?_⟩
      intro s hs hsn
      by_contra hgt
      push_neg at hgt
      have hs_ndvd_d : ¬ (s ∣ d) := by
        intro hsd
        have h1 : s ≤ d := Nat.le_of_dvd hd_pos hsd
        have h2 : d ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hord_p1
        omega
      have hsq : s ∣ n / d := by
        rw [← hdmul] at hsn
        exact (hs.dvd_mul.mp hsn).resolve_left hs_ndvd_d
      have hsp := hr_eq_p s hs hsq
      omega
    obtain ⟨p₀, hp₀, hp₀N⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    obtain ⟨hp₀2, _, _, _, _⟩ := hprime_props p₀ hp₀ hp₀N
    obtain ⟨hp₀_n, hd₀_np, hp₀_max⟩ := hbad p₀ hp₀ hp₀N
    have hall_eq : ∀ r : ℕ, r.Prime → r ∣ N → r = p₀ := by
      intro r hr hrN
      obtain ⟨hr_n, _, hr_max⟩ := hbad r hr hrN
      have h1 : r ≤ p₀ := hp₀_max r hr hr_n
      have h2 : p₀ ≤ r := hr_max p₀ hp₀ hp₀_n
      omega
    have hq_np_mod : (q : ZMod p₀) ^ (n / p₀) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd₀_np
    have hp₀_dvd_sub : (p₀ : ℤ) ∣ (q : ℤ) ^ (n / p₀) - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p₀).mp
      rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, hq_np_mod, sub_self]
    have hnsq_geom := not_sq_dvd_geom_sum hp₀ hp₀2 hp₀_dvd_sub
    have hz_geom := cyclotomic_dvd_geom_sum (by omega : 0 < n) hp₀ hp₀_n (by omega)
    have hnsq_z : ¬ ((p₀ : ℤ) ^ 2 ∣ z) := fun h => hnsq_geom (dvd_trans h hz_geom)
    have hnsq_N : ¬ (p₀ ^ 2 ∣ N) := by
      intro hsq
      apply hnsq_z
      rw [← Nat.cast_pow]
      exact nat_dvd_natAbs_iff.mp hsq
    have hquot1 : N / p₀ = 1 := by
      by_contra hne1
      obtain ⟨r, hr, hrq⟩ := Nat.exists_prime_and_dvd hne1
      have hrN : r ∣ N := dvd_trans hrq (Nat.div_dvd_of_dvd hp₀N)
      have hr_eq : r = p₀ := hall_eq r hr hrN
      subst hr_eq
      have hsq : p₀ ^ 2 ∣ N := by
        obtain ⟨k, hk⟩ := hrq
        refine ⟨k, ?_⟩
        have hmul := Nat.mul_div_cancel' hp₀N
        rw [← hmul, hk]
        ring
      exact hnsq_N hsq
    have hN_eq_p₀ : N = p₀ := by
      have hmul := Nat.mul_div_cancel' hp₀N
      rw [hquot1, mul_one] at hmul
      exact hmul.symm
    have hp₀3 : 3 ≤ p₀ := by
      have := hp₀.two_le
      omega
    have htot_le : p₀ - 1 ≤ n.totient := by
      have hdvd : p₀.totient ∣ n.totient := Nat.totient_dvd_of_dvd hp₀_n
      rw [Nat.totient_prime hp₀] at hdvd
      exact Nat.le_of_dvd htot_pos hdvd
    have hlt : p₀ < 2 ^ (p₀ - 1) := lt_two_pow_pred hp₀3
    have hchain : 2 ^ (p₀ - 1) ≤ p₀ := by
      calc 2 ^ (p₀ - 1)
          ≤ 2 ^ n.totient := Nat.pow_le_pow_right (by norm_num) htot_le
        _ ≤ (q - 1) ^ n.totient := Nat.pow_le_pow_left (by omega) n.totient
        _ ≤ N := hN_lb
        _ = p₀ := hN_eq_p₀
    omega
