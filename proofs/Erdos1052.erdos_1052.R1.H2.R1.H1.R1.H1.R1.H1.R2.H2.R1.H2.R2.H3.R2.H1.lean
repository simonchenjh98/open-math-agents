import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R2
import Mathlib.NumberTheory.LucasPrimality

namespace OMA.Erdos1052_H1_Proof
open Finset

-- Verified cancellation machinery (mirrors parent reduction)
private lemma two_pow_pos : ∀ n : ℕ, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      rw [pow_succ']
      have := two_pow_pos n
      omega

private lemma three_pow_pos : ∀ n : ℕ, 0 < 3 ^ n
  | 0 => by decide
  | n + 1 => by
      rw [pow_succ']
      have := three_pow_pos n
      omega

private lemma two_pow_add : ∀ a b : ℕ, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | _, 0 => by simp
  | a, b + 1 => by
      change 2 ^ ((a + b) + 1) = 2 ^ a * 2 ^ (b + 1)
      rw [pow_succ', pow_succ', two_pow_add a b]
      ring

private lemma factorization_prod_pos {S : Finset ℕ} (f : ℕ → ℕ) (r : ℕ) :
    (∀ x ∈ S, 0 < f x) →
    (∏ x ∈ S, f x).factorization r = ∑ x ∈ S, (f x).factorization r := by
  refine Finset.induction_on S ?_ ?_
  · intro _; simp
  · intro a s ha ih hf
    have ha0 : f a ≠ 0 := (hf a (by simp)).ne'
    have hs : ∀ x ∈ s, 0 < f x := fun x hx => hf x (by simp [hx])
    have hsp : (∏ x ∈ s, f x) ≠ 0 := (prod_pos hs).ne'
    rw [prod_insert ha, sum_insert ha, Nat.factorization_mul ha0 hsp, Finsupp.add_apply, ih hs]

private lemma sum_ite_eq_one (S : Finset ℕ) (q : ℕ) :
    (∑ x ∈ S, if x = q then 1 else 0) = if q ∈ S then 1 else 0 := by
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [sum_insert ha, ih]
    by_cases h1 : a = q
    · subst h1
      simp [ha]
    · have hmem : (q ∈ insert a s) ↔ q ∈ s := by simp [Ne.symm h1]
      simp [h1, hmem]

private lemma factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => by
    have := (hS p hp).two_le
    omega
  rw [factorization_prod_pos (fun p => p) q hpos]
  have hcongr : (∑ p ∈ S, p.factorization q) = ∑ p ∈ S, if p = q then 1 else 0 := by
    refine sum_congr rfl fun p hp => ?_
    rw [(hS p hp).factorization]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  rw [hcongr, sum_ite_eq_one]

private lemma dvd_of_factorization_pos {n p : ℕ} (hpos : 0 < n.factorization p) : p ∣ n :=
  Nat.dvd_of_factorization_pos hpos.ne'

private lemma prod_succ_cancellation {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    (∏ p ∈ P, (p + 1)) = 2 ^ A * 3 ^ B * ∏ r ∈ P \ leaf, r := by
  dsimp only
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let used := P \ leaf
  have husedP : ∀ r ∈ used, r.Prime ∧ 3 < r := fun r hr => hP r (sdiff_subset hr)
  have hXpos : 0 < ∏ p ∈ P, (p + 1) := prod_pos fun _ _ => by omega
  have hUpos : 0 < ∏ r ∈ used, r := prod_pos fun r hr => by
    have := (husedP r hr).2; omega
  have h2pos : 0 < 2 ^ A := by positivity
  have h3pos : 0 < 3 ^ B := by positivity
  have h23pos : 0 < 2 ^ A * 3 ^ B := Nat.mul_pos h2pos h3pos
  have hYpos : 0 < 2 ^ A * 3 ^ B * ∏ r ∈ used, r := Nat.mul_pos h23pos hUpos
  suffices hfac : ∀ q : ℕ, q.Prime → (∏ p ∈ P, (p + 1)).factorization q =
      (2 ^ A * 3 ^ B * ∏ r ∈ used, r).factorization q by
    exact Nat.dvd_antisymm
      ((Nat.factorization_prime_le_iff_dvd hXpos.ne' hYpos.ne').mp fun q hq => (hfac q hq).le)
      ((Nat.factorization_prime_le_iff_dvd hYpos.ne' hXpos.ne').mp fun q hq => (hfac q hq).ge)
  intro q hq
  rw [factorization_prod_pos (fun p => p + 1) q (fun _ _ => by omega),
    Nat.factorization_mul h23pos.ne' hUpos.ne',
    Nat.factorization_mul h2pos.ne' h3pos.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    factorization_prod_primes (fun r hr => (husedP r hr).1) q]
  have hq2_ge : 2 ≤ q := hq.two_le
  by_cases hq2 : q = 2
  · subst hq2
    have h2not : 2 ∉ used := fun h => by have := (husedP 2 h).2; omega
    have hs2 : (Finsupp.single 2 A) 2 = A := by simp
    have hs3 : (Finsupp.single 3 B) 2 = 0 := by simp
    rw [hs2, hs3, if_neg h2not]
    dsimp only [A]
    omega
  · by_cases hq3 : q = 3
    · subst hq3
      have h3not : 3 ∉ used := fun h => by have := (husedP 3 h).2; omega
      have hs2 : (Finsupp.single 2 A) 3 = 0 := by simp
      have hs3 : (Finsupp.single 3 B) 3 = B := by simp
      rw [hs2, hs3, if_neg h3not]
      dsimp only [B]
      omega
    · have hq_gt3 : 3 < q := by omega
      have hs2 : (Finsupp.single 2 A) q = 0 := by simp [hq2]
      have hs3 : (Finsupp.single 3 B) q = 0 := by simp [hq3]
      rw [hs2, hs3, zero_add, zero_add]
      have hb := hlab q hq_gt3
      by_cases hqu : q ∈ used
      · obtain ⟨hqP, hqnotL⟩ := mem_sdiff.mp hqu
        rw [if_pos hqu]
        rw [if_pos hqP] at hb
        have hnall : ¬ ∀ p ∈ P, ¬ q ∣ p + 1 := fun hall =>
          hqnotL (mem_filter.mpr ⟨hqP, hall⟩)
        push Not at hnall
        obtain ⟨p, hpP, hqd⟩ := hnall
        have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization q)
          (fun _ _ => Nat.zero_le _) hpP
        have hpos := hq.factorization_pos_of_dvd (by omega) hqd
        omega
      · rw [if_neg hqu]
        by_cases hqP : q ∈ P
        · have hqL : q ∈ leaf := by
            by_contra hnl
            exact hqu (mem_sdiff.mpr ⟨hqP, hnl⟩)
          have hall := (mem_filter.mp hqL).2
          have hzero : ∀ p ∈ P, (p + 1).factorization q = 0 := by
            intro p hpP
            by_contra hnz
            exact hall p hpP (dvd_of_factorization_pos (by omega))
          exact sum_eq_zero hzero
        · rw [if_neg hqP] at hb
          exact Nat.le_zero.mp hb

private lemma cancel_SK_and_gap {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hB4 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
    let D := M - 2 ^ (A + 7)
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    (S < K → 2 ^ (A + 7) < M ∧ 1 ≤ D ∧ M = 2 ^ (A + 7) + D) ∧
    (S < K → 2 ^ (A + 7) < 2 ^ 128 * D → (2 ^ 128 + 1) * S < 2 ^ 128 * K) := by
  dsimp only
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let used := P \ leaf
  let C := 3 ^ B * ∏ r ∈ used, r
  let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
  let D := M - 2 ^ (A + 7)
  have hcan : (∏ p ∈ P, (p + 1)) = 2 ^ A * 3 ^ B * ∏ r ∈ used, r :=
    prod_succ_cancellation hP hlab
  have hsplitP : (∏ r ∈ used, r) * (∏ q ∈ leaf, q) = ∏ p ∈ P, p :=
    prod_sdiff (filter_subset _ P)
  have h128 : 128 * 2 ^ A = 2 ^ (A + 7) := by
    rw [two_pow_add A 7, show (2 : ℕ) ^ 7 = 128 by decide]
    ring
  have h243 : 3 ^ (5 - B) * 3 ^ B = 243 := by
    have hB : B ≤ 4 := hB4
    interval_cases B <;> norm_num
  have hS_eq : 128 * (∏ p ∈ P, (p + 1)) = 2 ^ (A + 7) * C := by
    dsimp only [C]
    rw [hcan]
    calc 128 * (2 ^ A * 3 ^ B * ∏ r ∈ used, r)
        = (128 * 2 ^ A) * (3 ^ B * ∏ r ∈ used, r) := by ring
      _ = 2 ^ (A + 7) * (3 ^ B * ∏ r ∈ used, r) := by rw [h128]
  have hK_eq : 243 * (∏ p ∈ P, p) = M * C := by
    dsimp only [M, C]
    rw [← hsplitP, ← h243]
    ring
  have hC_pos : 0 < C := by
    refine Nat.mul_pos (three_pow_pos B) (prod_pos fun r hr => ?_)
    have := (hP r (sdiff_subset hr)).2
    omega
  refine ⟨?_, ?_⟩
  · intro hSK
    rw [hS_eq, hK_eq] at hSK
    have hlt := Nat.lt_of_mul_lt_mul_right hSK
    change 2 ^ (A + 7) < M ∧ 1 ≤ D ∧ M = 2 ^ (A + 7) + D
    dsimp only [D]
    exact ⟨hlt, by omega, by omega⟩
  · intro hSK hgap
    rw [hS_eq, hK_eq] at hSK ⊢
    change 2 ^ (A + 7) < 2 ^ 128 * D at hgap
    have hlt := Nat.lt_of_mul_lt_mul_right hSK
    have hM_eq : M = 2 ^ (A + 7) + D := by
      dsimp only [D]
      omega
    have hsmall : (2 ^ 128 + 1) * 2 ^ (A + 7) < 2 ^ 128 * M := by
      rw [Nat.add_mul, one_mul, hM_eq, Nat.mul_add]
      exact Nat.add_lt_add_left hgap _
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hsmall hC_pos

-- Fast kernel-reducible Pratt primality verifier via structural recursion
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

-- Arithmetic helper lemmas
private lemma le_factorization_of_pow_dvd {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ^ k ∣ n) : k ≤ n.factorization p := by
  obtain ⟨c, rfl⟩ := hd
  have hp0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hn
    exact hn rfl
  rw [Nat.factorization_mul hp0 hc0, Finsupp.add_apply, hp.factorization_pow,
    Finsupp.single_eq_same]
  exact Nat.le_add_right _ _

private lemma D_le_two_pow {A D : ℕ} (hA : 121 ≤ A) (hbad : 2 ^ 128 * D ≤ 2 ^ (A + 7)) :
    D ≤ 2 ^ (A - 121) := by
  have hpow : 2 ^ (A + 7) = 2 ^ 128 * 2 ^ (A - 121) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hbad
  exact Nat.le_of_mul_le_mul_left hbad (by positivity)

private lemma mod_six_of_odd_dvd3 {T D M : ℕ} (hT : 1 ≤ T)
    (hM : M = 2 ^ T + D) (h2 : M % 2 = 1) (h3 : M % 3 = 0) :
    (T % 2 = 0 → D % 6 = 5) ∧ (T % 2 = 1 → D % 6 = 1) := by
  have hpow2 : (2 ^ T) % 2 = 0 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    rw [pow_succ']
    omega
  have hpow3 : ∀ n : ℕ, (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ', Nat.mul_mod, ih]
      split_ifs <;> omega
  have h3T := hpow3 T
  have hM2 : (2 ^ T + D) % 2 = 1 := hM ▸ h2
  have hM3 : (2 ^ T + D) % 3 = 0 := hM ▸ h3
  rw [Nat.add_mod, hpow2] at hM2
  rw [Nat.add_mod, h3T] at hM3
  constructor
  · intro hev
    rw [if_pos hev] at hM3
    omega
  · intro hodd
    have hne : T % 2 ≠ 0 := by omega
    rw [if_neg hne] at hM3
    omega

-- Small primes (<= 500)
private lemma prime_2 : Nat.Prime 2 := by norm_num
private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_11 : Nat.Prime 11 := by norm_num
private lemma prime_13 : Nat.Prime 13 := by norm_num
private lemma prime_17 : Nat.Prime 17 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_23 : Nat.Prime 23 := by norm_num
private lemma prime_29 : Nat.Prime 29 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num
private lemma prime_37 : Nat.Prime 37 := by norm_num
private lemma prime_41 : Nat.Prime 41 := by norm_num
private lemma prime_43 : Nat.Prime 43 := by norm_num
private lemma prime_47 : Nat.Prime 47 := by norm_num
private lemma prime_53 : Nat.Prime 53 := by norm_num
private lemma prime_59 : Nat.Prime 59 := by norm_num
private lemma prime_61 : Nat.Prime 61 := by norm_num
private lemma prime_67 : Nat.Prime 67 := by norm_num
private lemma prime_71 : Nat.Prime 71 := by norm_num
private lemma prime_73 : Nat.Prime 73 := by norm_num
private lemma prime_79 : Nat.Prime 79 := by norm_num
private lemma prime_83 : Nat.Prime 83 := by norm_num
private lemma prime_89 : Nat.Prime 89 := by norm_num
private lemma prime_97 : Nat.Prime 97 := by norm_num
private lemma prime_103 : Nat.Prime 103 := by norm_num
private lemma prime_107 : Nat.Prime 107 := by norm_num
private lemma prime_109 : Nat.Prime 109 := by norm_num
private lemma prime_127 : Nat.Prime 127 := by norm_num
private lemma prime_131 : Nat.Prime 131 := by norm_num
private lemma prime_139 : Nat.Prime 139 := by norm_num
private lemma prime_163 : Nat.Prime 163 := by norm_num
private lemma prime_167 : Nat.Prime 167 := by norm_num
private lemma prime_179 : Nat.Prime 179 := by norm_num
private lemma prime_197 : Nat.Prime 197 := by norm_num
private lemma prime_199 : Nat.Prime 199 := by norm_num
private lemma prime_229 : Nat.Prime 229 := by norm_num
private lemma prime_239 : Nat.Prime 239 := by norm_num
private lemma prime_251 : Nat.Prime 251 := by norm_num
private lemma prime_257 : Nat.Prime 257 := by norm_num
private lemma prime_293 : Nat.Prime 293 := by norm_num
private lemma prime_307 : Nat.Prime 307 := by norm_num
private lemma prime_313 : Nat.Prime 313 := by norm_num
private lemma prime_331 : Nat.Prime 331 := by norm_num
private lemma prime_347 : Nat.Prime 347 := by norm_num
private lemma prime_349 : Nat.Prime 349 := by norm_num
private lemma prime_379 : Nat.Prime 379 := by norm_num
private lemma prime_389 : Nat.Prime 389 := by norm_num
private lemma prime_397 : Nat.Prime 397 := by norm_num
private lemma prime_419 : Nat.Prime 419 := by norm_num
private lemma prime_443 : Nat.Prime 443 := by norm_num
private lemma prime_487 : Nat.Prime 487 := by norm_num
private lemma prime_491 : Nat.Prime 491 := by norm_num
private lemma prime_499 : Nat.Prime 499 := by norm_num

-- Pratt primality certificates (bottom-up DAG)
private lemma prime_557 : Nat.Prime 557 := by
  refine prime_of_pratt 11 557 2 [(2, 2), (139, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_139
private lemma prime_587 : Nat.Prime 587 := by
  refine prime_of_pratt 11 587 2 [(2, 1), (293, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_293
private lemma prime_593 : Nat.Prime 593 := by
  refine prime_of_pratt 11 593 3 [(2, 4), (37, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_37
private lemma prime_619 : Nat.Prime 619 := by
  refine prime_of_pratt 11 619 2 [(2, 1), (3, 1), (103, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103
private lemma prime_643 : Nat.Prime 643 := by
  refine prime_of_pratt 11 643 11 [(2, 1), (3, 1), (107, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107
private lemma prime_653 : Nat.Prime 653 := by
  refine prime_of_pratt 11 653 2 [(2, 2), (163, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_163
private lemma prime_839 : Nat.Prime 839 := by
  refine prime_of_pratt 11 839 11 [(2, 1), (419, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_419
private lemma prime_853 : Nat.Prime 853 := by
  refine prime_of_pratt 11 853 2 [(2, 2), (3, 1), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71
private lemma prime_857 : Nat.Prime 857 := by
  refine prime_of_pratt 11 857 3 [(2, 3), (107, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_107
private lemma prime_881 : Nat.Prime 881 := by
  refine prime_of_pratt 11 881 3 [(2, 4), (5, 1), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
private lemma prime_883 : Nat.Prime 883 := by
  refine prime_of_pratt 11 883 2 [(2, 1), (3, 2), (7, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
private lemma prime_947 : Nat.Prime 947 := by
  refine prime_of_pratt 11 947 2 [(2, 1), (11, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_43
private lemma prime_967 : Nat.Prime 967 := by
  refine prime_of_pratt 11 967 5 [(2, 1), (3, 1), (7, 1), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_23
private lemma prime_997 : Nat.Prime 997 := by
  refine prime_of_pratt 11 997 7 [(2, 2), (3, 1), (83, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
private lemma prime_1049 : Nat.Prime 1049 := by
  refine prime_of_pratt 12 1049 3 [(2, 3), (131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_131
private lemma prime_1229 : Nat.Prime 1229 := by
  refine prime_of_pratt 12 1229 2 [(2, 2), (307, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_307
private lemma prime_1279 : Nat.Prime 1279 := by
  refine prime_of_pratt 12 1279 3 [(2, 1), (3, 2), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71
private lemma prime_1993 : Nat.Prime 1993 := by
  refine prime_of_pratt 12 1993 5 [(2, 3), (3, 1), (83, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
private lemma prime_2053 : Nat.Prime 2053 := by
  refine prime_of_pratt 13 2053 2 [(2, 2), (3, 3), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
private lemma prime_2237 : Nat.Prime 2237 := by
  refine prime_of_pratt 13 2237 2 [(2, 2), (13, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_43
private lemma prime_2311 : Nat.Prime 2311 := by
  refine prime_of_pratt 13 2311 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
private lemma prime_2339 : Nat.Prime 2339 := by
  refine prime_of_pratt 13 2339 2 [(2, 1), (7, 1), (167, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_167
private lemma prime_2389 : Nat.Prime 2389 := by
  refine prime_of_pratt 13 2389 2 [(2, 2), (3, 1), (199, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_199
private lemma prime_2477 : Nat.Prime 2477 := by
  refine prime_of_pratt 13 2477 2 [(2, 2), (619, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_619
private lemma prime_2549 : Nat.Prime 2549 := by
  refine prime_of_pratt 13 2549 2 [(2, 2), (7, 2), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
private lemma prime_2659 : Nat.Prime 2659 := by
  refine prime_of_pratt 13 2659 2 [(2, 1), (3, 1), (443, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_443
private lemma prime_2791 : Nat.Prime 2791 := by
  refine prime_of_pratt 13 2791 6 [(2, 1), (3, 2), (5, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
private lemma prime_3319 : Nat.Prime 3319 := by
  refine prime_of_pratt 13 3319 6 [(2, 1), (3, 1), (7, 1), (79, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_79
private lemma prime_3413 : Nat.Prime 3413 := by
  refine prime_of_pratt 13 3413 2 [(2, 2), (853, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_853
private lemma prime_3989 : Nat.Prime 3989 := by
  refine prime_of_pratt 13 3989 2 [(2, 2), (997, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_997
private lemma prime_4273 : Nat.Prime 4273 := by
  refine prime_of_pratt 14 4273 5 [(2, 4), (3, 1), (89, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89
private lemma prime_4679 : Nat.Prime 4679 := by
  refine prime_of_pratt 14 4679 11 [(2, 1), (2339, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_2339
private lemma prime_5441 : Nat.Prime 5441 := by
  refine prime_of_pratt 14 5441 3 [(2, 6), (5, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
private lemma prime_5689 : Nat.Prime 5689 := by
  refine prime_of_pratt 14 5689 11 [(2, 3), (3, 2), (79, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
private lemma prime_5851 : Nat.Prime 5851 := by
  refine prime_of_pratt 14 5851 2 [(2, 1), (3, 2), (5, 2), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
private lemma prime_6359 : Nat.Prime 6359 := by
  refine prime_of_pratt 14 6359 13 [(2, 1), (11, 1), (17, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_17
private lemma prime_7577 : Nat.Prime 7577 := by
  refine prime_of_pratt 14 7577 3 [(2, 3), (947, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_947
private lemma prime_8969 : Nat.Prime 8969 := by
  refine prime_of_pratt 15 8969 3 [(2, 3), (19, 1), (59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_59
private lemma prime_9631 : Nat.Prime 9631 := by
  refine prime_of_pratt 15 9631 3 [(2, 1), (3, 2), (5, 1), (107, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_107
private lemma prime_12791 : Nat.Prime 12791 := by
  refine prime_of_pratt 15 12791 7 [(2, 1), (5, 1), (1279, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1279
private lemma prime_15511 : Nat.Prime 15511 := by
  refine prime_of_pratt 15 15511 3 [(2, 1), (3, 1), (5, 1), (11, 1), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_47
private lemma prime_16451 : Nat.Prime 16451 := by
  refine prime_of_pratt 16 16451 7 [(2, 1), (5, 2), (7, 1), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_47
private lemma prime_16747 : Nat.Prime 16747 := by
  refine prime_of_pratt 16 16747 2 [(2, 1), (3, 1), (2791, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2791
private lemma prime_17863 : Nat.Prime 17863 := by
  refine prime_of_pratt 16 17863 6 [(2, 1), (3, 1), (13, 1), (229, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_229
private lemma prime_17939 : Nat.Prime 17939 := by
  refine prime_of_pratt 16 17939 2 [(2, 1), (8969, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_8969
private lemma prime_20369 : Nat.Prime 20369 := by
  refine prime_of_pratt 16 20369 3 [(2, 4), (19, 1), (67, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_67
private lemma prime_20681 : Nat.Prime 20681 := by
  refine prime_of_pratt 16 20681 3 [(2, 3), (5, 1), (11, 1), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_47
private lemma prime_21401 : Nat.Prime 21401 := by
  refine prime_of_pratt 16 21401 3 [(2, 3), (5, 2), (107, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_107
private lemma prime_22853 : Nat.Prime 22853 := by
  refine prime_of_pratt 16 22853 2 [(2, 2), (29, 1), (197, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_197
private lemma prime_22907 : Nat.Prime 22907 := by
  refine prime_of_pratt 16 22907 5 [(2, 1), (13, 1), (881, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_881
private lemma prime_28351 : Nat.Prime 28351 := by
  refine prime_of_pratt 16 28351 6 [(2, 1), (3, 4), (5, 2), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
private lemma prime_31051 : Nat.Prime 31051 := by
  refine prime_of_pratt 16 31051 11 [(2, 1), (3, 3), (5, 2), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
private lemma prime_35107 : Nat.Prime 35107 := by
  refine prime_of_pratt 17 35107 2 [(2, 1), (3, 1), (5851, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5851
private lemma prime_35879 : Nat.Prime 35879 := by
  refine prime_of_pratt 17 35879 7 [(2, 1), (17939, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_17939
private lemma prime_39829 : Nat.Prime 39829 := by
  refine prime_of_pratt 17 39829 6 [(2, 2), (3, 1), (3319, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3319
private lemma prime_40961 : Nat.Prime 40961 := by
  refine prime_of_pratt 17 40961 3 [(2, 13), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_5
private lemma prime_43691 : Nat.Prime 43691 := by
  refine prime_of_pratt 17 43691 6 [(2, 1), (5, 1), (17, 1), (257, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_257
private lemma prime_51577 : Nat.Prime 51577 := by
  refine prime_of_pratt 17 51577 10 [(2, 3), (3, 1), (7, 1), (307, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_307
private lemma prime_76001 : Nat.Prime 76001 := by
  refine prime_of_pratt 18 76001 3 [(2, 5), (5, 3), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
private lemma prime_79657 : Nat.Prime 79657 := by
  refine prime_of_pratt 18 79657 5 [(2, 3), (3, 1), (3319, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3319
private lemma prime_108821 : Nat.Prime 108821 := by
  refine prime_of_pratt 18 108821 2 [(2, 2), (5, 1), (5441, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5441
private lemma prime_124087 : Nat.Prime 124087 := by
  refine prime_of_pratt 18 124087 3 [(2, 1), (3, 1), (20681, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_20681
private lemma prime_125711 : Nat.Prime 125711 := by
  refine prime_of_pratt 18 125711 11 [(2, 1), (5, 1), (13, 1), (967, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_967
private lemma prime_130261 : Nat.Prime 130261 := by
  refine prime_of_pratt 18 130261 7 [(2, 2), (3, 1), (5, 1), (13, 1), (167, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_167
private lemma prime_136537 : Nat.Prime 136537 := by
  refine prime_of_pratt 19 136537 5 [(2, 3), (3, 1), (5689, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5689
private lemma prime_174763 : Nat.Prime 174763 := by
  refine prime_of_pratt 19 174763 17 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_73
private lemma prime_180259 : Nat.Prime 180259 := by
  refine prime_of_pratt 19 180259 2 [(2, 1), (3, 1), (13, 1), (2311, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_2311
private lemma prime_190093 : Nat.Prime 190093 := by
  refine prime_of_pratt 19 190093 2 [(2, 2), (3, 1), (7, 1), (31, 1), (73, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_31
  · exact prime_73
private lemma prime_191969 : Nat.Prime 191969 := by
  refine prime_of_pratt 19 191969 3 [(2, 5), (7, 1), (857, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_857
private lemma prime_193723 : Nat.Prime 193723 := by
  refine prime_of_pratt 19 193723 2 [(2, 1), (3, 1), (83, 1), (389, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_389
private lemma prime_233993 : Nat.Prime 233993 := by
  refine prime_of_pratt 19 233993 3 [(2, 3), (11, 1), (2659, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_2659
private lemma prime_283511 : Nat.Prime 283511 := by
  refine prime_of_pratt 20 283511 13 [(2, 1), (5, 1), (28351, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_28351
private lemma prime_354839 : Nat.Prime 354839 := by
  refine prime_of_pratt 20 354839 7 [(2, 1), (11, 1), (127, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_127
private lemma prime_366211 : Nat.Prime 366211 := by
  refine prime_of_pratt 20 366211 2 [(2, 1), (3, 2), (5, 1), (13, 1), (313, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_313
private lemma prime_582499 : Nat.Prime 582499 := by
  refine prime_of_pratt 21 582499 2 [(2, 1), (3, 3), (7, 1), (23, 1), (67, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_23
  · exact prime_67
private lemma prime_709679 : Nat.Prime 709679 := by
  refine prime_of_pratt 21 709679 11 [(2, 1), (354839, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_354839
private lemma prime_770059 : Nat.Prime 770059 := by
  refine prime_of_pratt 21 770059 2 [(2, 1), (3, 2), (179, 1), (239, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_179
  · exact prime_239
private lemma prime_813217 : Nat.Prime 813217 := by
  refine prime_of_pratt 21 813217 7 [(2, 5), (3, 1), (43, 1), (197, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_197
private lemma prime_817897 : Nat.Prime 817897 := by
  refine prime_of_pratt 21 817897 13 [(2, 3), (3, 1), (53, 1), (643, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_643
private lemma prime_920167 : Nat.Prime 920167 := by
  refine prime_of_pratt 21 920167 10 [(2, 1), (3, 1), (13, 1), (47, 1), (251, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_47
  · exact prime_251
private lemma prime_1419359 : Nat.Prime 1419359 := by
  refine prime_of_pratt 22 1419359 7 [(2, 1), (709679, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_709679
private lemma prime_1588861 : Nat.Prime 1588861 := by
  refine prime_of_pratt 22 1588861 17 [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_97
private lemma prime_1679123 : Nat.Prime 1679123 := by
  refine prime_of_pratt 22 1679123 2 [(2, 1), (47, 1), (17863, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_17863
private lemma prime_1923013 : Nat.Prime 1923013 := by
  refine prime_of_pratt 22 1923013 5 [(2, 2), (3, 2), (7, 1), (13, 1), (587, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_587
private lemma prime_1974121 : Nat.Prime 1974121 := by
  refine prime_of_pratt 22 1974121 13 [(2, 3), (3, 1), (5, 1), (16451, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_16451
private lemma prime_2329997 : Nat.Prime 2329997 := by
  refine prime_of_pratt 23 2329997 2 [(2, 2), (582499, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_582499
private lemma prime_2539583 : Nat.Prime 2539583 := by
  refine prime_of_pratt 23 2539583 5 [(2, 1), (31, 1), (40961, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_40961
private lemma prime_2803939 : Nat.Prime 2803939 := by
  refine prime_of_pratt 23 2803939 3 [(2, 1), (3, 1), (557, 1), (839, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_557
  · exact prime_839
private lemma prime_4951393 : Nat.Prime 4951393 := by
  refine prime_of_pratt 24 4951393 5 [(2, 5), (3, 1), (51577, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_51577
private lemma prime_5521003 : Nat.Prime 5521003 := by
  refine prime_of_pratt 24 5521003 3 [(2, 1), (3, 1), (920167, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_920167
private lemma prime_6591799 : Nat.Prime 6591799 := by
  refine prime_of_pratt 24 6591799 6 [(2, 1), (3, 2), (366211, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_366211
private lemma prime_7826419 : Nat.Prime 7826419 := by
  refine prime_of_pratt 24 7826419 2 [(2, 1), (3, 2), (109, 1), (3989, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109
  · exact prime_3989
private lemma prime_28818989 : Nat.Prime 28818989 := by
  refine prime_of_pratt 26 28818989 2 [(2, 2), (11, 1), (103, 1), (6359, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_103
  · exact prime_6359
private lemma prime_29708359 : Nat.Prime 29708359 := by
  refine prime_of_pratt 26 29708359 3 [(2, 1), (3, 1), (4951393, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4951393
private lemma prime_32619959 : Nat.Prime 32619959 := by
  refine prime_of_pratt 26 32619959 11 [(2, 1), (7, 1), (2329997, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2329997
private lemma prime_33126019 : Nat.Prime 33126019 := by
  refine prime_of_pratt 26 33126019 3 [(2, 1), (3, 1), (5521003, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5521003
private lemma prime_36070621 : Nat.Prime 36070621 := by
  refine prime_of_pratt 27 36070621 2 [(2, 2), (3, 1), (5, 1), (47, 1), (12791, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_47
  · exact prime_12791
private lemma prime_292807127 : Nat.Prime 292807127 := by
  refine prime_of_pratt 30 292807127 5 [(2, 1), (179, 1), (817897, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_179
  · exact prime_817897
private lemma prime_326199589 : Nat.Prime 326199589 := by
  refine prime_of_pratt 30 326199589 2 [(2, 2), (3, 1), (11, 1), (13, 1), (190093, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_190093
private lemma prime_507052841 : Nat.Prime 507052841 := by
  refine prime_of_pratt 30 507052841 3 [(2, 3), (5, 1), (7, 1), (239, 1), (7577, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_239
  · exact prime_7577
private lemma prime_581523127 : Nat.Prime 581523127 := by
  refine prime_of_pratt 31 581523127 5 [(2, 1), (3, 1), (61, 1), (1588861, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_1588861
private lemma prime_658582577 : Nat.Prime 658582577 := by
  refine prime_of_pratt 31 658582577 3 [(2, 4), (29, 1), (1419359, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_1419359
private lemma prime_1591582393 : Nat.Prime 1591582393 := by
  refine prime_of_pratt 32 1591582393 5 [(2, 3), (3, 3), (43, 1), (349, 1), (491, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_349
  · exact prime_491
private lemma prime_2132605187 : Nat.Prime 2132605187 := by
  refine prime_of_pratt 32 2132605187 2 [(2, 1), (37, 1), (28818989, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_28818989
private lemma prime_2422885007 : Nat.Prime 2422885007 := by
  refine prime_of_pratt 33 2422885007 5 [(2, 1), (4273, 1), (283511, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_4273
  · exact prime_283511
private lemma prime_2607663271 : Nat.Prime 2607663271 := by
  refine prime_of_pratt 33 2607663271 6 [(2, 1), (3, 1), (5, 1), (31, 1), (2803939, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_2803939
private lemma prime_5764651549 : Nat.Prime 5764651549 := by
  refine prime_of_pratt 34 5764651549 2 [(2, 2), (3, 1), (2053, 1), (233993, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2053
  · exact prime_233993
private lemma prime_9894215369 : Nat.Prime 9894215369 := by
  refine prime_of_pratt 35 9894215369 3 [(2, 3), (487, 1), (2539583, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
  · exact prime_2
  · exact prime_487
  · exact prime_2539583
private lemma prime_45102350207 : Nat.Prime 45102350207 := by
  refine prime_of_pratt 37 45102350207 5 [(2, 1), (37, 1), (4679, 1), (130261, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_4679
  · exact prime_130261
private lemma prime_1804094008279 : Nat.Prime 1804094008279 := by
  refine prime_of_pratt 42 1804094008279 15 [(2, 1), (3, 1), (593, 1), (507052841, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_593
  · exact prime_507052841
private lemma prime_21052930491419 : Nat.Prime 21052930491419 := by
  refine prime_of_pratt 46 21052930491419 2 [(2, 1), (7, 2), (108821, 1), (1974121, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_108821
  · exact prime_1974121
private lemma prime_103051467498949 : Nat.Prime 103051467498949 := by
  refine prime_of_pratt 48 103051467498949 2 [(2, 2), (3, 1), (397, 1), (653, 1), (33126019, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_397
  · exact prime_653
  · exact prime_33126019
private lemma prime_124886209374733 : Nat.Prime 124886209374733 := by
  refine prime_of_pratt 48 124886209374733 2 [(2, 2), (3, 1), (13, 1), (307, 1), (2607663271, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_307
  · exact prime_2607663271
private lemma prime_257910510302261 : Nat.Prime 257910510302261 := by
  refine prime_of_pratt 49 257910510302261 2 [(2, 2), (5, 1), (2237, 1), (5764651549, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2237
  · exact prime_5764651549
private lemma prime_1236617609987387 : Nat.Prime 1236617609987387 := by
  refine prime_of_pratt 52 1236617609987387 2 [(2, 1), (11, 1), (191969, 1), (292807127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_191969
  · exact prime_292807127
private lemma prime_239599111611211483 : Nat.Prime 239599111611211483 := by
  refine prime_of_pratt 59 239599111611211483 2 [(2, 1), (3, 1), (13, 1), (3413, 1), (136537, 1), (6591799, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_3413
  · exact prime_136537
  · exact prime_6591799
private lemma prime_391308152573222861 : Nat.Prime 391308152573222861 := by
  refine prime_of_pratt 60 391308152573222861 2 [(2, 2), (5, 1), (29708359, 1), (658582577, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29708359
  · exact prime_658582577
private lemma prime_4143765919434556477 : Nat.Prime 4143765919434556477 := by
  refine prime_of_pratt 63 4143765919434556477 2 [(2, 2), (3, 1), (23, 1), (43, 1), (2389, 1), (76001, 1), (1923013, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_43
  · exact prime_2389
  · exact prime_76001
  · exact prime_1923013
private lemma prime_21052158321379946080684421 : Nat.Prime 21052158321379946080684421 := by
  refine prime_of_pratt 86 21052158321379946080684421 3 [(2, 2), (5, 1), (7, 1), (347, 1), (22853, 1), (7826419, 1), (2422885007, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_347
  · exact prime_22853
  · exact prime_7826419
  · exact prime_2422885007
private lemma prime_42104316642759892161368843 : Nat.Prime 42104316642759892161368843 := by
  refine prime_of_pratt 87 42104316642759892161368843 2 [(2, 1), (21052158321379946080684421, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · exact prime_2
  · exact prime_21052158321379946080684421
private lemma prime_21277092960456540077311938443 : Nat.Prime 21277092960456540077311938443 := by
  refine prime_of_pratt 96 21277092960456540077311938443 2 [(2, 1), (11, 1), (379, 1), (9894215369, 1), (257910510302261, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_379
  · exact prime_9894215369
  · exact prime_257910510302261
private lemma prime_4790111938187580867605236701672589 : Nat.Prime 4790111938187580867605236701672589 := by
  refine prime_of_pratt 113 4790111938187580867605236701672589 2 [(2, 2), (3, 1), (443, 1), (21401, 1), (42104316642759892161368843, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_443
  · exact prime_21401
  · exact prime_42104316642759892161368843
private lemma prime_126021754756267282721431236694402967 : Nat.Prime 126021754756267282721431236694402967 := by
  refine prime_of_pratt 118 126021754756267282721431236694402967 5 [(2, 1), (7, 1), (491, 1), (35879, 1), (2132605187, 1), (239599111611211483, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_491
  · exact prime_35879
  · exact prime_2132605187
  · exact prime_239599111611211483
private lemma prime_153283582022002587763367574453522847 : Nat.Prime 153283582022002587763367574453522847 := by
  refine prime_of_pratt 118 153283582022002587763367574453522847 3 [(2, 1), (3, 1), (20369, 1), (180259, 1), (1679123, 1), (4143765919434556477, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_20369
  · exact prime_180259
  · exact prime_1679123
  · exact prime_4143765919434556477

private lemma contradict_small_range {P : Finset ℕ} {A D M : ℕ}
    (hA_lo : 121 ≤ A) (hA_hi : A ≤ 128)
    (hD1 : 1 ≤ D) (hM_eq : M = 2 ^ (A + 7) + D)
    (hD_le : D ≤ 2 ^ (A - 121))
    (hM_mod2 : M % 2 = 1) (hM_mod3 : M % 3 = 0)
    (h17 : 17 ∉ P) (h23 : 23 ∉ P) (h137 : 137 ∉ P) (h547 : 547 ∉ P)
    (seed_mem : ∀ {p : ℕ}, p.Prime → 3 < p → p ∣ M → p ∈ P)
    (step_mem : ∀ {q r : ℕ}, q ∈ P → r.Prime → 3 < r → r ∣ q + 1 → r ∈ P)
    (kill_dvd7_M : 7 ∣ M → False)
    (kill_dvd81_M : 3 ^ 4 ∣ M → False)
    (kill_sq_M : ∀ {p : ℕ}, p.Prime → 3 < p → p ^ 2 ∣ M → False)
    (kill_dvd7 : ∀ {p : ℕ}, p ∈ P → p ≠ 13 → 7 ∣ p + 1 → False)
    (kill_dvd27 : ∀ {p : ℕ}, p ∈ P → p ≠ 5 → p ≠ 11 → 3 ^ 3 ∣ p + 1 → False)
    (kill_rsq : ∀ {p r : ℕ}, p ∈ P → r.Prime → 3 < r → r ^ 2 ∣ p + 1 → False) :
    False := by
  have hmod6 := mod_six_of_odd_dvd3 (by omega : 1 ≤ A + 7) hM_eq hM_mod2 hM_mod3
  interval_cases A
  · -- A = 121, T = 128
    have hD_bd : D ≤ 1 := hD_le.trans (by decide)
    have hD_rem : D % 6 = 5 := hmod6.1 (by decide)
    omega
  · -- A = 122, T = 129
    have hD_bd : D ≤ 2 := hD_le.trans (by decide)
    have hD_rem : D % 6 = 1 := hmod6.2 (by decide)
    have hD_eq : D = 1 := by omega
    have hM_val : M = 680564733841876926926749214863536422913 := by rw [hM_eq, hD_eq]; decide +kernel
    have hc0 : 1591582393 ∈ P := seed_mem prime_1591582393 (by decide +kernel) ⟨427602577683125278784577013641, by rw [hM_val]; decide +kernel⟩
    have hc1 : 419 ∈ P := step_mem hc0 prime_419 (by decide +kernel) ⟨3798526, by decide +kernel⟩
    exact kill_dvd7 hc1 (by decide +kernel) ⟨60, by decide +kernel⟩
  · -- A = 123, T = 130
    have hD_bd : D ≤ 4 := hD_le.trans (by decide)
    have hD_rem : D % 6 = 5 := hmod6.1 (by decide)
    omega
  · -- A = 124, T = 131
    have hD_bd : D ≤ 8 := hD_le.trans (by decide)
    have hD_rem : D % 6 = 1 := hmod6.2 (by decide)
    obtain ⟨k, hD_k⟩ : ∃ k : ℕ, D = 6 * k + 1 := ⟨D / 6, by omega⟩
    have hk_le : k ≤ 1 := by omega
    interval_cases k
    · have hD_eq : D = 1 := by omega
      have hM_val : M = 2722258935367507707706996859454145691649 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 1049 ∈ P := seed_mem prime_1049 (by decide +kernel) ⟨2595099080426604106489034184417679401, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd7 hc0 (by decide +kernel) ⟨150, by decide +kernel⟩
    · have hD_eq : D = 7 := by omega
      have hM_val : M = 2722258935367507707706996859454145691655 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 83 ∈ P := seed_mem prime_83 (by decide +kernel) ⟨32798300426114550695265022403061996285, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd7 hc0 (by decide +kernel) ⟨12, by decide +kernel⟩
  · -- A = 125, T = 132
    have hD_bd : D ≤ 16 := hD_le.trans (by decide)
    have hD_rem : D % 6 = 5 := hmod6.1 (by decide)
    obtain ⟨k, hD_k⟩ : ∃ k : ℕ, D = 6 * k + 5 := ⟨D / 6, by omega⟩
    have hk_le : k ≤ 1 := by omega
    interval_cases k
    · have hD_eq : D = 5 := by omega
      have hM_val : M = 5444517870735015415413993718908291383301 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 126021754756267282721431236694402967 ∈ P := seed_mem prime_126021754756267282721431236694402967 (by decide +kernel) ⟨43203, by rw [hM_val]; decide +kernel⟩
      have hc1 : 813217 ∈ P := step_mem hc0 prime_813217 (by decide +kernel) ⟨154966945792165292562048305304, by decide +kernel⟩
      exact kill_dvd7 hc1 (by decide +kernel) ⟨116174, by decide +kernel⟩
    · have hD_eq : D = 11 := by omega
      have hM_val : M = 5444517870735015415413993718908291383307 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 1236617609987387 ∈ P := seed_mem prime_1236617609987387 (by decide +kernel) ⟨4402749747992467370722161, by rw [hM_val]; decide +kernel⟩
      have hc1 : 103051467498949 ∈ P := step_mem hc0 prime_103051467498949 (by decide +kernel) ⟨12, by decide +kernel⟩
      exact kill_rsq hc1 prime_5 (by decide +kernel) ⟨4122058699958, by decide +kernel⟩
  · -- A = 126, T = 133
    have hD_bd : D ≤ 32 := hD_le.trans (by decide)
    have hD_rem : D % 6 = 1 := hmod6.2 (by decide)
    obtain ⟨k, hD_k⟩ : ∃ k : ℕ, D = 6 * k + 1 := ⟨D / 6, by omega⟩
    have hk_le : k ≤ 5 := by omega
    interval_cases k
    · have hD_eq : D = 1 := by omega
      have hM_val : M = 10889035741470030830827987437816582766593 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 174763 ∈ P := seed_mem prime_174763 (by decide +kernel) ⟨62307443460400833304692569009553411, by rw [hM_val]; decide +kernel⟩
      have hc1 : 43691 ∈ P := step_mem hc0 prime_43691 (by decide +kernel) ⟨4, by decide +kernel⟩
      have hc2 : 331 ∈ P := step_mem hc1 prime_331 (by decide +kernel) ⟨132, by decide +kernel⟩
      have hc3 : 83 ∈ P := step_mem hc2 prime_83 (by decide +kernel) ⟨4, by decide +kernel⟩
      exact kill_dvd7 hc3 (by decide +kernel) ⟨12, by decide +kernel⟩
    · have hD_eq : D = 7 := by omega
      have hM_val : M = 10889035741470030830827987437816582766599 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 2477 ∈ P := seed_mem prime_2477 (by decide +kernel) ⟨4396058030468320884468303366094704387, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd7 hc0 (by decide +kernel) ⟨354, by decide +kernel⟩
    · have hD_eq : D = 13 := by omega
      have hM_val : M = 10889035741470030830827987437816582766605 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 139 ∈ P := seed_mem prime_139 (by decide +kernel) ⟨78338386629280797344086240559831530695, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd7 hc0 (by decide +kernel) ⟨20, by decide +kernel⟩
    · have hD_eq : D = 19 := by omega
      have hM_val : M = 10889035741470030830827987437816582766611 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_dvd7_M ⟨1555576534495718690118283919688083252373, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 25 := by omega
      have hM_val : M = 10889035741470030830827987437816582766617 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 79657 ∈ P := seed_mem prime_79657 (by decide +kernel) ⟨136699043919178864768042826591719281, by rw [hM_val]; decide +kernel⟩
      have hc1 : 39829 ∈ P := step_mem hc0 prime_39829 (by decide +kernel) ⟨2, by decide +kernel⟩
      exact kill_dvd7 hc1 (by decide +kernel) ⟨5690, by decide +kernel⟩
    · have hD_eq : D = 31 := by omega
      have hM_val : M = 10889035741470030830827987437816582766623 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 593 ∈ P := seed_mem prime_593 (by decide +kernel) ⟨18362623510067505616910602761916665711, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd27 hc0 (by decide +kernel) (by decide +kernel) ⟨22, by decide +kernel⟩
  · -- A = 127, T = 134
    have hD_bd : D ≤ 64 := hD_le.trans (by decide)
    have hD_rem : D % 6 = 5 := hmod6.1 (by decide)
    obtain ⟨k, hD_k⟩ : ∃ k : ℕ, D = 6 * k + 5 := ⟨D / 6, by omega⟩
    have hk_le : k ≤ 9 := by omega
    interval_cases k
    · have hD_eq : D = 5 := by omega
      have hM_val : M = 21778071482940061661655974875633165533189 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 391308152573222861 ∈ P := seed_mem prime_391308152573222861 (by decide +kernel) ⟨55654530425007891233049, by rw [hM_val]; decide +kernel⟩
      have hc1 : 17 ∈ P := step_mem hc0 prime_17 (by decide +kernel) ⟨23018126621954286, by decide +kernel⟩
      exact h17 hc1
    · have hD_eq : D = 11 := by omega
      have hM_val : M = 21778071482940061661655974875633165533195 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 36070621 ∈ P := seed_mem prime_36070621 (by decide +kernel) ⟨603762033454873473391433290700295, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd7 hc0 (by decide +kernel) ⟨5152946, by decide +kernel⟩
    · have hD_eq : D = 17 := by omega
      have hM_val : M = 21778071482940061661655974875633165533201 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_dvd7_M ⟨3111153068991437380236567839376166504743, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 23 := by omega
      have hM_val : M = 21778071482940061661655974875633165533207 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 883 ∈ P := seed_mem prime_883 (by decide +kernel) ⟨24663727613748654203460900198905057229, by rw [hM_val]; decide +kernel⟩
      have hc1 : 17 ∈ P := step_mem hc0 prime_17 (by decide +kernel) ⟨52, by decide +kernel⟩
      exact h17 hc1
    · have hD_eq : D = 29 := by omega
      have hM_val : M = 21778071482940061661655974875633165533213 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 581523127 ∈ P := seed_mem prime_581523127 (by decide +kernel) ⟨37450052236598427944648149609419, by rw [hM_val]; decide +kernel⟩
      have hc1 : 31051 ∈ P := step_mem hc0 prime_31051 (by decide +kernel) ⟨18728, by decide +kernel⟩
      exact kill_dvd7 hc1 (by decide +kernel) ⟨4436, by decide +kernel⟩
    · have hD_eq : D = 35 := by omega
      have hM_val : M = 21778071482940061661655974875633165533219 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 153283582022002587763367574453522847 ∈ P := seed_mem prime_153283582022002587763367574453522847 (by decide +kernel) ⟨142077, by rw [hM_val]; decide +kernel⟩
      have hc1 : 4790111938187580867605236701672589 ∈ P := step_mem hc0 prime_4790111938187580867605236701672589 (by decide +kernel) ⟨32, by decide +kernel⟩
      have hc2 : 21277092960456540077311938443 ∈ P := step_mem hc1 prime_21277092960456540077311938443 (by decide +kernel) ⟨225130, by decide +kernel⟩
      have hc3 : 9631 ∈ P := step_mem hc2 prime_9631 (by decide +kernel) ⟨2209229878564691109678324, by decide +kernel⟩
      exact kill_dvd7 hc3 (by decide +kernel) ⟨1376, by decide +kernel⟩
    · have hD_eq : D = 41 := by omega
      have hM_val : M = 21778071482940061661655974875633165533225 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_dvd81_M ⟨268865080036297057551308331797940315225, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 47 := by omega
      have hM_val : M = 21778071482940061661655974875633165533231 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 22907 ∈ P := seed_mem prime_22907 (by decide +kernel) ⟨950716876192432953318023961043923933, by rw [hM_val]; decide +kernel⟩
      have hc1 : 23 ∈ P := step_mem hc0 prime_23 (by decide +kernel) ⟨996, by decide +kernel⟩
      exact h23 hc1
    · have hD_eq : D = 53 := by omega
      have hM_val : M = 21778071482940061661655974875633165533237 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 193723 ∈ P := seed_mem prime_193723 (by decide +kernel) ⟨112418615667422359046968996327917519, by rw [hM_val]; decide +kernel⟩
      have hc1 : 2549 ∈ P := step_mem hc0 prime_2549 (by decide +kernel) ⟨76, by decide +kernel⟩
      exact kill_rsq hc1 prime_5 (by decide +kernel) ⟨102, by decide +kernel⟩
    · have hD_eq : D = 59 := by omega
      have hM_val : M = 21778071482940061661655974875633165533243 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_dvd7_M ⟨3111153068991437380236567839376166504749, by rw [hM_val]; decide +kernel⟩
  · -- A = 128, T = 135
    have hD_bd : D ≤ 128 := hD_le.trans (by decide)
    have hD_rem : D % 6 = 1 := hmod6.2 (by decide)
    obtain ⟨k, hD_k⟩ : ∃ k : ℕ, D = 6 * k + 1 := ⟨D / 6, by omega⟩
    have hk_le : k ≤ 21 := by omega
    interval_cases k
    · have hD_eq : D = 1 := by omega
      have hM_val : M = 43556142965880123323311949751266331066369 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_dvd81_M ⟨537730160072594115102616663595880630449, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 7 := by omega
      have hM_val : M = 43556142965880123323311949751266331066375 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_sq_M prime_5 (by decide +kernel) ⟨1742245718635204932932477990050653242655, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 13 := by omega
      have hM_val : M = 43556142965880123323311949751266331066381 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_dvd7_M ⟨6222306137982874760473135678752333009483, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 19 := by omega
      have hM_val : M = 43556142965880123323311949751266331066387 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 326199589 ∈ P := seed_mem prime_326199589 (by decide +kernel) ⟨133526051027244314901058780154583, by rw [hM_val]; decide +kernel⟩
      have hc1 : 32619959 ∈ P := step_mem hc0 prime_32619959 (by decide +kernel) ⟨10, by decide +kernel⟩
      exact kill_rsq hc1 prime_19 (by decide +kernel) ⟨90360, by decide +kernel⟩
    · have hD_eq : D = 25 := by omega
      have hM_val : M = 43556142965880123323311949751266331066393 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 17 ∈ P := seed_mem prime_17 (by decide +kernel) ⟨2562126056816477842547761750074490062729, by rw [hM_val]; decide +kernel⟩
      exact h17 hc0
    · have hD_eq : D = 31 := by omega
      have hM_val : M = 43556142965880123323311949751266331066399 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 35107 ∈ P := seed_mem prime_35107 (by decide +kernel) ⟨1240668327281742197376931943807967957, by rw [hM_val]; decide +kernel⟩
      have hc1 : 67 ∈ P := step_mem hc0 prime_67 (by decide +kernel) ⟨524, by decide +kernel⟩
      have hc2 : 17 ∈ P := step_mem hc1 prime_17 (by decide +kernel) ⟨4, by decide +kernel⟩
      exact h17 hc2
    · have hD_eq : D = 37 := by omega
      have hM_val : M = 43556142965880123323311949751266331066405 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 1804094008279 ∈ P := seed_mem prime_1804094008279 (by decide +kernel) ⟨24142945304402475230317188195, by rw [hM_val]; decide +kernel⟩
      have hc1 : 45102350207 ∈ P := step_mem hc0 prime_45102350207 (by decide +kernel) ⟨40, by decide +kernel⟩
      have hc2 : 17 ∈ P := step_mem hc1 prime_17 (by decide +kernel) ⟨2653079424, by decide +kernel⟩
      exact h17 hc2
    · have hD_eq : D = 43 := by omega
      have hM_val : M = 43556142965880123323311949751266331066411 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 1993 ∈ P := seed_mem prime_1993 (by decide +kernel) ⟨21854562451520383002163547291152198227, by rw [hM_val]; decide +kernel⟩
      have hc1 : 997 ∈ P := step_mem hc0 prime_997 (by decide +kernel) ⟨2, by decide +kernel⟩
      have hc2 : 499 ∈ P := step_mem hc1 prime_499 (by decide +kernel) ⟨2, by decide +kernel⟩
      exact kill_rsq hc2 prime_5 (by decide +kernel) ⟨20, by decide +kernel⟩
    · have hD_eq : D = 49 := by omega
      have hM_val : M = 43556142965880123323311949751266331066417 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 21052930491419 ∈ P := seed_mem prime_21052930491419 (by decide +kernel) ⟨2068887416107379741786036643, by rw [hM_val]; decide +kernel⟩
      have hc1 : 124087 ∈ P := step_mem hc0 prime_124087 (by decide +kernel) ⟨169662660, by decide +kernel⟩
      have hc2 : 15511 ∈ P := step_mem hc1 prime_15511 (by decide +kernel) ⟨8, by decide +kernel⟩
      exact kill_dvd7 hc2 (by decide +kernel) ⟨2216, by decide +kernel⟩
    · have hD_eq : D = 55 := by omega
      have hM_val : M = 43556142965880123323311949751266331066423 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_dvd7_M ⟨6222306137982874760473135678752333009489, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 61 := by omega
      have hM_val : M = 43556142965880123323311949751266331066429 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 23 ∈ P := seed_mem prime_23 (by decide +kernel) ⟨1893745346342614057535302163098536133323, by rw [hM_val]; decide +kernel⟩
      exact h23 hc0
    · have hD_eq : D = 67 := by omega
      have hM_val : M = 43556142965880123323311949751266331066435 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 967 ∈ P := seed_mem prime_967 (by decide +kernel) ⟨45042547017456177169919286195725264805, by rw [hM_val]; decide +kernel⟩
      exact kill_rsq hc0 prime_11 (by decide +kernel) ⟨8, by decide +kernel⟩
    · have hD_eq : D = 73 := by omega
      have hM_val : M = 43556142965880123323311949751266331066441 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 41 ∈ P := seed_mem prime_41 (by decide +kernel) ⟨1062344950387320081056389018323569050401, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd7 hc0 (by decide +kernel) ⟨6, by decide +kernel⟩
    · have hD_eq : D = 79 := by omega
      have hM_val : M = 43556142965880123323311949751266331066447 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 97 ∈ P := seed_mem prime_97 (by decide +kernel) ⟨449032401710104364157855152074910629551, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd7 hc0 (by decide +kernel) ⟨14, by decide +kernel⟩
    · have hD_eq : D = 85 := by omega
      have hM_val : M = 43556142965880123323311949751266331066453 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 53 ∈ P := seed_mem prime_53 (by decide +kernel) ⟨821814018224153270251168863231440208801, by rw [hM_val]; decide +kernel⟩
      exact kill_dvd27 hc0 (by decide +kernel) (by decide +kernel) ⟨2, by decide +kernel⟩
    · have hD_eq : D = 91 := by omega
      have hM_val : M = 43556142965880123323311949751266331066459 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 16747 ∈ P := seed_mem prime_16747 (by decide +kernel) ⟨2600832564989557731134647981803686097, by rw [hM_val]; decide +kernel⟩
      have hc1 : 53 ∈ P := step_mem hc0 prime_53 (by decide +kernel) ⟨316, by decide +kernel⟩
      exact kill_dvd27 hc1 (by decide +kernel) (by decide +kernel) ⟨2, by decide +kernel⟩
    · have hD_eq : D = 97 := by omega
      have hM_val : M = 43556142965880123323311949751266331066465 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_dvd7_M ⟨6222306137982874760473135678752333009495, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 103 := by omega
      have hM_val : M = 43556142965880123323311949751266331066471 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 1229 ∈ P := seed_mem prime_1229 (by decide +kernel) ⟨35440311607713688627593124289069431299, by rw [hM_val]; decide +kernel⟩
      have hc1 : 41 ∈ P := step_mem hc0 prime_41 (by decide +kernel) ⟨30, by decide +kernel⟩
      exact kill_dvd7 hc1 (by decide +kernel) ⟨6, by decide +kernel⟩
    · have hD_eq : D = 109 := by omega
      have hM_val : M = 43556142965880123323311949751266331066477 := by rw [hM_eq, hD_eq]; decide +kernel
      exact kill_sq_M prime_13 (by decide +kernel) ⟨257728656602840966410129880185007876133, by rw [hM_val]; decide +kernel⟩
    · have hD_eq : D = 115 := by omega
      have hM_val : M = 43556142965880123323311949751266331066483 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 124886209374733 ∈ P := seed_mem prime_124886209374733 (by decide +kernel) ⟨348766634714532458878874751, by rw [hM_val]; decide +kernel⟩
      have hc1 : 125711 ∈ P := step_mem hc0 prime_125711 (by decide +kernel) ⟨993438994, by decide +kernel⟩
      exact kill_dvd27 hc1 (by decide +kernel) (by decide +kernel) ⟨4656, by decide +kernel⟩
    · have hD_eq : D = 121 := by omega
      have hM_val : M = 43556142965880123323311949751266331066489 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 770059 ∈ P := seed_mem prime_770059 (by decide +kernel) ⟨56562085458231282698224356511989771, by rw [hM_val]; decide +kernel⟩
      have hc1 : 139 ∈ P := step_mem hc0 prime_139 (by decide +kernel) ⟨5540, by decide +kernel⟩
      exact kill_dvd7 hc1 (by decide +kernel) ⟨20, by decide +kernel⟩
    · have hD_eq : D = 127 := by omega
      have hM_val : M = 43556142965880123323311949751266331066495 := by rw [hM_eq, hD_eq]; decide +kernel
      have hc0 : 17 ∈ P := seed_mem prime_17 (by decide +kernel) ⟨2562126056816477842547761750074490062735, by rw [hM_val]; decide +kernel⟩
      exact h17 hc0

private theorem main_H1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro P hP hB4 hlab h23 h137 h547 h5 h7 h11 h13 h17 hA128 hSK
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  have hA_le : A ≤ 128 := hA128
  have hB_le : B ≤ 4 := hB4
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
  let D := M - 2 ^ (A + 7)
  have hcan := cancel_SK_and_gap hP hB4 hlab
  dsimp only at hcan
  obtain ⟨hM_gt, hD1, hM_eq⟩ := hcan.1 hSK
  apply hcan.2 hSK
  change 2 ^ (A + 7) < 2 ^ 128 * D
  by_cases hA_low : A ≤ 120
  · have hpow : 2 ^ (A + 7) < 2 ^ 128 :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hmul : 2 ^ 128 ≤ 2 ^ 128 * D := Nat.le_mul_of_pos_right _ hD1
    omega
  · by_contra hnot
    have hbad : 2 ^ 128 * D ≤ 2 ^ (A + 7) := by omega
    have hleafP : leaf ⊆ P := filter_subset _ P
    have hM_pos : 0 < M := Nat.mul_pos (three_pow_pos (5 - B))
      (prod_pos fun q hq => by have := (hP q (hleafP hq)).2; omega)
    have hM_fac : ∀ p : ℕ, p.Prime → 3 < p → M.factorization p = if p ∈ leaf then 1 else 0 := by
      intro p hp hp3
      have h3pos : 0 < 3 ^ (5 - B) := three_pow_pos (5 - B)
      have hLpos : 0 < ∏ q ∈ leaf, q := prod_pos fun q hq => by
        have := (hP q (hleafP hq)).2; omega
      dsimp only [M]
      rw [Nat.factorization_mul h3pos.ne' hLpos.ne', Finsupp.add_apply,
        Nat.prime_three.factorization_pow,
        factorization_prod_primes (fun q hq => (hP q (hleafP hq)).1) p]
      have h3ne : (3 : ℕ) ≠ p := by omega
      have hs3 : (Finsupp.single 3 (5 - B)) p = 0 := by simp [h3ne]
      rw [hs3, zero_add]
    have hM_odd : Odd M := by
      dsimp only [M]
      refine Odd.mul (Odd.pow ⟨1, rfl⟩) ?_
      refine Finset.prod_induction (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) ⟨0, rfl⟩ ?_
      intro q hq
      exact (hP q (hleafP hq)).1.odd_of_ne_two (by have := (hP q (hleafP hq)).2; omega)
    have hM_mod2 : M % 2 = 1 := by
      obtain ⟨k, hk⟩ := hM_odd
      omega
    have hM_dvd3 : 3 ∣ M := by
      dsimp only [M]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 5 - B ≠ 0)
      rw [hm, pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right 3 _) _
    have hM_mod3 : M % 3 = 0 := by
      obtain ⟨c, hc⟩ := hM_dvd3
      omega
    have hB2 : 2 ≤ B := by
      have h1 := Finset.add_sum_erase P (fun p : ℕ => (p + 1).factorization 3) h5
      have h11' : 11 ∈ P.erase 5 := mem_erase.mpr ⟨by decide, h11⟩
      have h2 := Finset.add_sum_erase (P.erase 5) (fun p : ℕ => (p + 1).factorization 3) h11'
      have hf5 : 0 < (5 + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by decide) ⟨2, by decide⟩
      have hf11 : 0 < (11 + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by decide) ⟨4, by decide⟩
      dsimp only [B]
      omega
    have seed_mem : ∀ {p : ℕ}, p.Prime → 3 < p → p ∣ M → p ∈ P := by
      intro p hp hp3 hpd
      have hpos := hp.factorization_pos_of_dvd hM_pos.ne' hpd
      rw [hM_fac p hp hp3] at hpos
      by_cases hpl : p ∈ leaf
      · exact hleafP hpl
      · rw [if_neg hpl] at hpos; omega
    have step_mem : ∀ {q r : ℕ}, q ∈ P → r.Prime → 3 < r → r ∣ q + 1 → r ∈ P := by
      intro q r hq hr hr3 hd
      by_contra no
      have cap := hlab r hr3
      rw [if_neg no] at cap
      have low := single_le_sum (f := fun p : ℕ => (p + 1).factorization r)
        (fun _ _ => Nat.zero_le _) hq
      have := hr.factorization_pos_of_dvd (by omega : q + 1 ≠ 0) hd
      omega
    have kill_dvd7_M : 7 ∣ M → False := by
      intro hd7
      have h7p : (7 : ℕ).Prime := by norm_num
      have hpos := h7p.factorization_pos_of_dvd hM_pos.ne' hd7
      rw [hM_fac 7 h7p (by decide)] at hpos
      by_cases h7l : 7 ∈ leaf
      · exact (mem_filter.mp h7l).2 13 h13 ⟨2, by decide⟩
      · rw [if_neg h7l] at hpos; omega
    have kill_dvd81_M : 3 ^ 4 ∣ M → False := by
      intro hd81
      have h3pos : 0 < 3 ^ (5 - B) := three_pow_pos (5 - B)
      have hLpos : 0 < ∏ q ∈ leaf, q := prod_pos fun q hq => by
        have := (hP q (hleafP hq)).2; omega
      have h3not : 3 ∉ leaf := fun h => by have := (hP 3 (hleafP h)).2; omega
      have hM3 : M.factorization 3 = 5 - B := by
        dsimp only [M]
        rw [Nat.factorization_mul h3pos.ne' hLpos.ne', Finsupp.add_apply,
          Nat.prime_three.factorization_pow,
          factorization_prod_primes (fun q hq => (hP q (hleafP hq)).1) 3]
        simp [h3not]
      have h81 : 4 ≤ M.factorization 3 :=
        le_factorization_of_pow_dvd Nat.prime_three hM_pos.ne' hd81
      omega
    have kill_sq_M : ∀ {p : ℕ}, p.Prime → 3 < p → p ^ 2 ∣ M → False := by
      intro p hp hp3 hsq
      have h2 := le_factorization_of_pow_dvd hp hM_pos.ne' hsq
      rw [hM_fac p hp hp3] at h2
      split_ifs at h2 <;> omega
    have kill_dvd7 : ∀ {p : ℕ}, p ∈ P → p ≠ 13 → 7 ∣ p + 1 → False := by
      intro p hp hp13 hd7
      have h7p : (7 : ℕ).Prime := by norm_num
      have hcap := hlab 7 (by decide)
      rw [if_pos h7] at hcap
      have h1 := Finset.add_sum_erase P (fun x : ℕ => (x + 1).factorization 7) h13
      have hp' : p ∈ P.erase 13 := mem_erase.mpr ⟨hp13, hp⟩
      have h2 := Finset.add_sum_erase (P.erase 13) (fun x : ℕ => (x + 1).factorization 7) hp'
      have hf13 : 0 < (13 + 1).factorization 7 :=
        h7p.factorization_pos_of_dvd (by decide) ⟨2, by decide⟩
      have hfp : 0 < (p + 1).factorization 7 :=
        h7p.factorization_pos_of_dvd (by omega) hd7
      omega
    have kill_dvd27 : ∀ {p : ℕ}, p ∈ P → p ≠ 5 → p ≠ 11 → 3 ^ 3 ∣ p + 1 → False := by
      intro p hp hp5 hp11 hd27
      have h1 := Finset.add_sum_erase P (fun x : ℕ => (x + 1).factorization 3) h5
      have h11' : 11 ∈ P.erase 5 := mem_erase.mpr ⟨by decide, h11⟩
      have h2 := Finset.add_sum_erase (P.erase 5) (fun x : ℕ => (x + 1).factorization 3) h11'
      have hp' : p ∈ (P.erase 5).erase 11 :=
        mem_erase.mpr ⟨hp11, mem_erase.mpr ⟨hp5, hp⟩⟩
      have h3 := Finset.add_sum_erase ((P.erase 5).erase 11)
        (fun x : ℕ => (x + 1).factorization 3) hp'
      have hf5 : 0 < (5 + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by decide) ⟨2, by decide⟩
      have hf11 : 0 < (11 + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by decide) ⟨4, by decide⟩
      have hfp : 3 ≤ (p + 1).factorization 3 :=
        le_factorization_of_pow_dvd Nat.prime_three (by omega) hd27
      omega
    have kill_rsq : ∀ {p r : ℕ}, p ∈ P → r.Prime → 3 < r → r ^ 2 ∣ p + 1 → False := by
      intro p r hp hr hr3 hsq
      have hcap := hlab r hr3
      have hle := single_le_sum (f := fun x : ℕ => (x + 1).factorization r)
        (fun _ _ => Nat.zero_le _) hp
      have h2 : 2 ≤ (p + 1).factorization r :=
        le_factorization_of_pow_dvd hr (by omega) hsq
      split_ifs at hcap <;> omega
    exact contradict_small_range (by omega) hA_le hD1 hM_eq (D_le_two_pow (by omega) hbad)
      hM_mod2 hM_mod3 h17 h23 h137 h547 seed_mem step_mem kill_dvd7_M kill_dvd81_M
      kill_sq_M kill_dvd7 kill_dvd27 kill_rsq

end OMA.Erdos1052_H1_Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R2.H1 :=
  OMA.Erdos1052_H1_Proof.main_H1
