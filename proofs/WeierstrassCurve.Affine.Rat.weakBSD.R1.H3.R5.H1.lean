import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5
import Mathlib

namespace WeakBSD_R1_H3_R5_H1_Proof

open Polynomial ArithmeticFunction Filter NumberField IsDedekindDomain
open scoped Classical BigOperators Function

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-! ### Part 0: Small self-contained polynomial and finite-product helpers -/

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, ih]

private lemma poly_eval_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

private lemma poly_iterate_derivative_add {R : Type*} [Semiring R] (p q : R[X]) :
    ∀ r : ℕ, derivative^[r] (p + q) = derivative^[r] p + derivative^[r] q := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma poly_natDegree_C_mul_X_le {R : Type*} [Semiring R] (a : R) :
    (C a * (X : R[X])).natDegree ≤ 1 :=
  (natDegree_C_mul_le a X).trans natDegree_X_le

private lemma poly_natDegree_X_sub_C {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ((X - C x : (ZMod p)[X])).natDegree = 1 := by
  have hc1 : ((X - C x : (ZMod p)[X])).coeff 1 = 1 := by
    simp [coeff_sub, coeff_X, coeff_C]
  exact le_antisymm (natDegree_X_sub_C_le x)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; exact one_ne_zero))

private lemma finset_abs_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, abs_mul, ih]

private lemma nat_lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma real_le_of_pow_four_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hsq : b ^ 2 < a ^ 2 := by nlinarith
  nlinarith [sq_nonneg a, sq_nonneg b]

/-! ### Part 1: Recurrence and coefficient growth for quadratic Euler factors -/

private lemma quad_poly_coeff (a b : ℤ) (j : ℕ) :
    ((1 - C a * X + C b * X ^ 2 : ℤ[X])).coeff j =
      if j = 0 then 1 else if j = 1 then -a else if j = 2 then b else 0 := by
  have h1 : ((1 : ℤ[X]) - C a * X + C b * X ^ 2).coeff j =
      (1 : ℤ[X]).coeff j - (C a * X).coeff j + (C b * X ^ 2).coeff j := by
    rw [coeff_add, coeff_sub]
  rw [h1]
  rcases j with _ | _ | _ | j
  · simp [coeff_one, coeff_C_mul, coeff_X]
  · simp [coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  · simp [coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  · simp [coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]

private lemma invOfUnit_quad_recurrence (a b : ℤ) :
    let P : ℤ[X] := 1 - C a * X + C b * X ^ 2
    let g : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - b * PowerSeries.coeff k g := by
  intro P g
  have hconst : PowerSeries.constantCoeff (P : PowerSeries ℤ) = ((1 : ℤˣ) : ℤ) := by
    rw [Polynomial.constantCoeff_coe]
    simpa [P] using quad_poly_coeff a b 0
  have hmul : (P : PowerSeries ℤ) * g = 1 := PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 hconst
  have hc0 : PowerSeries.coeff 0 g = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_pos rfl] at h
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [h0, Finset.sum_singleton, Polynomial.coeff_coe] at h
    have hp0 : P.coeff 0 = 1 := by simpa [P] using quad_poly_coeff a b 0
    rw [hp0, one_mul] at h
    exact h
  have hc1 : PowerSeries.coeff 1 g = a := by
    have h := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : (1 : ℕ) ≠ 0)] at h
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    have hne01 : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by simp
    rw [h1, Finset.sum_pair hne01, Polynomial.coeff_coe, Polynomial.coeff_coe] at h
    have hp0 : P.coeff 0 = 1 := by simpa [P] using quad_poly_coeff a b 0
    have hp1 : P.coeff 1 = -a := by simpa [P] using quad_poly_coeff a b 1
    rw [hp0, hp1, hc0] at h
    linarith
  refine ⟨hc0, hc1, fun k => ?_⟩
  have h := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : k + 2 ≠ 0)] at h
  let s3 : Finset (ℕ × ℕ) := {(0, k + 2), (1, k + 1), (2, k)}
  have hsub : s3 ⊆ Finset.antidiagonal (k + 2) := by
    intro x hx
    simp only [s3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Finset.mem_antidiagonal] <;> omega
  have hzero : ∀ x ∈ Finset.antidiagonal (k + 2), x ∉ s3 →
      PowerSeries.coeff x.1 (P : PowerSeries ℤ) * PowerSeries.coeff x.2 g = 0 := by
    intro x hx hnx
    rw [Polynomial.coeff_coe]
    have hxsum : x.1 + x.2 = k + 2 := Finset.mem_antidiagonal.mp hx
    have hgt : x.1 ≠ 0 ∧ x.1 ≠ 1 ∧ x.1 ≠ 2 := by
      refine ⟨?_, ?_, ?_⟩
      · intro h0; apply hnx; simp only [s3, Finset.mem_insert, Finset.mem_singleton]
        left; exact Prod.ext h0 (by omega)
      · intro h1; apply hnx; simp only [s3, Finset.mem_insert, Finset.mem_singleton]
        right; left; exact Prod.ext h1 (by omega)
      · intro h2; apply hnx; simp only [s3, Finset.mem_insert, Finset.mem_singleton]
        right; right; exact Prod.ext h2 (by omega)
    have hp : P.coeff x.1 = 0 := by
      simpa [P, hgt.1, hgt.2.1, hgt.2.2] using quad_poly_coeff a b x.1
    rw [hp, zero_mul]
  rw [← Finset.sum_subset hsub hzero] at h
  have hne01 : (0, k + 2) ∉ ({(1, k + 1), (2, k)} : Finset (ℕ × ℕ)) := by simp
  have hne12 : (1, k + 1) ≠ (2, k) := by simp
  simp only [s3, Finset.sum_insert hne01, Finset.sum_pair hne12, Polynomial.coeff_coe] at h
  have hp0 : P.coeff 0 = 1 := by simpa [P] using quad_poly_coeff a b 0
  have hp1 : P.coeff 1 = -a := by simpa [P] using quad_poly_coeff a b 1
  have hp2 : P.coeff 2 = b := by simpa [P] using quad_poly_coeff a b 2
  rw [hp0, hp1, hp2] at h
  linarith

private lemma invOfUnit_quad_abs_le (a b : ℤ) {M B R : ℝ}
    (hM : |(a : ℝ)| ≤ M) (hB : |(b : ℝ)| ≤ B)
    (hMR : M ≤ R) (hR1 : 1 ≤ R) (hquad : M * R + B ≤ R ^ 2) :
    ∀ k : ℕ, |((PowerSeries.coeff k (PowerSeries.invOfUnit
      ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ R ^ k := by
  let g : PowerSeries ℤ := PowerSeries.invOfUnit ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1
  obtain ⟨hc0, hc1, hrec⟩ := invOfUnit_quad_recurrence a b
  change PowerSeries.coeff 0 g = 1 at hc0
  change PowerSeries.coeff 1 g = a at hc1
  change ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
    a * PowerSeries.coeff (k + 1) g - b * PowerSeries.coeff k g at hrec
  have hR0 : 0 ≤ R := by linarith
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hB
  intro k
  change |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ R ^ k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [hc0]; simp
    · rw [hc1, pow_one]; exact hM.trans hMR
    · rw [hrec k]
      push_cast
      have ih1 : |((PowerSeries.coeff (k + 1) g : ℤ) : ℝ)| ≤ R ^ (k + 1) := ih (k + 1) (by omega)
      have ih0 : |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ R ^ k := ih k (by omega)
      have htri : |(a : ℝ) * (PowerSeries.coeff (k + 1) g : ℝ) -
          (b : ℝ) * (PowerSeries.coeff k g : ℝ)| ≤
          |(a : ℝ)| * |(PowerSeries.coeff (k + 1) g : ℝ)| +
          |(b : ℝ)| * |(PowerSeries.coeff k g : ℝ)| := by
        calc |(a : ℝ) * (PowerSeries.coeff (k + 1) g : ℝ) -
                (b : ℝ) * (PowerSeries.coeff k g : ℝ)|
            ≤ |(a : ℝ) * (PowerSeries.coeff (k + 1) g : ℝ)| +
              |(b : ℝ) * (PowerSeries.coeff k g : ℝ)| := abs_sub _ _
          _ = |(a : ℝ)| * |(PowerSeries.coeff (k + 1) g : ℝ)| +
              |(b : ℝ)| * |(PowerSeries.coeff k g : ℝ)| := by rw [abs_mul, abs_mul]
      have hterm1 : |(a : ℝ)| * |(PowerSeries.coeff (k + 1) g : ℝ)| ≤ M * R ^ (k + 1) :=
        mul_le_mul hM ih1 (abs_nonneg _) hM0
      have hterm2 : |(b : ℝ)| * |(PowerSeries.coeff k g : ℝ)| ≤ B * R ^ k :=
        mul_le_mul hB ih0 (abs_nonneg _) hB0
      have hcomb : M * R ^ (k + 1) + B * R ^ k = (M * R + B) * R ^ k := by ring
      have hpow : (M * R + B) * R ^ k ≤ R ^ 2 * R ^ k :=
        mul_le_mul_of_nonneg_right hquad (pow_nonneg hR0 k)
      have hpow2 : R ^ 2 * R ^ k = R ^ (k + 2) := by ring
      linarith

/-! ### Part 2: Trivial point-count bound over `ZMod p` -/

private lemma card_points_trivial {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * p + 1 := by
  let S : Finset (ZMod p × ZMod p) := Finset.univ.filter fun xy => W.toAffine.Equation xy.1 xy.2
  let emb : W.toAffine.Point → Option S := fun P =>
    match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((W.toAffine.nonsingular_iff x y).mp h).1⟩⟩
  have hemb : Function.Injective emb := by
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h => simp [emb] at hPQ
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [emb] at hPQ
      | some x₂ y₂ h₂ =>
        simp only [emb, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hPQ
        rcases hPQ with ⟨rfl, rfl⟩
        rfl
  have hfin : Finite W.toAffine.Point := Finite.of_injective emb hemb
  have hne : Nonempty W.toAffine.Point := ⟨.zero⟩
  have hpos : 1 ≤ Nat.card W.toAffine.Point := @Nat.card_pos W.toAffine.Point hne hfin
  have hle_opt : Nat.card W.toAffine.Point ≤ Nat.card (Option S) :=
    Nat.card_le_card_of_injective emb hemb
  have hopt_card : Nat.card (Option S) = S.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  have hS_eq : S.card = ∑ x : ZMod p,
      (Finset.univ.filter fun y : ZMod p => W.toAffine.Equation x y).card := by
    simp only [S, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hfiber : ∀ x : ZMod p,
      (Finset.univ.filter fun y : ZMod p => W.toAffine.Equation x y).card ≤ 2 := by
    intro x
    let Q : Polynomial (ZMod p) :=
      X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hQdeg_le : Q.natDegree ≤ 2 := by
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial (ZMod p)).natDegree ≤ 2 := by
        refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (poly_natDegree_C_mul_X_le _).trans (by omega)
      refine (natDegree_sub_le _ _).trans (max_le h1 ?_)
      simp
    have hQcoeff2 : Q.coeff 2 = 1 := by
      simp [Q, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    have hQne : Q ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hQcoeff2
      exact zero_ne_one hQcoeff2
    have hsub : (Finset.univ.filter fun y : ZMod p => W.toAffine.Equation x y).val ⊆ Q.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_filter] at hy
      rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      have heq := (W.toAffine.equation_iff x y).mp hy.2
      simp only [Q, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination heq
    have hle1 : (Finset.univ.filter fun y : ZMod p => W.toAffine.Equation x y).card ≤
        Multiset.card Q.roots := by
      rw [← Finset.card_def]
      exact Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    exact (hle1.trans (Polynomial.card_roots' Q)).trans hQdeg_le
  have hS_le : S.card ≤ 2 * p := by
    rw [hS_eq]
    calc ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => W.toAffine.Equation x y).card
        ≤ ∑ _x : ZMod p, 2 := Finset.sum_le_sum fun x _ => hfiber x
      _ = 2 * Fintype.card (ZMod p) := by simp [mul_comm]
      _ = 2 * p := by rw [ZMod.card p]
  refine ⟨hpos, ?_⟩
  omega

/-! ### Part 3: Stepanov's elementary `O(√p)` bound over `ZMod p` for `p ≥ 40000` -/

private lemma not_prime_dvd_factorial_of_lt {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ¬ p ∣ k ! := by
  induction k with
  | zero =>
    simp only [Nat.factorial_zero]
    exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
    · exact ih (by omega) h2

private lemma iterate_derivative_comp_X_add_C {R : Type*} [CommRing R] (Φ : R[X]) (a : R) :
    ∀ k : ℕ, derivative^[k] (Φ.comp (X + C a)) = (derivative^[k] Φ).comp (X + C a) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_comp]
    simp

private lemma pow_X_sub_C_dvd_of_iterate_derivative_eval_zero {p : ℕ} [Fact p.Prime]
    (Φ : (ZMod p)[X]) (x : ZMod p) {m : ℕ} (hm : m ≤ p)
    (hderiv : ∀ r < m, (derivative^[r] Φ).eval x = 0) :
    (X - C x) ^ m ∣ Φ := by
  let Ψ : (ZMod p)[X] := Φ.comp (X + C x)
  have hΨcoeff : ∀ r < m, Ψ.coeff r = 0 := by
    intro r hr
    have h0 : (derivative^[r] Ψ).coeff 0 = (r ! : ZMod p) * Ψ.coeff r := by
      have hc := Polynomial.coeff_iterate_derivative (k := r) Ψ 0
      simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul] at hc
      exact hc
    have hev : (derivative^[r] Ψ).coeff 0 = 0 := by
      rw [← Polynomial.eval_zero, iterate_derivative_comp_X_add_C, Polynomial.eval_comp]
      simp only [eval_add, eval_X, eval_C, zero_add]
      exact hderiv r hr
    have hfact_ne : (r ! : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact not_prime_dvd_factorial_of_lt Fact.out (lt_of_lt_of_le hr hm)
    have hmul0 : (r ! : ZMod p) * Ψ.coeff r = 0 := h0.symm.trans hev
    exact (mul_eq_zero.mp hmul0).resolve_left hfact_ne
  have hdvdΨ : X ^ m ∣ Ψ := Polynomial.X_pow_dvd_iff.mpr hΨcoeff
  obtain ⟨Q, hQ⟩ := hdvdΨ
  refine ⟨Q.comp (X - C x), ?_⟩
  have hQ' : Ψ = Q * X ^ m := by rw [mul_comm]; exact hQ
  have hcomp := congrArg (fun g : (ZMod p)[X] => g.comp (X - C x)) hQ'
  rw [Polynomial.mul_X_pow_comp] at hcomp
  have hlhs : Ψ.comp (X - C x) = Φ := by
    simp only [Ψ, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X]
  rw [hlhs, mul_comm] at hcomp
  exact hcomp

private lemma iterate_derivative_mul_X_pow_mul_p {p : ℕ} [Fact p.Prime]
    (g : (ZMod p)[X]) (j : ℕ) :
    ∀ r : ℕ, derivative^[r] (g * X ^ (j * p)) = derivative^[r] g * X ^ (j * p) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_mul]
    have hdx : derivative (X ^ (j * p) : (ZMod p)[X]) = 0 := by
      rw [derivative_pow]
      have hz : ((j * p : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [hz, map_zero, zero_mul, zero_mul]
    rw [hdx, mul_zero, add_zero]

private def stepanovR {p : ℕ} (f : (ZMod p)[X]) (e : ℕ) : ℕ → (ZMod p)[X] → (ZMod p)[X]
  | 0, q => q
  | r + 1, q =>
    derivative (stepanovR f e r q) * f +
      C (((e - r : ℕ) : ZMod p)) * (stepanovR f e r q) * derivative f

private lemma stepanovR_sub {p : ℕ} (f : (ZMod p)[X]) (e : ℕ) (r : ℕ) (q₁ q₂ : (ZMod p)[X]) :
    stepanovR f e r (q₁ - q₂) = stepanovR f e r q₁ - stepanovR f e r q₂ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stepanovR, ih, map_sub]
    ring

private lemma stepanovR_natDegree_lt {p : ℕ} (f : (ZMod p)[X]) (hfdeg : f.natDegree = 3)
    (e D : ℕ) (hD : 1 ≤ D) (r : ℕ) (q : (ZMod p)[X]) (hq : q.natDegree < D) :
    (stepanovR f e r q).natDegree < D + 2 * r := by
  induction r with
  | zero => simpa [stepanovR] using hq
  | succ r ih =>
    simp only [stepanovR]
    have hdf : (derivative f).natDegree ≤ 2 := by
      have := natDegree_derivative_le f
      omega
    have h1 : (derivative (stepanovR f e r q) * f).natDegree < D + 2 * (r + 1) := by
      by_cases h0 : derivative (stepanovR f e r q) = 0
      · rw [h0, zero_mul, natDegree_zero]; omega
      · have hd1 : (derivative (stepanovR f e r q)).natDegree ≤ (stepanovR f e r q).natDegree - 1 :=
          natDegree_derivative_le _
        have hpos : 0 < (stepanovR f e r q).natDegree := by
          by_contra hle
          have hz : (stepanovR f e r q).natDegree = 0 := by omega
          exact h0 (derivative_of_natDegree_zero hz)
        have hle := natDegree_mul_le (p := derivative (stepanovR f e r q)) (q := f)
        omega
    have h2 : (C (((e - r : ℕ) : ZMod p)) * stepanovR f e r q * derivative f).natDegree <
        D + 2 * (r + 1) := by
      have hle1 : (C (((e - r : ℕ) : ZMod p)) * stepanovR f e r q).natDegree ≤
          (stepanovR f e r q).natDegree := natDegree_C_mul_le _ _
      have hle2 := natDegree_mul_le (p := C (((e - r : ℕ) : ZMod p)) * stepanovR f e r q)
        (q := derivative f)
      omega
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h1 h2)

private lemma iterate_derivative_mul_pow_eq_stepanovR {p : ℕ} (f : (ZMod p)[X]) (e : ℕ)
    (q : (ZMod p)[X]) :
    ∀ r ≤ e, derivative^[r] (q * f ^ e) = stepanovR f e r q * f ^ (e - r) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [stepanovR]
  | succ r ih =>
    intro hr
    have hprev := ih (by omega)
    rw [Function.iterate_succ_apply', hprev]
    have hsub : e - r = (e - (r + 1)) + 1 := by omega
    rw [hsub, derivative_mul, derivative_pow_succ]
    have hcast : (((e - (r + 1) : ℕ) : ZMod p) + 1) = ((e - r : ℕ) : ZMod p) := by
      rw [hsub, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    simp only [stepanovR]
    ring

private lemma stepanov_sum_range_bound (D L m : ℕ) :
    ∑ r ∈ Finset.range m, (D + 2 * r + L) = m * (D + L) + m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases m with _ | m
    · simp; omega
    · simp only [Nat.add_sub_cancel]
      ring

private lemma stepanov_poly_bound {p : ℕ} [Fact p.Prime] (hp : 40000 ≤ p)
    (f : (ZMod p)[X]) (hf_monic : f.Monic) (hf_deg : f.natDegree = 3)
    (sgn : ZMod p) (hsgn : sgn ^ 2 = 1) :
    ((Finset.univ.filter fun x : ZMod p => (f.eval x) ^ ((p - 1) / 2) = sgn).card : ℝ) ≤
      (p : ℝ) / 2 + 6 * Real.sqrt (p : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases hp_prime.eq_two_or_odd with h | h
    · exact absurd h hne2
    · exact h
  let m : ℕ := Nat.sqrt p
  let D : ℕ := p / 3
  let L : ℕ := m / 2 + 4
  let e : ℕ := (p - 1) / 2
  have hm_sq : m * m ≤ p := Nat.sqrt_le p
  have hp_lt_msq : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  have hm_ge : 200 ≤ m := by
    by_contra hlt
    have h1 : m + 1 ≤ 200 := by omega
    nlinarith
  have h2e : 2 * e = p - 1 := by omega
  have h3e : 3 * e = p + (p - 3) / 2 := by omega
  have hm_le_e : m ≤ e := by nlinarith
  have hm_le_p : m ≤ p := by omega
  have hD_pos : 1 ≤ D := by omega
  have hD_lt_half : D < (p - 3) / 2 := by omega
  have hD_disjoint : (p - 3) / 2 + D < p := by omega
  -- Helper polynomial from coefficients
  let polyOf : (Fin D → ZMod p) → (ZMod p)[X] := fun c =>
    ∑ i : Fin D, C (c i) * X ^ i.1
  have hpolyOf_sub : ∀ c₁ c₂ : Fin D → ZMod p,
      polyOf (c₁ - c₂) = polyOf c₁ - polyOf c₂ := by
    intro c₁ c₂
    simp only [polyOf, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hpolyOf_coeff : ∀ (c : Fin D → ZMod p) (k : ℕ),
      (polyOf c).coeff k = if hk : k < D then c ⟨k, hk⟩ else 0 := by
    intro c k
    simp only [polyOf, poly_finset_sum_coeff, coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        have hne : k ≠ i.1 := fun h => hi (Fin.ext h.symm)
        have hne' : i.1 ≠ k := hne.symm
        simp [hne, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro i _
      have hiD : i.1 < D := i.isLt
      have hne : k ≠ i.1 := by omega
      have hne' : i.1 ≠ k := hne.symm
      simp [hne, hne']
  have hpolyOf_deg : ∀ c : Fin D → ZMod p, (polyOf c).natDegree < D := by
    intro c
    have hle : (polyOf c).natDegree ≤ D - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hpolyOf_coeff c k, dif_neg (by omega)]
    omega
  -- Define H_r
  let H : (Fin L → Fin D → ZMod p) → (Fin L → Fin D → ZMod p) → ℕ → (ZMod p)[X] :=
    fun P Q r =>
      ∑ j : Fin L, (f ^ r * derivative^[r] (polyOf (P j)) +
        C sgn * stepanovR f e r (polyOf (Q j))) * X ^ j.1
  have hH_sub : ∀ P₁ P₂ Q₁ Q₂ r,
      H (P₁ - P₂) (Q₁ - Q₂) r = H P₁ Q₁ r - H P₂ Q₂ r := by
    intro P₁ P₂ Q₁ Q₂ r
    simp only [H, Pi.sub_apply, hpolyOf_sub, iterate_derivative_sub, stepanovR_sub]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hH_deg : ∀ P Q r, (H P Q r).natDegree < D + 2 * r + L := by
    intro P Q r
    have hterm : ∀ j : Fin L,
        ((f ^ r * derivative^[r] (polyOf (P j)) +
          C sgn * stepanovR f e r (polyOf (Q j))) * X ^ j.1).natDegree ≤ D + 2 * r + L - 1 := by
      intro j
      have h1 : (f ^ r * derivative^[r] (polyOf (P j))).natDegree < D + 2 * r := by
        by_cases h0 : derivative^[r] (polyOf (P j)) = 0
        · rw [h0, mul_zero, natDegree_zero]; omega
        · have hge : r ≤ (polyOf (P j)).natDegree := by
            by_contra hlt
            exact h0 (iterate_derivative_eq_zero (by omega))
          have hfr : (f ^ r).natDegree ≤ 3 * r := by
            rw [natDegree_pow, hf_deg]
          have hdr : (derivative^[r] (polyOf (P j))).natDegree ≤ (polyOf (P j)).natDegree - r :=
            natDegree_iterate_derivative _ r
          have hpd := hpolyOf_deg (P j)
          have hmle := natDegree_mul_le (p := f ^ r) (q := derivative^[r] (polyOf (P j)))
          omega
      have h2 : (C sgn * stepanovR f e r (polyOf (Q j))).natDegree < D + 2 * r :=
        lt_of_le_of_lt (natDegree_C_mul_le _ _)
          (stepanovR_natDegree_lt f hf_deg e D hD_pos r _ (hpolyOf_deg (Q j)))
      have hsum : (f ^ r * derivative^[r] (polyOf (P j)) +
          C sgn * stepanovR f e r (polyOf (Q j))).natDegree < D + 2 * r :=
        lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h1 h2)
      have hmul := natDegree_mul_le
        (p := f ^ r * derivative^[r] (polyOf (P j)) + C sgn * stepanovR f e r (polyOf (Q j)))
        (q := (X : (ZMod p)[X]) ^ j.1)
      have hx : ((X : (ZMod p)[X]) ^ j.1).natDegree = j.1 := natDegree_X_pow
      have hj : j.1 < L := j.isLt
      omega
    have hle := Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (fun j _ => hterm j)
    omega
  -- Pigeonhole map
  let Dom := (Fin L → Fin D → ZMod p) × (Fin L → Fin D → ZMod p)
  let Cod := (r : Fin m) → Fin (D + 2 * r.1 + L) → ZMod p
  let T : Dom → Cod := fun pq r k => (H pq.1 pq.2 r.1).coeff k.1
  have hcard_dom : Fintype.card Dom = p ^ (2 * L * D) := by
    simp only [Dom, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hcard_cod : Fintype.card Cod = p ^ (m * (D + L) + m * (m - 1)) := by
    simp only [Cod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun r => D + 2 * r + L) m]
    exact stepanov_sum_range_bound D L m
  have hexp_lt : m * (D + L) + m * (m - 1) < 2 * L * D := by
    have h2L : m + 7 ≤ 2 * L := by omega
    have h7D : 2 * p < 7 * D := by omega
    have h1 : m * D + 7 * D ≤ 2 * L * D := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right D h2L
    have hmul_add : m * (D + L) = m * D + m * L := Nat.mul_add m D L
    have h2 : 2 * (m * L + m * (m - 1)) ≤ 3 * m * m + 8 * m := by
      have : 2 * L ≤ m + 8 := by omega
      have : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      nlinarith
    have h8m : 8 * m < p := by nlinarith
    nlinarith
  have hcard_lt : Fintype.card Cod < Fintype.card Dom := by
    rw [hcard_cod, hcard_dom]
    exact Nat.pow_lt_pow_right hp_prime.one_lt hexp_lt
  obtain ⟨pq₁, pq₂, hpq_ne, hTeq⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard_lt
  let P : Fin L → Fin D → ZMod p := pq₁.1 - pq₂.1
  let Q : Fin L → Fin D → ZMod p := pq₁.2 - pq₂.2
  have hPQ_ne : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hpq_ne
    exact Prod.ext (sub_eq_zero.mp hboth.1) (sub_eq_zero.mp hboth.2)
  have hH_zero : ∀ r < m, H P Q r = 0 := by
    intro r hr
    ext k
    rw [coeff_zero]
    by_cases hk : k < D + 2 * r + L
    · have hc := congrFun (congrFun hTeq ⟨r, hr⟩) ⟨k, hk⟩
      simp only [T] at hc
      rw [show H P Q r = H pq₁.1 pq₁.2 r - H pq₂.1 pq₂.2 r from hH_sub _ _ _ _ r,
        coeff_sub, hc, sub_self]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hH_deg P Q r) (by omega))
  -- Build Φ = U + V * f^e
  let mkBlock : (Fin L → Fin D → ZMod p) → (ZMod p)[X] := fun C =>
    ∑ j : Fin L, polyOf (C j) * X ^ (j.1 * p)
  have hmkBlock_coeff : ∀ (C : Fin L → Fin D → ZMod p) (n : ℕ),
      (mkBlock C).coeff n =
        if h : n / p < L ∧ n % p < D then C ⟨n / p, h.1⟩ ⟨n % p, h.2⟩ else 0 := by
    intro C n
    simp only [mkBlock, poly_finset_sum_coeff, coeff_mul_X_pow']
    have hp_pos : 0 < p := hp_prime.pos
    have hdivmod : n = (n / p) * p + n % p := by
      have := Nat.div_add_mod n p
      linarith
    have hmod_lt : n % p < p := Nat.mod_lt n hp_pos
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨n / p, h.1⟩]
      · have hle : (n / p) * p ≤ n := by omega
        have hsub : n - (n / p) * p = n % p := by omega
        have hltD : n - (n / p) * p < D := by rw [hsub]; exact h.2
        rw [if_pos hle, hpolyOf_coeff, dif_pos hltD]
        congr 1
        exact Fin.ext hsub
      · intro j _ hj
        have hne : j.1 ≠ n / p := fun heq => hj (Fin.ext heq)
        by_cases hle : j.1 * p ≤ n
        · rw [if_pos hle, hpolyOf_coeff]
          have hgt : ¬ n - j.1 * p < D := by
            have hjlt : j.1 < n / p := by
              by_contra hge
              have : n / p + 1 ≤ j.1 := by omega
              nlinarith
            have : p ≤ n - j.1 * p := by nlinarith
            omega
          rw [dif_neg hgt]
        · rw [if_neg hle]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · apply Finset.sum_eq_zero
      intro j _
      by_cases hle : j.1 * p ≤ n
      · rw [if_pos hle, hpolyOf_coeff]
        have hnot : ¬ n - j.1 * p < D := by
          by_cases hj : j.1 = n / p
          · have hsub : n - j.1 * p = n % p := by rw [hj]; omega
            have hjL : n / p < L := by rw [← hj]; exact j.isLt
            have : ¬ n % p < D := fun hmd => h ⟨hjL, hmd⟩
            omega
          · have hjlt : j.1 < n / p := by
              by_contra hge
              have : n / p + 1 ≤ j.1 := by omega
              nlinarith
            have : p ≤ n - j.1 * p := by nlinarith
            omega
        rw [dif_neg hnot]
      · rw [if_neg hle]
  have hmkBlock_ne_zero : ∀ C : Fin L → Fin D → ZMod p, C ≠ 0 → mkBlock C ≠ 0 := by
    intro C hC h0
    apply hC
    funext j i
    have hi_lt : i.1 < p := by have := i.isLt; omega
    have hdiv : (j.1 * p + i.1) / p = j.1 := by
      rw [mul_comm, Nat.mul_add_div hp_prime.pos, Nat.div_eq_of_lt hi_lt, add_zero]
    have hmod : (j.1 * p + i.1) % p = i.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]
    have hcond : (j.1 * p + i.1) / p < L ∧ (j.1 * p + i.1) % p < D := by
      rw [hdiv, hmod]
      exact ⟨j.isLt, i.isLt⟩
    have hc := congrArg (fun g : (ZMod p)[X] => g.coeff (j.1 * p + i.1)) h0
    rw [coeff_zero, hmkBlock_coeff, dif_pos hcond] at hc
    have hfj : (⟨(j.1 * p + i.1) / p, hcond.1⟩ : Fin L) = j := Fin.ext hdiv
    have hfi : (⟨(j.1 * p + i.1) % p, hcond.2⟩ : Fin D) = i := Fin.ext hmod
    rw [hfj, hfi] at hc
    exact hc
  have hmkBlock_mod_lt : ∀ C : Fin L → Fin D → ZMod p, mkBlock C ≠ 0 →
      (mkBlock C).natDegree % p < D := by
    intro C hne
    have hlc : (mkBlock C).coeff (mkBlock C).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [hmkBlock_coeff] at hlc
    by_contra hge
    rw [dif_neg (fun h => hge h.2)] at hlc
    exact hlc rfl
  let U : (ZMod p)[X] := mkBlock P
  let V : (ZMod p)[X] := mkBlock Q
  let Φ : (ZMod p)[X] := U + V * f ^ e
  have hfe_ne : f ^ e ≠ 0 := (hf_monic.pow e).ne_zero
  have hfe_deg : (f ^ e).natDegree = 3 * e := by
    rw [natDegree_pow, hf_deg]
  have hΦ_ne : Φ ≠ 0 := by
    intro hΦ0
    have hUeq : U = -(V * f ^ e) := eq_neg_of_add_eq_zero_left hΦ0
    by_cases hV0 : V = 0
    · rw [hV0, zero_mul, neg_zero] at hUeq
      rcases hPQ_ne with hP | hQ
      · exact hmkBlock_ne_zero P hP hUeq
      · exact hmkBlock_ne_zero Q hQ hV0
    · have hU0 : U ≠ 0 := by
        rw [hUeq, neg_ne_zero]
        exact mul_ne_zero hV0 hfe_ne
      have hdeg_eq : U.natDegree = V.natDegree + 3 * e := by
        rw [hUeq, natDegree_neg, natDegree_mul hV0 hfe_ne, hfe_deg]
      have hUmod : U.natDegree % p < D := hmkBlock_mod_lt P hU0
      have hVmod : V.natDegree % p < D := hmkBlock_mod_lt Q hV0
      have hmod_calc : (V.natDegree + 3 * e) % p = V.natDegree % p + (p - 3) / 2 := by
        rw [h3e, show V.natDegree + (p + (p - 3) / 2) = (V.natDegree + (p - 3) / 2) + p by omega,
          Nat.add_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (by omega : (p - 3) / 2 < p),
          Nat.mod_eq_of_lt (by omega : V.natDegree % p + (p - 3) / 2 < p)]
      rw [hdeg_eq, hmod_calc] at hUmod
      omega
  -- Degree bound on Φ
  have hmkBlock_deg : ∀ C : Fin L → Fin D → ZMod p, (mkBlock C).natDegree ≤ (L - 1) * p + D := by
    intro C
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hmkBlock_coeff]
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    have hdivmod : k = (k / p) * p + k % p := by
      have := Nat.div_add_mod k p
      linarith
    have : k / p ≤ L - 1 := by omega
    nlinarith
  have hΦ_deg : Φ.natDegree < (m / 2 + 5) * p := by
    have hUdeg := hmkBlock_deg P
    have hVdeg := hmkBlock_deg Q
    have hVfe : (V * f ^ e).natDegree ≤ (L - 1) * p + D + 3 * e := by
      have := natDegree_mul_le (p := V) (q := f ^ e)
      rw [hfe_deg] at this
      omega
    have hle : Φ.natDegree ≤ (L - 1) * p + D + 3 * e :=
      (natDegree_add_le U (V * f ^ e)).trans (max_le (by omega) hVfe)
    have hL_sub : L - 1 = m / 2 + 3 := by omega
    have hsum_lt : D + 3 * e < 2 * p := by omega
    have h5 : (m / 2 + 3) * p + 2 * p = (m / 2 + 5) * p := by ring
    rw [hL_sub] at hle
    omega
  -- Derivative identity on Φ and vanishing at S_sgn
  let Ssgn : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p => (f.eval x) ^ e = sgn
  have hΦ_dvd : ∀ x ∈ Ssgn, (X - C x) ^ m ∣ Φ := by
    intro x hx
    have hfev : (f.eval x) ^ e = sgn := (Finset.mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      have he_pos : 0 < e := by omega
      have hpow0 : (f.eval x) ^ e = 0 := by rw [h0, zero_pow (by omega)]
      rw [hpow0] at hfev
      have h01 : (0 : ZMod p) = 1 := by
        calc (0 : ZMod p) = 0 ^ 2 := by ring
          _ = sgn ^ 2 := by rw [hfev]
          _ = 1 := hsgn
      exact zero_ne_one h01
    refine pow_X_sub_C_dvd_of_iterate_derivative_eval_zero Φ x hm_le_p fun r hr => ?_
    have hr_le : r ≤ e := le_trans (Nat.le_of_lt hr) hm_le_e
    have hU_der : derivative^[r] U = ∑ j : Fin L, derivative^[r] (polyOf (P j)) * X ^ (j.1 * p) := by
      simp only [U, mkBlock, iterate_derivative_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact iterate_derivative_mul_X_pow_mul_p (polyOf (P j)) j.1 r
    have hVfe_eq : V * f ^ e = ∑ j : Fin L, (polyOf (Q j) * f ^ e) * X ^ (j.1 * p) := by
      simp only [V, mkBlock, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hV_der : derivative^[r] (V * f ^ e) =
        ∑ j : Fin L, (stepanovR f e r (polyOf (Q j)) * f ^ (e - r)) * X ^ (j.1 * p) := by
      rw [hVfe_eq, iterate_derivative_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iterate_derivative_mul_X_pow_mul_p, iterate_derivative_mul_pow_eq_stepanovR f e _ r hr_le]
    have hΦ_der : f ^ r * derivative^[r] Φ =
        ∑ j : Fin L, (f ^ r * derivative^[r] (polyOf (P j)) +
          stepanovR f e r (polyOf (Q j)) * f ^ e) * X ^ (j.1 * p) := by
      have hadd : derivative^[r] Φ = derivative^[r] U + derivative^[r] (V * f ^ e) :=
        poly_iterate_derivative_add U (V * f ^ e) r
      rw [hadd, hU_der, hV_der, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow_merge : f ^ r * f ^ (e - r) = f ^ e := by
        rw [← pow_add, show r + (e - r) = e by omega]
      calc f ^ r * (derivative^[r] (polyOf (P j)) * X ^ (j.1 * p)) +
            f ^ r * (stepanovR f e r (polyOf (Q j)) * f ^ (e - r) * X ^ (j.1 * p))
          = (f ^ r * derivative^[r] (polyOf (P j)) +
              stepanovR f e r (polyOf (Q j)) * (f ^ r * f ^ (e - r))) * X ^ (j.1 * p) := by ring
        _ = (f ^ r * derivative^[r] (polyOf (P j)) +
              stepanovR f e r (polyOf (Q j)) * f ^ e) * X ^ (j.1 * p) := by rw [hpow_merge]
    have heval := congrArg (Polynomial.eval x) hΦ_der
    have hxp : x ^ p = x := by
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      simpa [hcard] using FiniteField.pow_card x
    have hxpow : ∀ j : ℕ, x ^ (j * p) = x ^ j := by
      intro j
      rw [mul_comm, pow_mul, hxp]
    have hH_eval : (H P Q r).eval x = 0 := by rw [hH_zero r hr, eval_zero]
    have hlhs : (f.eval x) ^ r * (derivative^[r] Φ).eval x = (H P Q r).eval x := by
      calc (f.eval x) ^ r * (derivative^[r] Φ).eval x
          = (f ^ r * derivative^[r] Φ).eval x := by simp [eval_mul, eval_pow]
        _ = ∑ j : Fin L, ((f.eval x) ^ r * (derivative^[r] (polyOf (P j))).eval x +
              (stepanovR f e r (polyOf (Q j))).eval x * (f.eval x) ^ e) * x ^ (j.1 * p) := by
            rw [heval]
            simp only [poly_eval_finset_sum, eval_mul, eval_add, eval_pow, eval_X]
        _ = ∑ j : Fin L, ((f.eval x) ^ r * (derivative^[r] (polyOf (P j))).eval x +
              sgn * (stepanovR f e r (polyOf (Q j))).eval x) * x ^ j.1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hfev, hxpow j.1]
            ring
        _ = (H P Q r).eval x := by
            simp only [H, poly_eval_finset_sum, eval_mul, eval_add, eval_pow, eval_X, eval_C]
    rw [hH_eval] at hlhs
    exact (mul_eq_zero.mp hlhs).resolve_left (pow_ne_zero r hfx_ne)
  -- Product of coprime powers divides Φ
  have hprod_dvd : (∏ x ∈ Ssgn, (X - C x) ^ m) ∣ Φ := by
    refine Finset.prod_dvd_of_coprime ?_ hΦ_dvd
    intro x _ y _ hxy
    have hu : IsUnit (x - y) := (sub_ne_zero.mpr hxy).isUnit
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hu).pow
  have hprod_deg : (∏ x ∈ Ssgn, (X - C x) ^ m).natDegree = m * Ssgn.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => (Polynomial.monic_X_sub_C x).pow m)]
    have hdeg1 : ∀ x : ZMod p, ((X - C x : (ZMod p)[X]) ^ m).natDegree = m := by
      intro x
      rw [natDegree_pow, poly_natDegree_X_sub_C, mul_one]
    simp only [hdeg1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_nat : m * Ssgn.card ≤ (m / 2 + 5) * p := by
    have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hΦ_ne
    rw [hprod_deg] at hle
    omega
  -- Convert m * Ssgn.card ≤ (m / 2 + 5) * p to ℝ bound
  have hm_pos_R : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hcard_R : (m : ℝ) * (Ssgn.card : ℝ) ≤ ((m : ℝ) / 2 + 5) * (p : ℝ) := by
    have h1 : ((m * Ssgn.card : ℕ) : ℝ) ≤ (((m / 2 + 5) * p : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    have h2 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have h2' : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
    push_cast at h1
    nlinarith
  have h5p : 5 * (p : ℝ) ≤ 6 * (m : ℝ) * Real.sqrt (p : ℝ) := by
    have hsq_le : (5 * (p : ℝ)) ^ 2 ≤ (6 * (m : ℝ) * Real.sqrt (p : ℝ)) ^ 2 := by
      have hsqrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
      have h1 : (6 * (m : ℝ) * Real.sqrt (p : ℝ)) ^ 2 = 36 * (m : ℝ) ^ 2 * (p : ℝ) := by
        calc (6 * (m : ℝ) * Real.sqrt (p : ℝ)) ^ 2
            = 36 * (m : ℝ) ^ 2 * (Real.sqrt (p : ℝ)) ^ 2 := by ring
          _ = 36 * (m : ℝ) ^ 2 * (p : ℝ) := by rw [hsqrt_sq]
      rw [h1]
      have hp_lt_R : (p : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        have : p ≤ (m + 1) * (m + 1) := le_of_lt hp_lt_msq
        have h' : (p : ℝ) ≤ (((m + 1) * (m + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h'
        nlinarith
      have hm_R : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
      nlinarith
    have hrhs_nn : 0 ≤ 6 * (m : ℝ) * Real.sqrt (p : ℝ) := by positivity
    nlinarith
  have hmul_goal : (m : ℝ) * (Ssgn.card : ℝ) ≤ (m : ℝ) * ((p : ℝ) / 2 + 6 * Real.sqrt (p : ℝ)) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul_goal hm_pos_R

private lemma zmod_sq_fiber_card {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    let e := (p - 1) / 2
    (∀ u : ZMod p, u ^ e = 1 → (Finset.univ.filter fun z : ZMod p => z ^ 2 = u).card = 2) ∧
    (∀ u : ZMod p, u ^ e = -1 → (Finset.univ.filter fun z : ZMod p => z ^ 2 = u).card = 0) := by
  intro e
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h | h
    · omega
    · exact h
  have h2e : 2 * e = p - 1 := by omega
  have he_pos : 0 < e := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hne_neg : ∀ z : ZMod p, z ≠ 0 → z ≠ -z := by
    intro z hz hEq
    have h2z : (2 : ZMod p) * z = 0 := by linear_combination hEq
    exact hz ((mul_eq_zero.mp h2z).resolve_left h2ne)
  let nz : Finset (ZMod p) := Finset.univ.filter (· ≠ (0 : ZMod p))
  let Sq : Finset (ZMod p) := nz.image fun z => z ^ 2
  let E1 : Finset (ZMod p) := Finset.univ.filter fun u : ZMod p => u ^ e = 1
  have hSq_sub : Sq ⊆ E1 := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, h2e]
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one z hz0
  have hE1_le : E1.card ≤ e := by
    let Q : (ZMod p)[X] := X ^ e - 1
    have hQne : Q ≠ 0 := by
      intro h0
      have hc := congrArg (fun g : (ZMod p)[X] => g.coeff e) h0
      simp only [Q, coeff_sub, coeff_X_pow_self, coeff_one, if_neg (by omega : e ≠ 0),
        sub_zero, coeff_zero] at hc
      exact one_ne_zero hc
    have hQdeg : Q.natDegree ≤ e := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hsub : E1.val ⊆ Q.roots := by
      intro u hu
      rw [Finset.mem_val, Finset.mem_filter] at hu
      rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      simp [Q, hu.2]
    have h1 : E1.card ≤ Multiset.card Q.roots := by
      rw [← Finset.card_def]
      exact Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    exact (h1.trans (Polynomial.card_roots' Q)).trans hQdeg
  have hfiber_sq : ∀ u ∈ Sq, (nz.filter fun z => z ^ 2 = u).card = 2 := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    have hpair : (nz.filter fun w => w ^ 2 = z ^ 2) = {z, -z} := by
      ext w
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hw⟩
        have hfac : (w - z) * (w + z) = 0 := by linear_combination hw
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (rfl | rfl)
        · exact ⟨hz0, rfl⟩
        · exact ⟨neg_ne_zero.mpr hz0, by ring⟩
    rw [hpair, Finset.card_pair (hne_neg z hz0)]
  have hnz_card : nz.card = p - 1 := by
    have h1 : nz = Finset.univ.erase (0 : ZMod p) := by
      ext x; simp [nz]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have h2Sq : 2 * Sq.card = p - 1 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun z : ZMod p => z ^ 2) (s := nz)
      (t := Sq) (fun z hz => Finset.mem_image_of_mem _ hz)
    rw [hnz_card] at hpart
    have hsum : ∑ u ∈ Sq, (nz.filter fun z => z ^ 2 = u).card = 2 * Sq.card := by
      rw [Finset.sum_congr rfl hfiber_sq, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hSq_eq_E1 : Sq = E1 := Finset.eq_of_subset_of_card_le hSq_sub (by omega)
  constructor
  · intro u hu
    have huSq : u ∈ Sq := by
      rw [hSq_eq_E1, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hu⟩
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow he_pos.ne'] at hu
      exact zero_ne_one hu
    have heq : (Finset.univ.filter fun z : ZMod p => z ^ 2 = u) =
        (nz.filter fun z => z ^ 2 = u) := by
      ext z
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hz
        refine ⟨fun hz0 => hu0 (by rw [← hz, hz0]; ring), hz⟩
      · exact fun h => h.2
    rw [heq]
    exact hfiber_sq u huSq
  · intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow he_pos.ne'] at hu
      exact neg_ne_zero.mpr one_ne_zero hu.symm
    have hz0 : z ≠ 0 := fun h0 => hu0 (by rw [← hz, h0]; ring)
    have huSq : u ∈ Sq := Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩, hz⟩
    have hu1 : u ^ e = 1 := (Finset.mem_filter.mp (hSq_sub huSq)).2
    have h1n1 : (1 : ZMod p) = -1 := hu1.symm.trans hu
    have h20 : (2 : ZMod p) = 0 := by linear_combination h1n1
    exact h2ne h20

private lemma hasse_stepanov_bound {p : ℕ} [Fact p.Prime] (hp : 40000 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    |((p : ℤ) + 1 - Nat.card W.toAffine.Point : ℝ)| ≤ 13 * Real.sqrt (p : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h | h
    · omega
    · exact h
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  let f : (ZMod p)[X] :=
    X ^ 3 + C (W.a₂ + (W.a₁ * inv2) ^ 2) * X ^ 2 +
      C (W.a₄ + 2 * (W.a₁ * inv2) * (W.a₃ * inv2)) * X +
      C (W.a₆ + (W.a₃ * inv2) ^ 2)
  have hf_deg_le : f.natDegree ≤ 3 := by
    have h1 : (X ^ 3 + C (W.a₂ + (W.a₁ * inv2) ^ 2) * X ^ 2 : (ZMod p)[X]).natDegree ≤ 3 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_X_pow_le _ 2).trans (by omega)
    have h2 : (X ^ 3 + C (W.a₂ + (W.a₁ * inv2) ^ 2) * X ^ 2 +
        C (W.a₄ + 2 * (W.a₁ * inv2) * (W.a₃ * inv2)) * X : (ZMod p)[X]).natDegree ≤ 3 := by
      refine (natDegree_add_le _ _).trans (max_le h1 ?_)
      exact (poly_natDegree_C_mul_X_le _).trans (by omega)
    refine (natDegree_add_le _ _).trans (max_le h2 ?_)
    simp
  have hf_c3 : f.coeff 3 = 1 := by
    simp [f, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul, coeff_X, coeff_C]
  have hf_deg : f.natDegree = 3 :=
    le_antisymm hf_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hf_c3]; exact one_ne_zero))
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, hf_c3]
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  -- Relate Point cardinality to solutions of z^2 = f(x)
  let EqSet : Finset (ZMod p × ZMod p) := Finset.univ.filter fun xy => W.toAffine.Equation xy.1 xy.2
  let SqSet : Finset (ZMod p × ZMod p) := Finset.univ.filter fun xz => xz.2 ^ 2 = f.eval xz.1
  have hpt_eq : Nat.card W.toAffine.Point = 1 + EqSet.card := by
    let ePt : W.toAffine.Point ≃ Option EqSet :=
      { toFun := fun P => match P with
          | .zero => none
          | .some x y h => some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ((W.toAffine.nonsingular_iff x y).mp h).1⟩⟩
        invFun := fun o => match o with
          | none => .zero
          | some ⟨(x, y), h⟩ => .some x y
              (W.toAffine.equation_iff_nonsingular.mp (Finset.mem_filter.mp h).2)
        left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
        right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl }
    rw [Nat.card_congr ePt, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    omega
  have hcomplete : ∀ x y : ZMod p,
      W.toAffine.Equation x y ↔ (y + (W.a₁ * x + W.a₃) * inv2) ^ 2 = f.eval x := by
    intro x y
    rw [W.toAffine.equation_iff]
    have hfeval : f.eval x =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ + ((W.a₁ * x + W.a₃) * inv2) ^ 2 := by
      simp only [f, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      ring
    rw [hfeval]
    have hsq : (y + (W.a₁ * x + W.a₃) * inv2) ^ 2 =
        y ^ 2 + (W.a₁ * x * y + W.a₃ * y) + ((W.a₁ * x + W.a₃) * inv2) ^ 2 := by
      calc (y + (W.a₁ * x + W.a₃) * inv2) ^ 2
          = y ^ 2 + (2 * inv2) * (W.a₁ * x + W.a₃) * y + ((W.a₁ * x + W.a₃) * inv2) ^ 2 := by ring
        _ = y ^ 2 + 1 * (W.a₁ * x + W.a₃) * y + ((W.a₁ * x + W.a₃) * inv2) ^ 2 := by rw [h2inv]
        _ = y ^ 2 + (W.a₁ * x * y + W.a₃ * y) + ((W.a₁ * x + W.a₃) * inv2) ^ 2 := by ring
    rw [hsq]
    constructor <;> intro h <;> linear_combination h
  have hEq_eq_Sq : EqSet.card = SqSet.card := by
    refine Finset.card_bij (fun xy _ => (xy.1, xy.2 + (W.a₁ * xy.1 + W.a₃) * inv2)) ?_ ?_ ?_
    · intro xy hxy
      rw [Finset.mem_filter] at hxy ⊢
      exact ⟨Finset.mem_univ _, (hcomplete xy.1 xy.2).mp hxy.2⟩
    · intro xy₁ _ xy₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2⟩
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
    · intro xz hxz
      rw [Finset.mem_filter] at hxz
      refine ⟨(xz.1, xz.2 - (W.a₁ * xz.1 + W.a₃) * inv2), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hcomplete _ _).mpr ?_⟩
        simpa [sub_add_cancel] using hxz.2
      · simp [sub_add_cancel]
  -- Partition ZMod p by (f.eval x)^e ∈ {1, -1, 0}
  let e : ℕ := (p - 1) / 2
  have h2e : 2 * e = p - 1 := by omega
  have he_pos : 0 < e := by omega
  let Spos : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p => (f.eval x) ^ e = 1
  let Sneg : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p => (f.eval x) ^ e = -1
  let Szero : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p => f.eval x = 0
  have h1ne_neg1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have : (2 : ZMod p) = 0 := by linear_combination h
    exact h2ne this
  have htrich : ∀ x : ZMod p, (f.eval x) ^ e = 1 ∨ (f.eval x) ^ e = -1 ∨ f.eval x = 0 := by
    intro x
    by_cases hx : f.eval x = 0
    · exact Or.inr (Or.inr hx)
    · have hpow : ((f.eval x) ^ e) ^ 2 = 1 := by
        rw [← pow_mul, h2e]
        have hcard : Fintype.card (ZMod p) = p := ZMod.card p
        simpa [hcard] using FiniteField.pow_card_sub_one_eq_one (f.eval x) hx
      have hfac : ((f.eval x) ^ e - 1) * ((f.eval x) ^ e + 1) = 0 := by linear_combination hpow
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
  have hd1 : Disjoint Spos Sneg :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 => h1ne_neg1 (h1.symm.trans h2)
  have hd2 : Disjoint (Spos ∪ Sneg) Szero := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h0 : f.eval x = 0 := (Finset.mem_filter.mp hx0).2
    have h0e : (f.eval x) ^ e = 0 := by rw [h0, zero_pow he_pos.ne']
    rcases Finset.mem_union.mp hx1 with h1 | h2
    · exact zero_ne_one (h0e.symm.trans (Finset.mem_filter.mp h1).2)
    · exact neg_ne_zero.mpr one_ne_zero ((Finset.mem_filter.mp h2).2.symm.trans h0e)
  have hunion : Spos ∪ Sneg ∪ Szero = Finset.univ := by
    ext x
    simp only [Spos, Sneg, Szero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases htrich x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hpart_sum : Spos.card + Sneg.card + Szero.card = p := by
    have hcard : (Spos ∪ Sneg ∪ Szero).card = p := by
      rw [hunion, Finset.card_univ, ZMod.card p]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hcard
    exact hcard
  obtain ⟨hfiber1, hfiber_neg1⟩ := zmod_sq_fiber_card (p := p) (by omega)
  have hfiber0 : (Finset.univ.filter fun z : ZMod p => z ^ 2 = 0).card = 1 := by
    have hset : (Finset.univ.filter fun z : ZMod p => z ^ 2 = 0) = {0} := by
      ext z; simp [sq_eq_zero_iff]
    rw [hset, Finset.card_singleton]
  have hSq_count : SqSet.card = 2 * Spos.card + Szero.card := by
    have hsum : SqSet.card = ∑ x : ZMod p,
        (Finset.univ.filter fun z : ZMod p => z ^ 2 = f.eval x).card := by
      simp only [SqSet, Finset.card_filter]
      rw [Fintype.sum_prod_type]
    rw [hsum, ← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hs1 : ∑ x ∈ Spos, (Finset.univ.filter fun z : ZMod p => z ^ 2 = f.eval x).card =
        2 * Spos.card := by
      rw [Finset.sum_congr rfl fun x hx => hfiber1 (f.eval x) (Finset.mem_filter.mp hx).2]
      simp [mul_comm]
    have hs2 : ∑ x ∈ Sneg, (Finset.univ.filter fun z : ZMod p => z ^ 2 = f.eval x).card = 0 := by
      rw [Finset.sum_congr rfl fun x hx => hfiber_neg1 (f.eval x) (Finset.mem_filter.mp hx).2]
      simp
    have hs3 : ∑ x ∈ Szero, (Finset.univ.filter fun z : ZMod p => z ^ 2 = f.eval x).card =
        Szero.card := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]; exact hfiber0]
      simp
    rw [hs1, hs2, hs3, add_zero]
  have hSzero_le : Szero.card ≤ 3 := by
    have hsub : Szero.val ⊆ f.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_filter] at hx
      rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
      exact hx.2
    have h1 : Szero.card ≤ Multiset.card f.roots := by
      rw [← Finset.card_def]
      exact Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    exact (h1.trans (Polynomial.card_roots' f)).trans (le_of_eq hf_deg)
  have hb_pos : (Spos.card : ℝ) ≤ (p : ℝ) / 2 + 6 * Real.sqrt (p : ℝ) :=
    stepanov_poly_bound hp f hf_monic hf_deg 1 (by ring)
  have hb_neg : (Sneg.card : ℝ) ≤ (p : ℝ) / 2 + 6 * Real.sqrt (p : ℝ) :=
    stepanov_poly_bound hp f hf_monic hf_deg (-1) (by ring)
  have ha_eq : ((p : ℤ) + 1 - Nat.card W.toAffine.Point : ℝ) =
      (Sneg.card : ℝ) - (Spos.card : ℝ) := by
    have hnat : Nat.card W.toAffine.Point = 1 + 2 * Spos.card + Szero.card := by
      rw [hpt_eq, hEq_eq_Sq, hSq_count]; omega
    have hnatR : (Nat.card W.toAffine.Point : ℝ) = 1 + 2 * (Spos.card : ℝ) + (Szero.card : ℝ) := by
      exact_mod_cast hnat
    have hpartR : (Spos.card : ℝ) + (Sneg.card : ℝ) + (Szero.card : ℝ) = (p : ℝ) := by
      exact_mod_cast hpart_sum
    push_cast
    linarith
  have hsqrt_ge : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have h1 : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 9 ≤ p)
    have h2 : (3 : ℝ) = Real.sqrt 9 := by norm_num
    rw [h2]
    exact Real.sqrt_le_sqrt h1
  have hSzero_R : (Szero.card : ℝ) ≤ 3 := by exact_mod_cast hSzero_le
  have hpartR : (Spos.card : ℝ) + (Sneg.card : ℝ) + (Szero.card : ℝ) = (p : ℝ) := by
    exact_mod_cast hpart_sum
  rw [ha_eq, abs_le]
  constructor <;> linarith

/-! ### Part 4: Identifying `E.LFunction (p ^ k)` and local bounds -/

private noncomputable def residueFieldEquivZMod (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      ZMod (Rat.HeightOneSpectrum.primesEquiv v).1 :=
  (IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
    PadicInt.residueField

private lemma natCard_residueField_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  rw [Nat.card_congr (residueFieldEquivZMod v).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

private def pointEquivMap {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (W : WeierstrassCurve F₁) :
    W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (e x) (e y) ((W.toAffine.map_nonsingular e.injective x y).mpr h)
  invFun
    | .zero => .zero
    | .some x y h => .some (e.symm x) (e.symm y)
        ((W.toAffine.map_nonsingular e.injective (e.symm x) (e.symm y)).mp
          (by simpa [RingEquiv.apply_symm_apply] using h))
  left_inv := by rintro (_ | ⟨x, y, h⟩) <;> simp
  right_inv := by rintro (_ | ⟨x, y, h⟩) <;> simp

private lemma localPowerSeries_coeff_bounds (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v).1
    let g : PowerSeries ℤ :=
      (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
    (∀ k : ℕ, |(PowerSeries.coeff k g : ℝ)| / ((p ^ k : ℕ) : ℝ) ^ 2 ≤ (3 / 4 : ℝ) ^ k) ∧
    (40000 ≤ p → ∀ k : ℕ, |(PowerSeries.coeff k g : ℝ)| ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
  intro p g
  have hp_prime : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W : WeierstrassCurve K := E.baseChange K
  let W' : WeierstrassCurve K := W.minimal R
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := natCard_residueField_eq v
  have hg_def : g = PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 := rfl
  have hunit_bound : ∀ (P : ℤ[X]), (P = 1 ∨ P = 1 - X ∨ P = 1 + X) →
      ∀ k : ℕ, |(PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℝ)| ≤ 1 := by
    intro P hP k
    rcases hP with rfl | rfl | rfl
    · have hEq : (1 : ℤ[X]) = 1 - C (0 : ℤ) * X + C (0 : ℤ) * X ^ 2 := by simp
      rw [hEq]
      simpa using invOfUnit_quad_abs_le 0 0 (M := 0) (B := 0) (R := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
    · have hEq : (1 - X : ℤ[X]) = 1 - C (1 : ℤ) * X + C (0 : ℤ) * X ^ 2 := by simp
      rw [hEq]
      simpa using invOfUnit_quad_abs_le 1 0 (M := 1) (B := 0) (R := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
    · have hEq : (1 + X : ℤ[X]) = 1 - C (-1 : ℤ) * X + C (0 : ℤ) * X ^ 2 := by
        simp [sub_eq_add_neg]
      rw [hEq]
      simpa using invOfUnit_quad_abs_le (-1) 0 (M := 1) (B := 0) (R := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  have htriv_to_34 : ∀ k : ℕ, (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ^ 2 ≤ (3 / 4 : ℝ) ^ k := by
    intro k
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h1 : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ^ 2 = ((1 : ℝ) / (p : ℝ) ^ 2) ^ k := by
      rw [Nat.cast_pow, div_pow, one_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
    rw [h2]
    exact pow_le_pow_left₀ (by positivity) h1 k
  have h1_le_rpow : ∀ k : ℕ, (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    intro k
    have hge1 : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow k p hp_prime.pos
    exact Real.one_le_rpow hge1 (by norm_num)
  rw [hg_def]
  unfold WeierstrassCurve.localPolynomial
  dsimp only
  split_ifs with hgood hsplit hmult
  · -- Good reduction case
    rw [hcard]
    let eF := residueFieldEquivZMod v
    let Wz : WeierstrassCurve (ZMod p) := (W'.reduction R).map eF.toRingHom
    have hcard_pts : Nat.card (W'.reduction R).toAffine.Point = Nat.card Wz.toAffine.Point :=
      Nat.card_congr (pointEquivMap eF (W'.reduction R))
    have htriv := card_points_trivial Wz
    rw [← hcard_pts] at htriv
    let a : ℤ := (p : ℤ) + 1 - Nat.card (W'.reduction R).toAffine.Point
    let gGood : PowerSeries ℤ :=
      PowerSeries.invOfUnit ((1 - C a * X + C (p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1
    have ha_triv : |(a : ℝ)| ≤ (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Nat.card (W'.reduction R).toAffine.Point : ℝ) := by
        exact_mod_cast htriv.1
      have h2 : (Nat.card (W'.reduction R).toAffine.Point : ℝ) ≤ 2 * (p : ℝ) + 1 := by
        exact_mod_cast htriv.2
      have haR : (a : ℝ) = (p : ℝ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℝ) := by
        dsimp [a]; push_cast; ring
      rw [haR, abs_le]
      constructor <;> linarith
    constructor
    · intro k
      change |(PowerSeries.coeff k gGood : ℝ)| / ((p ^ k : ℕ) : ℝ) ^ 2 ≤ (3 / 4 : ℝ) ^ k
      have hcoef : |(PowerSeries.coeff k gGood : ℝ)| ≤ ((p : ℝ) + 1) ^ k :=
        invOfUnit_quad_abs_le a (p : ℤ) (M := (p : ℝ)) (B := (p : ℝ))
          (R := (p : ℝ) + 1) ha_triv (by simp [abs_of_pos hp_pos]) (by linarith)
          (by linarith) (by nlinarith) k
      have hdiv : ((p : ℝ) + 1) / (p : ℝ) ^ 2 ≤ 3 / 4 := by
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hpow_eq : ((p : ℝ) + 1) ^ k / ((p ^ k : ℕ) : ℝ) ^ 2 =
          (((p : ℝ) + 1) / (p : ℝ) ^ 2) ^ k := by
        rw [Nat.cast_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
      calc |(PowerSeries.coeff k gGood : ℝ)| / ((p ^ k : ℕ) : ℝ) ^ 2
          ≤ ((p : ℝ) + 1) ^ k / ((p ^ k : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hcoef (by positivity)
        _ = (((p : ℝ) + 1) / (p : ℝ) ^ 2) ^ k := hpow_eq
        _ ≤ (3 / 4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hdiv k
    · intro hp_big k
      change |(PowerSeries.coeff k gGood : ℝ)| ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
      haveI hEll_red : (W'.reduction R).IsElliptic :=
        (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := R) (W := W')).mp hgood
      haveI hEll_z : Wz.IsElliptic := by
        rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
        exact (W'.reduction R).isUnit_Δ.map eF.toRingHom
      have ha_step : |(a : ℝ)| ≤ 13 * Real.sqrt (p : ℝ) := by
        simpa [a, hcard_pts] using hasse_stepanov_bound hp_big Wz
      have hsqrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
      have hquad : (13 * Real.sqrt (p : ℝ)) * (14 * Real.sqrt (p : ℝ)) + (p : ℝ) ≤
          (14 * Real.sqrt (p : ℝ)) ^ 2 := by
        have h1 : (13 * Real.sqrt (p : ℝ)) * (14 * Real.sqrt (p : ℝ)) = 182 * (p : ℝ) := by
          calc (13 * Real.sqrt (p : ℝ)) * (14 * Real.sqrt (p : ℝ))
              = 182 * (Real.sqrt (p : ℝ)) ^ 2 := by ring
            _ = 182 * (p : ℝ) := by rw [hsqrt_sq]
        have h2 : (14 * Real.sqrt (p : ℝ)) ^ 2 = 196 * (p : ℝ) := by
          calc (14 * Real.sqrt (p : ℝ)) ^ 2
              = 196 * (Real.sqrt (p : ℝ)) ^ 2 := by ring
            _ = 196 * (p : ℝ) := by rw [hsqrt_sq]
        linarith
      have hR1 : (1 : ℝ) ≤ 14 * Real.sqrt (p : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
        linarith
      have hcoef : |(PowerSeries.coeff k gGood : ℝ)| ≤ (14 * Real.sqrt (p : ℝ)) ^ k :=
        invOfUnit_quad_abs_le a (p : ℤ) (M := 13 * Real.sqrt (p : ℝ)) (B := (p : ℝ))
          (R := 14 * Real.sqrt (p : ℝ)) ha_step (by simp [abs_of_pos hp_pos]) (by positivity)
          hR1 hquad k
      have h14_le : 14 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := by
        have hpow4 : (14 * Real.sqrt (p : ℝ)) ^ 4 ≤ ((p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by
          have hlhs : (14 * Real.sqrt (p : ℝ)) ^ 4 = 38416 * (p : ℝ) ^ 2 := by
            calc (14 * Real.sqrt (p : ℝ)) ^ 4
                = 38416 * ((Real.sqrt (p : ℝ)) ^ 2) ^ 2 := by ring
              _ = 38416 * (p : ℝ) ^ 2 := by rw [hsqrt_sq]
          have hrhs : ((p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (p : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
            norm_num
          rw [hlhs, hrhs]
          have hp_big_R : (40000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_big
          nlinarith
        exact real_le_of_pow_four_le (by positivity) (by positivity) hpow4
      have hpow_rpow : ((p : ℝ) ^ ((3 : ℝ) / 4)) ^ k = ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm]
      calc |(PowerSeries.coeff k gGood : ℝ)|
          ≤ (14 * Real.sqrt (p : ℝ)) ^ k := hcoef
        _ ≤ ((p : ℝ) ^ ((3 : ℝ) / 4)) ^ k := pow_le_pow_left₀ (by positivity) h14_le k
        _ = ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := hpow_rpow
  · -- Split multiplicative reduction: 1 - X
    refine ⟨fun k => ?_, fun _ k => (hunit_bound _ (Or.inr (Or.inl rfl)) k).trans (h1_le_rpow k)⟩
    exact (div_le_div_of_nonneg_right (hunit_bound _ (Or.inr (Or.inl rfl)) k) (by positivity)).trans
      (htriv_to_34 k)
  · -- Nonsplit multiplicative reduction: 1 + X
    refine ⟨fun k => ?_, fun _ k => (hunit_bound _ (Or.inr (Or.inr rfl)) k).trans (h1_le_rpow k)⟩
    exact (div_le_div_of_nonneg_right (hunit_bound _ (Or.inr (Or.inr rfl)) k) (by positivity)).trans
      (htriv_to_34 k)
  · -- Additive reduction: 1
    refine ⟨fun k => ?_, fun _ k => (hunit_bound _ (Or.inl rfl) k).trans (h1_le_rpow k)⟩
    exact (div_le_div_of_nonneg_right (hunit_bound _ (Or.inl rfl) k) (by positivity)).trans
      (htriv_to_34 k)

private lemma lFunction_isMultiplicative (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v => ?_
  unfold WeierstrassCurve.localEulerFactor
  rw [natCard_residueField_eq v]
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
  · exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow
  · simp [WeierstrassCurve.localPowerSeries]

private lemma lFunction_prime_pow_eq (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    let v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
    E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
  intro v₀
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  have hloc_one : ∀ v, loc v 1 = 1 := by
    intro v
    simp [loc, WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]
  have hloc_ne_prime : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v₀ → ∀ j : ℕ,
      loc v (p ^ j) = if j = 0 then 1 else 0 := by
    intro v hne j
    rcases j with _ | j
    · simp [hloc_one]
    · rw [if_neg (Nat.succ_ne_zero j)]
      let q : ℕ := (Rat.HeightOneSpectrum.primesEquiv v).1
      have hq_prime : q.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
      have hqp : q ≠ p := by
        intro hEq
        apply hne
        apply Rat.HeightOneSpectrum.primesEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext hEq
      simp only [loc, WeierstrassCurve.localEulerFactor, natCard_residueField_eq v]
      rw [ArithmeticFunction.ofPowerSeries_apply hq_prime.one_lt, Function.extend_apply', Pi.zero_apply]
      rintro ⟨m, hm⟩
      rcases m with _ | m
      · simp only [pow_zero] at hm
        have : 1 < p ^ (j + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)
        omega
      · have hdvd : q ∣ p ^ (j + 1) := ⟨q ^ m, by rw [← hm, pow_succ']⟩
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hdvd))
  have htends : ∀ n : ℕ, ∀ᶠ v in Filter.cofinite, loc v n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rcases n with _ | _ | n
    · simp
    · simp [hloc_one]
    · let bad : Set (HeightOneSpectrum (𝓞 ℚ)) :=
        {v | (Rat.HeightOneSpectrum.primesEquiv v).1 ≤ n + 2}
      have hbad_fin : bad.Finite := by
        have hsub : bad ⊆ Rat.HeightOneSpectrum.primesEquiv ⁻¹'
            {q : Nat.Primes | q.1 ≤ n + 2} := fun _ h => h
        refine Set.Finite.subset ?_ hsub
        refine Set.Finite.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn) ?_
        exact Set.Finite.preimage (Subtype.val_injective.injOn) (Set.finite_le_nat (n + 2))
      rw [Filter.eventually_cofinite]
      refine hbad_fin.subset fun v hv => ?_
      by_contra hnot
      have hgt : n + 2 < (Rat.HeightOneSpectrum.primesEquiv v).1 := by
        simp only [bad, Set.mem_setOf_eq, not_le] at hnot
        exact hnot
      apply hv
      have hq1 : 1 < (Rat.HeightOneSpectrum.primesEquiv v).1 :=
        (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
      simp only [Set.mem_setOf_eq, loc, WeierstrassCurve.localEulerFactor, natCard_residueField_eq v]
      rw [ArithmeticFunction.ofPowerSeries_apply hq1, Function.extend_apply', Pi.zero_apply,
        ArithmeticFunction.one_apply_ne (by omega : n + 2 ≠ 1)]
      rintro ⟨m, hm⟩
      rcases m with _ | m
      · simp at hm
      · have hle : (Rat.HeightOneSpectrum.primesEquiv v).1 ≤
            (Rat.HeightOneSpectrum.primesEquiv v).1 ^ (m + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero m) _
        omega
  have hev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo loc htends (p ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s0, hs0⟩ := hev
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s0
  have hEq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) :=
    hs0 s (Finset.subset_insert v₀ s0)
  rw [← hEq]
  let t : Finset (HeightOneSpectrum (𝓞 ℚ)) := s.erase v₀
  have hprod_split : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ t, loc v :=
    (Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s0)).symm
  have ht_val : ∀ j : ℕ, (∏ v ∈ t, loc v) (p ^ j) = if j = 0 then 1 else 0 := by
    have htv : ∀ v ∈ t, v ≠ v₀ := fun v hv => (Finset.mem_erase.mp hv).1
    induction t using Finset.induction_on with
    | empty =>
      intro j
      simp only [Finset.prod_empty]
      rcases j with _ | j
      · simp
      · rw [if_neg (Nat.succ_ne_zero j), ArithmeticFunction.one_apply_ne]
        have : 1 < p ^ (j + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)
        omega
    | insert a u hau ih =>
      intro j
      rw [Finset.prod_insert hau, ArithmeticFunction.mul_apply]
      have ha_ne : a ≠ v₀ := htv a (Finset.mem_insert_self a u)
      have ih' := ih (fun v hv => htv v (Finset.mem_insert_of_mem hv))
      rcases j with _ | j
      · simp only [pow_zero, if_pos rfl]
        have h1 : Nat.divisorsAntidiagonal 1 = {(1, 1)} := by
          ext ⟨x, y⟩
          simp [Nat.mem_divisorsAntidiagonal, Nat.mul_eq_one]
        rw [h1, Finset.sum_singleton]
        have hA := hloc_ne_prime a ha_ne 0
        have hU := ih' 0
        simp only [pow_zero, if_pos rfl] at hA hU
        rw [hA, hU, mul_one]
      · rw [if_neg (Nat.succ_ne_zero j)]
        apply Finset.sum_eq_zero
        intro xy hxy
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hxy
        obtain ⟨i₁, -, hi₁⟩ := (Nat.dvd_prime_pow hp).mp ⟨xy.2, hmul.symm⟩
        obtain ⟨i₂, -, hi₂⟩ := (Nat.dvd_prime_pow hp).mp ⟨xy.1, by rw [mul_comm]; exact hmul.symm⟩
        rw [hi₁, hi₂, hloc_ne_prime a ha_ne i₁, ih' i₂]
        have hne_both : i₁ ≠ 0 ∨ i₂ ≠ 0 := by
          by_contra hboth
          push Not at hboth
          rw [hboth.1, pow_zero] at hi₁
          rw [hboth.2, pow_zero] at hi₂
          rw [hi₁, hi₂, mul_one] at hmul
          have : 1 < p ^ (j + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)
          omega
        rcases hne_both with h1 | h2
        · rw [if_neg h1, zero_mul]
        · rw [if_neg h2, mul_zero]
  rw [hprod_split, ArithmeticFunction.mul_apply]
  have hsingle : ∑ xy ∈ (p ^ k).divisorsAntidiagonal, loc v₀ xy.1 * (∏ v ∈ t, loc v) xy.2 =
      loc v₀ (p ^ k) * (∏ v ∈ t, loc v) 1 := by
    refine Finset.sum_eq_single (p ^ k, 1) ?_ ?_
    · intro xy hxy hne
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hxy
      obtain ⟨i₂, -, hi₂⟩ := (Nat.dvd_prime_pow hp).mp ⟨xy.1, by rw [mul_comm]; exact hmul.symm⟩
      have hi₂_ne : i₂ ≠ 0 := by
        intro h0
        apply hne
        rw [h0, pow_zero] at hi₂
        rw [hi₂, mul_one] at hmul
        exact Prod.ext hmul hi₂
      rw [hi₂, ht_val i₂, if_neg hi₂_ne, mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩
  rw [hsingle]
  have ht1 : (∏ v ∈ t, loc v) 1 = 1 := by simpa using ht_val 0
  rw [ht1, mul_one]
  simp only [loc, WeierstrassCurve.localEulerFactor, natCard_residueField_eq v₀]
  have hv0_p : (Rat.HeightOneSpectrum.primesEquiv v₀).1 = p := by
    simp [v₀]
  rw [hv0_p, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]

/-! ### Part 5: Finite-sum bound and `LSeriesSummable` at `s = 2` -/

private lemma geom_sum_three_fourths_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (3 / 4 : ℝ) ^ k ≤ 4 := by
  have hexact : ∑ k ∈ Finset.range N, (3 / 4 : ℝ) ^ k = 4 * (1 - (3 / 4 : ℝ) ^ N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hexact]
  have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N := by positivity
  linarith

private lemma finset_prod_rpow_nat (s : Finset ℕ) (f : ℕ → ℕ) (r : ℝ) :
    ∏ p ∈ s, ((f p : ℕ) : ℝ) ^ r = ((∏ p ∈ s, f p : ℕ) : ℝ) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Nat.cast_mul, ih,
      Real.mul_rpow (by positivity) (by positivity)]

private lemma main_summable (E : WeierstrassCurve ℚ) :
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2 := by
  let g : ℕ → ℝ := fun n => ‖LSeries.term (fun m : ℕ => (E.LFunction m : ℂ)) 2 n‖
  rw [LSeriesSummable, ← summable_norm_iff]
  change Summable g
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n => norm_nonneg _
  have hg_eq : ∀ n, n ≠ 0 → g n = |(E.LFunction n : ℝ)| / (n : ℝ) ^ 2 := by
    intro n hn
    simp only [g, LSeries.term_def, if_neg hn, norm_div]
    have hnum : ‖(E.LFunction n : ℂ)‖ = |(E.LFunction n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hden : ‖((n : ℂ) ^ (2 : ℂ))‖ = (n : ℝ) ^ 2 := by
      have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
      rw [h2, Complex.cpow_natCast, norm_pow, Complex.norm_natCast]
    rw [hnum, hden]
  have hmult_L : E.LFunction.IsMultiplicative := lFunction_isMultiplicative E
  have hg_mult : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n hm hn hcop
    rw [hg_eq (m * n) (mul_ne_zero hm hn), hg_eq m hm, hg_eq n hn,
      hmult_L.2 hcop, Int.cast_mul, abs_mul, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  have hprime_bounds : ∀ p : ℕ, p.Prime →
      (∀ k : ℕ, g (p ^ k) ≤ (3 / 4 : ℝ) ^ k) ∧
      (40000 ≤ p → ∀ k : ℕ, |(E.LFunction (p ^ k) : ℝ)| ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
    intro p hp
    let v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
    have hv0_p : (Rat.HeightOneSpectrum.primesEquiv v₀).1 = p := by simp [v₀]
    obtain ⟨hb1, hb2⟩ := localPowerSeries_coeff_bounds E v₀
    rw [hv0_p] at hb1 hb2
    refine ⟨fun k => ?_, fun hp_big k => ?_⟩
    · rw [hg_eq (p ^ k) (pow_ne_zero k hp.ne_zero), lFunction_prime_pow_eq E hp k]
      exact hb1 k
    · rw [lFunction_prime_pow_eq E hp k]
      exact hb2 hp_big k
  let S : Finset ℕ := (Finset.range 40000).filter Nat.Prime
  have hpseries : Summable (fun m : ℕ => ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine summable_of_sum_range_le
    (c := (4 : ℝ) ^ S.card * ∑' m : ℕ, ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹) hg_nonneg fun N => ?_
  rcases eq_or_ne N 0 with rfl | hN_ne
  · simp only [Finset.range_zero, Finset.sum_empty]
    have htsum_nn : 0 ≤ ∑' m : ℕ, ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹ :=
      tsum_nonneg fun _ => by positivity
    exact mul_nonneg (by positivity) htsum_nn
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
  -- Split each positive n < N into its S-smooth part and ≥40000-prime part
  let smoothPart : ℕ → ℕ := fun n => ∏ p ∈ S, p ^ (n.factorization p)
  let roughPart : ℕ → ℕ := fun n =>
    ∏ p ∈ n.primeFactors.filter (fun p => 40000 ≤ p), p ^ (n.factorization p)
  have hsplit : ∀ n : ℕ, n ≠ 0 →
      smoothPart n * roughPart n = n ∧
      Nat.Coprime (smoothPart n) (roughPart n) ∧
      smoothPart n ≠ 0 ∧ roughPart n ≠ 0 := by
    intro n hn
    have hfac : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n :=
      Nat.prod_factorization_pow_eq_self hn
    have hS_eq : smoothPart n = ∏ p ∈ n.primeFactors.filter (fun p => p < 40000),
        p ^ (n.factorization p) := by
      have hsub : n.primeFactors.filter (fun p => p < 40000) ⊆ S := by
        intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
      rw [← Finset.prod_subset hsub]
      intro p hpS hnot
      have hnp : p ∉ n.primeFactors := by
        intro hmem
        apply hnot
        exact Finset.mem_filter.mpr ⟨hmem, Finset.mem_range.mp (Finset.mem_filter.mp hpS).1⟩
      have hfz : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hnp
      rw [hfz, pow_zero]
    have hprod_eq : smoothPart n * roughPart n = n := by
      rw [hS_eq]
      dsimp only [roughPart]
      have hdisj : Disjoint (n.primeFactors.filter fun p => p < 40000)
          (n.primeFactors.filter fun p => 40000 ≤ p) :=
        Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
      rw [← Finset.prod_union hdisj]
      have hunion : n.primeFactors.filter (fun p => p < 40000) ∪
          n.primeFactors.filter (fun p => 40000 ≤ p) = n.primeFactors := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_ge p 40000 with hlt | hge
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hge⟩
      rw [hunion, hfac]
    have hs_ne : smoothPart n ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod_eq; exact hn hprod_eq.symm
    have hr_ne : roughPart n ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod_eq; exact hn hprod_eq.symm
    have hcop : Nat.Coprime (smoothPart n) (roughPart n) := by
      rw [hS_eq]
      refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hpp := Nat.prime_of_mem_primeFactors hp'.1
      have hqp := Nat.prime_of_mem_primeFactors hq'.1
      have hpq : p ≠ q := by omega
      exact ((Nat.coprime_primes hpp hqp).mpr hpq).pow _ _
    exact ⟨hprod_eq, hcop, hs_ne, hr_ne⟩
  have hrough_bound : ∀ n : ℕ, n ≠ 0 →
      g (roughPart n) ≤ ((roughPart n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
    intro n hn
    obtain ⟨_, _, _, hr_ne⟩ := hsplit n hn
    rw [hg_eq (roughPart n) hr_ne]
    have hrmult : E.LFunction (roughPart n) =
        ∏ p ∈ n.primeFactors.filter (fun p => 40000 ≤ p),
          E.LFunction (p ^ (n.factorization p)) := by
      dsimp only [roughPart]
      have hpair : (↑(n.primeFactors.filter fun p => 40000 ≤ p) : Set ℕ).Pairwise
          (Nat.Coprime on fun p => p ^ n.factorization p) := by
        intro p hp q hq hpq
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        exact ((Nat.coprime_primes hpp hqp).mpr hpq).pow _ _
      exact hmult_L.map_prod (fun p => p ^ n.factorization p) _ hpair
    have habs_le : |(E.LFunction (roughPart n) : ℝ)| ≤ (roughPart n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [hrmult, Int.cast_prod, finset_abs_prod]
      calc ∏ p ∈ n.primeFactors.filter (fun p => 40000 ≤ p),
              |(E.LFunction (p ^ (n.factorization p)) : ℝ)|
          ≤ ∏ p ∈ n.primeFactors.filter (fun p => 40000 ≤ p),
              ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
            have hp' := Finset.mem_filter.mp hp
            exact (hprime_bounds p (Nat.prime_of_mem_primeFactors hp'.1)).2 hp'.2 _
        _ = (roughPart n : ℝ) ^ ((3 : ℝ) / 4) :=
            finset_prod_rpow_nat _ (fun p => p ^ (n.factorization p)) ((3 : ℝ) / 4)
    have hr_pos : (0 : ℝ) < (roughPart n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr_ne
    have hdiv_eq : (roughPart n : ℝ) ^ ((3 : ℝ) / 4) / (roughPart n : ℝ) ^ 2 =
        ((roughPart n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
      have hmul_pow : (roughPart n : ℝ) ^ ((3 : ℝ) / 4) * (roughPart n : ℝ) ^ ((5 : ℝ) / 4) =
          (roughPart n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hr_pos]
        norm_num
      rw [div_eq_iff (by positivity), inv_mul_eq_iff_eq_mul₀ (by positivity)]
      linarith
    calc |(E.LFunction (roughPart n) : ℝ)| / (roughPart n : ℝ) ^ 2
        ≤ (roughPart n : ℝ) ^ ((3 : ℝ) / 4) / (roughPart n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right habs_le (by positivity)
      _ = ((roughPart n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := hdiv_eq
  have hsmooth_prod : ∀ e : S → Fin N,
      g (∏ p : S, p.1 ^ (e p).1) = ∏ p : S, g (p.1 ^ (e p).1) := by
    intro e
    have hprod_ne : (∏ p : S, p.1 ^ (e p).1) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
      exact pow_ne_zero _ (Finset.mem_filter.mp p.2).2.ne_zero
    rw [hg_eq _ hprod_ne]
    have hLprod : E.LFunction (∏ p : S, p.1 ^ (e p).1) = ∏ p : S, E.LFunction (p.1 ^ (e p).1) := by
      refine hmult_L.map_prod (fun p : S => p.1 ^ (e p).1) Finset.univ fun p _ q _ hpq => ?_
      have hpp := (Finset.mem_filter.mp p.2).2
      have hqp := (Finset.mem_filter.mp q.2).2
      have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
    rw [hLprod, Int.cast_prod, finset_abs_prod, Nat.cast_prod, ← Finset.prod_pow,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact (hg_eq _ (pow_ne_zero _ (Finset.mem_filter.mp p.2).2.ne_zero)).symm
  -- Embed positive n < N into (S → Fin N) × Finset.range N
  let posN : Finset ℕ := (Finset.range N).filter (· ≠ 0)
  have hrange_eq : ∑ n ∈ Finset.range N, g n = ∑ n ∈ posN, g n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    have hn0 : n = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
    subst hn0
    simp [g, LSeries.term_zero]
  let w : (S → Fin N) × ℕ → ℝ := fun pair =>
    (∏ p : S, g (p.1 ^ (pair.1 p).1)) * ((pair.2 : ℝ) ^ ((5 : ℝ) / 4))⁻¹
  have hw_nn : ∀ pair, 0 ≤ w pair := fun pair =>
    mul_nonneg (Finset.prod_nonneg fun p _ => hg_nonneg _) (by positivity)
  have hfac_lt : ∀ n ∈ posN, ∀ p : S, n.factorization p.1 < N := by
    intro n hn p
    have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hn_ne : n ≠ 0 := (Finset.mem_filter.mp hn).2
    have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp p.2).2.two_le
    have hdvd : p.1 ^ n.factorization p.1 ∣ n := Nat.ordProj_dvd n p.1
    have hle : p.1 ^ n.factorization p.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne) hdvd
    have h2pow : 2 ^ n.factorization p.1 ≤ p.1 ^ n.factorization p.1 := Nat.pow_le_pow_left hp2 _
    have hlt2 : n.factorization p.1 < 2 ^ n.factorization p.1 :=
      nat_lt_two_pow_self (n.factorization p.1)
    omega
  have hrough_lt : ∀ n ∈ posN, roughPart n < N := by
    intro n hn
    have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hn_ne : n ≠ 0 := (Finset.mem_filter.mp hn).2
    obtain ⟨hprod, _, hs_ne, _⟩ := hsplit n hn_ne
    have hs1 : 1 ≤ smoothPart n := Nat.pos_of_ne_zero hs_ne
    have hle : roughPart n ≤ n := by
      calc roughPart n = 1 * roughPart n := (one_mul _).symm
        _ ≤ smoothPart n * roughPart n := Nat.mul_le_mul_right _ hs1
        _ = n := hprod
    omega
  let ψ : ℕ → (S → Fin N) × ℕ := fun n =>
    (fun p : S => if h : n ∈ posN then ⟨n.factorization p.1, hfac_lt n h p⟩ else ⟨0, hN_pos⟩,
      roughPart n)
  have hψ_mem : ∀ n ∈ posN, ψ n ∈ (Finset.univ : Finset (S → Fin N)) ×ˢ Finset.range N := by
    intro n hn
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hrough_lt n hn)⟩
  have hψ_inj : Set.InjOn ψ posN := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 : roughPart n₁ = roughPart n₂ := congrArg Prod.snd heq
    have hs_eq : smoothPart n₁ = smoothPart n₂ := by
      dsimp only [smoothPart]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfp := congrFun h1 ⟨p, hp⟩
      simp only [ψ, dif_pos hn₁, dif_pos hn₂, Fin.mk.injEq] at hfp
      rw [hfp]
    have hne1 : n₁ ≠ 0 := (Finset.mem_filter.mp hn₁).2
    have hne2 : n₂ ≠ 0 := (Finset.mem_filter.mp hn₂).2
    rw [← (hsplit n₁ hne1).1, ← (hsplit n₂ hne2).1, hs_eq, h2]
  have hterm_le : ∀ n ∈ posN, g n ≤ w (ψ n) := by
    intro n hn
    have hne : n ≠ 0 := (Finset.mem_filter.mp hn).2
    obtain ⟨hprod, hcop, hs_ne, hr_ne⟩ := hsplit n hne
    have hgn : g n = g (smoothPart n) * g (roughPart n) := by
      rw [← hprod]
      exact hg_mult _ _ hs_ne hr_ne hcop
    have hsm_eq : g (smoothPart n) = ∏ p : S, g (p.1 ^ ((ψ n).1 p).1) := by
      have hsm_coe : smoothPart n = ∏ p : S, p.1 ^ ((ψ n).1 p).1 := by
        dsimp only [smoothPart, ψ]
        rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun p _ => ?_
        simp only [dif_pos hn]
      rw [hsm_coe, hsmooth_prod]
    rw [hgn, hsm_eq]
    exact mul_le_mul_of_nonneg_left (hrough_bound n hne)
      (Finset.prod_nonneg fun p _ => hg_nonneg _)
  have hsum1 : ∑ n ∈ posN, g n ≤ ∑ pair ∈ (Finset.univ : Finset (S → Fin N)) ×ˢ Finset.range N, w pair := by
    calc ∑ n ∈ posN, g n
        ≤ ∑ n ∈ posN, w (ψ n) := Finset.sum_le_sum hterm_le
      _ = ∑ pair ∈ posN.image ψ, w pair := (Finset.sum_image hψ_inj).symm
      _ ≤ ∑ pair ∈ (Finset.univ : Finset (S → Fin N)) ×ˢ Finset.range N, w pair :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hψ_mem) (fun pair _ _ => hw_nn pair)
  have hsum_prod : ∑ pair ∈ (Finset.univ : Finset (S → Fin N)) ×ˢ Finset.range N, w pair =
      (∏ p : S, ∑ k : Fin N, g (p.1 ^ k.1)) *
        (∑ m ∈ Finset.range N, ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹) := by
    rw [Finset.sum_product]
    dsimp only [w]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    congr 1
    exact (Fintype.prod_sum fun (p : S) (k : Fin N) => g (p.1 ^ k.1)).symm
  have hsmall_le : (∏ p : S, ∑ k : Fin N, g (p.1 ^ k.1)) ≤ (4 : ℝ) ^ S.card := by
    calc ∏ p : S, ∑ k : Fin N, g (p.1 ^ k.1)
        ≤ ∏ _p : S, (4 : ℝ) := by
          refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => hg_nonneg _) fun p _ => ?_
          rw [Fin.sum_univ_eq_sum_range (fun k => g (p.1 ^ k)) N]
          exact (Finset.sum_le_sum fun k _ =>
            (hprime_bounds p.1 (Finset.mem_filter.mp p.2).2).1 k).trans (geom_sum_three_fourths_le N)
      _ = (4 : ℝ) ^ Fintype.card S := by simp
      _ = (4 : ℝ) ^ S.card := by rw [Fintype.card_coe]
  have hrough_sum_le : ∑ m ∈ Finset.range N, ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹ ≤
      ∑' m : ℕ, ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹ :=
    hpseries.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
  rw [hrange_eq]
  calc ∑ n ∈ posN, g n
      ≤ (∏ p : S, ∑ k : Fin N, g (p.1 ^ k.1)) *
          (∑ m ∈ Finset.range N, ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹) := hsum_prod ▸ hsum1
    _ ≤ (4 : ℝ) ^ S.card * ∑' m : ℕ, ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹ :=
        mul_le_mul hsmall_le hrough_sum_le
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

end WeakBSD_R1_H3_R5_H1_Proof

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5.H1 := by
  intro E _
  exact WeakBSD_R1_H3_R5_H1_Proof.main_summable E
