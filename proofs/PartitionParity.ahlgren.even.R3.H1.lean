import OMAReductions.R_PartitionParity_ahlgren_even_R3

namespace OMA.P_Ahlgren_R3_H1

open PowerSeries

section qbinom
variable {K : Type*} [CommRing K]

private def gb (q : K) : ℕ → ℕ → K
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => gb q N j + q ^ (j + 1) * gb q N (j + 1)

private lemma gb_zero (q : K) (N : ℕ) : gb q N 0 = 1 := by cases N <;> rfl

private lemma gb_succ (q : K) (N j : ℕ) :
    gb q (N + 1) (j + 1) = gb q N j + q ^ (j + 1) * gb q N (j + 1) := rfl

private lemma gb_eq_zero (q : K) : ∀ N j : ℕ, N < j → gb q N j = 0
  | 0, j + 1, _ => rfl
  | N + 1, j + 1, h => by
    rw [gb_succ, gb_eq_zero q N j (by omega), gb_eq_zero q N (j + 1) (by omega)]; simp

private lemma gb_map {L : Type*} [CommRing L] (f : K →+* L) (q : K) :
    ∀ N j : ℕ, gb (f q) N j = f (gb q N j)
  | N, 0 => by simp [gb_zero]
  | 0, j + 1 => by simp [gb]
  | N + 1, j + 1 => by
    rw [gb_succ, gb_succ, gb_map f q N j, gb_map f q N (j + 1)]; simp

private lemma tri_succ (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma tri_two (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

private lemma qbinom (q : K) : ∀ (N : ℕ) (a t : K),
    ∏ k ∈ Finset.range N, (a - t * q ^ (k + 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * t ^ p.2 := by
  intro N
  induction N with
  | zero => intro a t; simp [gb_zero]
  | succ N ih =>
    intro a t
    have h1 := Finset.Nat.sum_antidiagonal_succ (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    rw [h1] at h2
    simp only [gb_eq_zero q N (N + 1) (Nat.lt_succ_self N), gb_zero, mul_zero, zero_mul,
      zero_add] at h2
    have hk : ∀ k : ℕ, a - t * q ^ (k + 1 + 1) = a - (t * q) * q ^ (k + 1) := fun k => by ring
    rw [Finset.prod_range_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [hk, ih a (t * q), Finset.sum_mul, gb_zero]
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2 *
            (a - t * q ^ (0 + 1)) -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q (N + 1) (p.2 + 1) *
            a ^ p.1 * t ^ (p.2 + 1) =
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ (p.1 + 1) * (t * q) ^ p.2 -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q N (p.2 + 1) *
            a ^ p.1 * (t * q) ^ (p.2 + 1) := by
      intro p _
      rw [gb_succ, tri_succ]
      ring
    have key2 := Finset.sum_congr rfl key
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key2
    simp only [pow_zero, mul_one, one_mul, Nat.zero_mul, Nat.zero_div] at h2 key2 ⊢
    linear_combination key2 + h2

private def P (q : K) (k : ℕ) : K := ∏ j ∈ Finset.range k, (1 - q ^ (j + 1))

private lemma P_succ (q : K) (k : ℕ) : P q (k + 1) = P q k * (1 - q ^ (k + 1)) :=
  Finset.prod_range_succ _ _

private lemma gb_prod (q : K) : ∀ N j r : ℕ, j + r = N → gb q N j * P q j * P q r = P q N
  | 0, j, r, h => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 0 := by omega
    simp [gb_zero, P]
  | N + 1, 0, r, h => by
    obtain rfl : r = N + 1 := by omega
    simp [gb_zero, P]
  | N + 1, j + 1, 0, h => by
    obtain rfl : j = N := by omega
    have h1 := gb_prod q j j 0 (by omega)
    rw [gb_succ, gb_eq_zero q j (j + 1) (by omega), P_succ q j]
    linear_combination (1 - q ^ (j + 1)) * h1
  | N + 1, j + 1, r + 1, h => by
    obtain rfl : N = j + r + 1 := by omega
    have h1 := gb_prod q (j + r + 1) j (r + 1) (by omega)
    have h2 := gb_prod q (j + r + 1) (j + 1) r (by omega)
    rw [P_succ q r] at h1
    rw [P_succ q j] at h2
    rw [gb_succ, P_succ q j, P_succ q r, P_succ q (j + r + 1)]
    linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * (1 - q ^ (r + 1)) * h2

private lemma prod_neg_pow (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (-q ^ (k + 1)) = (-1) ^ m * q ^ (m * (m + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, tri_succ]; ring

private lemma prodU (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1)) =
      (-1) ^ m * q ^ (m * (m + 1) / 2) * P q m := by
  have hr := Finset.prod_range_reflect (fun j => 1 - q ^ (j + 1)) m
  rw [← prod_neg_pow, P, ← hr, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have : q ^ (m + 1) = q ^ (k + 1) * q ^ (m - 1 - k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

private lemma prodV (q : K) (m : ℕ) :
    ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1)) =
      (q ^ (m + 1)) ^ m * P q m := by
  rw [Finset.prod_Ico_eq_prod_range, show 2 * m + 1 - (m + 1) = m by omega, P,
    show (q ^ (m + 1)) ^ m = ∏ _k ∈ Finset.range m, q ^ (m + 1) by simp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [show m + 1 + k + 1 = (m + 1) + (k + 1) by ring, pow_add]; ring

private lemma deriv_id (q : K) (m : ℕ) :
    (∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1))) * (-q ^ (m + 1) *
        ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1),
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 * (q ^ (m + 1)) ^ p.1 *
          (p.2 : K) := by
  have h := qbinom (Polynomial.C q) (2 * m + 1) (Polynomial.C (q ^ (m + 1))) Polynomial.X
  rw [← Finset.prod_range_mul_prod_Ico _ (by omega : m ≤ 2 * m + 1),
    Finset.prod_eq_prod_Ico_succ_bot (by omega : m < 2 * m + 1)] at h
  have hterm : ∀ p : ℕ × ℕ,
      (-1 : Polynomial K) ^ p.2 * Polynomial.C q ^ (p.2 * (p.2 + 1) / 2) *
          gb (Polynomial.C q) (2 * m + 1) p.2 * Polynomial.C (q ^ (m + 1)) ^ p.1 *
          Polynomial.X ^ p.2 =
        Polynomial.C ((-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 *
          (q ^ (m + 1)) ^ p.1) * Polynomial.X ^ p.2 := by
    intro p
    rw [gb_map Polynomial.C]; simp
  simp only [hterm] at h
  have h' := congrArg (fun F => Polynomial.eval 1 (Polynomial.derivative F)) h
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.derivative_sub,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
    zero_sub, one_mul, mul_zero, zero_mul,
    sub_self, add_zero, zero_add, Polynomial.eval_neg] at h'
  rw [← h']

private lemma anti_fold {α : Type*} [AddCommMonoid α] (F : ℕ × ℕ → α) (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1), F p =
      ∑ i ∈ Finset.range (m + 1), (F (m - i, m + 1 + i) + F (m + 1 + i, m - i)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_add_sum_Ico (fun k => F (k, 2 * m + 1 - k))
      (show m + 1 ≤ (2 * m + 1).succ by omega), Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show m + 1 - 1 - i = m - i by omega, show 2 * m + 1 - (m - i) = m + 1 + i by omega]
  · rw [Finset.sum_Ico_eq_sum_range, show (2 * m + 1).succ - (m + 1) = m + 1 by omega]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show 2 * m + 1 - (m + 1 + i) = m - i by omega]

private lemma ex1 (i d : ℕ) : (i + d + 1 + i) * (i + d + 1 + i + 1) / 2 + (i + d + 1) * d =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two (i + d + 1 + i)
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

private lemma ex2 (i d : ℕ) : d * (d + 1) / 2 + (i + d + 1) * (i + d + 1 + i) =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two d
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

private lemma star [IsDomain K] (q : K) (hq : q ≠ 0) (m : ℕ) :
    P q m ^ 2 = ∑ i ∈ Finset.range (m + 1), (-1) ^ i * q ^ (i * (i + 1) / 2) *
      (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
        ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i)) := by
  have h := deriv_id q m
  rw [prodU, prodV, anti_fold] at h
  dsimp only at h
  have hs : ∀ i ∈ Finset.range (m + 1),
      ((-1) ^ (m + 1 + i) * q ^ ((m + 1 + i) * (m + 1 + i + 1) / 2) *
          gb q (2 * m + 1) (m + 1 + i) * (q ^ (m + 1)) ^ (m - i) * ((m + 1 + i : ℕ) : K) +
        (-1) ^ (m - i) * q ^ ((m - i) * (m - i + 1) / 2) * gb q (2 * m + 1) (m - i) *
          (q ^ (m + 1)) ^ (m + 1 + i) * ((m - i : ℕ) : K)) =
      ((-1) ^ (m + 1) * q ^ (m * (m + 1) / 2 + (m + 1) * (m + 1))) *
        ((-1) ^ i * q ^ (i * (i + 1) / 2) *
          (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
            ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i))) := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simp only [Nat.add_sub_cancel_left]
    have hp1 : q ^ ((i + d + 1 + i) * (i + d + 1 + i + 1) / 2) * (q ^ (i + d + 1)) ^ d =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex1]
    have hp2 : q ^ (d * (d + 1) / 2) * (q ^ (i + d + 1)) ^ (i + d + 1 + i) =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex2]
    have hsq : (-1 : K) ^ i * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hsgn : (-1 : K) ^ (i + d + 1 + i) = -(-1) ^ d := by
      rw [show i + d + 1 + i = 2 * i + d + 1 by ring, pow_succ, pow_add, pow_mul]; simp
    rw [hsgn]
    linear_combination
      (-(-1) ^ d * gb q (2 * (i + d) + 1) (i + d + 1 + i) *
        ((i + d + 1 + i : ℕ) : K)) * hp1 +
      ((-1) ^ d * gb q (2 * (i + d) + 1) d * ((d : ℕ) : K)) * hp2 +
      ((-1) ^ d * q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) *
        q ^ (i * (i + 1) / 2) * (((i + d + 1 + i : ℕ) : K) * gb q (2 * (i + d) + 1) (i + d + 1 + i)
          - ((d : ℕ) : K) * gb q (2 * (i + d) + 1) d)) * hsq
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum] at h
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (m + 1) (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero (m * (m + 1) / 2 + (m + 1) * (m + 1)) hq)) ?_
  rw [← h]; ring

end qbinom

section jacobi

private noncomputable def pr (n : ℕ) :
    PowerSeries ℤ →+* (PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) :=
  Ideal.Quotient.mk _

private lemma pr_X_pow (n k : ℕ) (h : n < k) : pr n (X ^ k) = 0 := by
  rw [pr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow X h

private lemma pr_eq (n : ℕ) (f g : PowerSeries ℤ) (h : pr n f = pr n g) : coeff n f = coeff n g := by
  rw [pr, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have h' := h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h'

private lemma pr_P (n : ℕ) : ∀ k : ℕ, n ≤ k → pr n (P X k) = pr n (P X n) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [P_succ, map_mul, ih, map_sub, map_one, pr_X_pow n (k + 1) (by omega), sub_zero, mul_one]

private lemma constantCoeff_P (n : ℕ) : constantCoeff (P (X : PowerSeries ℤ) n) = 1 := by
  simp [P, map_prod]

private lemma isUnit_pr_P (n : ℕ) : IsUnit (pr n (P X n)) := by
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_P]
  exact isUnit_one

private lemma pr_gb (n j r : ℕ) (hj : n ≤ j) (hr : n ≤ r) :
    pr n (gb X (j + r) j) * pr n (P X n) = 1 := by
  have h := congrArg (pr n) (gb_prod (X : PowerSeries ℤ) (j + r) j r rfl)
  rw [map_mul, map_mul, pr_P n j hj, pr_P n r hr, pr_P n (j + r) (by omega)] at h
  exact (isUnit_pr_P n).mul_right_cancel (h.trans (one_mul _).symm)

private noncomputable def J (M : ℕ) : PowerSeries ℤ :=
  ∑ i ∈ Finset.range M, (-1) ^ i * ((2 * i + 1 : ℕ) : PowerSeries ℤ) * X ^ (i * (i + 1) / 2)

private lemma le_tri (i : ℕ) : i ≤ i * (i + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases i with _ | i
  · simp
  · nlinarith

private lemma pr_J (n : ℕ) : ∀ M : ℕ, n + 1 ≤ M → pr n (J M) = pr n (J (n + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have := le_tri M
    rw [J, Finset.sum_range_succ, map_add, map_mul, pr_X_pow n _ (by omega), mul_zero, add_zero]
    exact ih

private lemma jac (n : ℕ) : pr n (P X n) ^ 3 = pr n (J (n + 1)) := by
  rw [← pr_J n (2 * n + 1) (by omega)]
  have h := congrArg (pr n) (star (X : PowerSeries ℤ) X_ne_zero (2 * n))
  rw [map_pow, pr_P n (2 * n) (by omega), map_sum] at h
  rw [show pr n (P X n) ^ 3 = pr n (P X n) ^ 2 * pr n (P X n) from pow_succ _ 2, h,
    Finset.sum_mul, J, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases hin : i ≤ n
  · have g1 := pr_gb n (2 * n + 1 + i) (2 * n - i) (by omega) (by omega)
    have g2 := pr_gb n (2 * n - i) (2 * n + 1 + i) (by omega) (by omega)
    rw [show 2 * n + 1 + i + (2 * n - i) = 2 * (2 * n) + 1 by omega] at g1
    rw [show 2 * n - i + (2 * n + 1 + i) = 2 * (2 * n) + 1 by omega] at g2
    have hc : ((2 * n + 1 + i : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) -
        ((2 * n - i : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) =
        ((2 * i + 1 : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) := by
      rw [← Nat.cast_sub (by omega)]; congr 1; omega
    simp only [map_mul, map_pow, map_neg, map_one, map_sub, map_natCast, mul_assoc, sub_mul,
      g1, g2, mul_one, hc]
    ring
  · have := le_tri i
    simp only [map_mul, pr_X_pow n (i * (i + 1) / 2) (by omega), mul_zero, zero_mul]

private lemma coeff_J_eq_zero (m : ℕ) (hm : ∀ i : ℕ, i * (i + 1) / 2 ≠ m) :
    coeff m (J (m + 1)) = 0 := by
  rw [J, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hne : m ≠ i * (i + 1) / 2 := (hm i).symm
  have hterm : (-1 : PowerSeries ℤ) ^ i * ((2 * i + 1 : ℕ) : PowerSeries ℤ) * X ^ (i * (i + 1) / 2) =
      C ((-1 : ℤ) ^ i * ((2 * i + 1 : ℕ) : ℤ)) * X ^ (i * (i + 1) / 2) := by
    rw [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [hterm, coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]

end jacobi

section mod2

private noncomputable def pr2 (n : ℕ) :
    PowerSeries (ZMod 2) →+* (PowerSeries (ZMod 2) ⧸ Ideal.span {(X : PowerSeries (ZMod 2)) ^ (n + 1)}) :=
  Ideal.Quotient.mk _

private lemma pr2_X_pow (n k : ℕ) (h : n < k) : pr2 n ((X : (ZMod 2)⟦X⟧) ^ k) = 0 := by
  rw [pr2, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow X h

private lemma pr2_eq_of_coeff (n : ℕ) (f g : (ZMod 2)⟦X⟧) (h : ∀ k ≤ n, coeff k f = coeff k g) :
    pr2 n f = pr2 n g := by
  rw [pr2, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro d hd
  rw [map_sub, h d (by omega), sub_self]

private lemma pr2_coeff_eq (n : ℕ) (f g : (ZMod 2)⟦X⟧) (h : pr2 n f = pr2 n g) :
    ∀ k ≤ n, coeff k f = coeff k g := by
  rw [pr2, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  intro k hk
  have h' := h k (by omega)
  rwa [map_sub, sub_eq_zero] at h'

private lemma coeff_pentagonalSeries_eq_P (n k : ℕ) (hk : k ≤ n) :
    coeff k (pentagonalSeries (ZMod 2)) = coeff k (P (X : (ZMod 2)⟦X⟧) n) := by
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) k)
  let s : Finset ℕ := s₀ ∪ Finset.range n
  have hs1 : coeff k (∏ i ∈ s, (1 - (X : (ZMod 2)⟦X⟧) ^ (i + 1))) =
      coeff k (pentagonalSeries (ZMod 2)) :=
    hs₀ s Finset.subset_union_left
  rw [← hs1]
  refine pr2_coeff_eq n _ _ ?_ k hk
  have htail : pr2 n (∏ i ∈ s \ Finset.range n, (1 - (X : (ZMod 2)⟦X⟧) ^ (i + 1))) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro i hi
    have hnot : i ∉ Finset.range n := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_range] at hnot
    rw [map_sub, map_one, pr2_X_pow n (i + 1) (by omega), sub_zero]
  rw [← Finset.prod_sdiff (Finset.subset_union_right : Finset.range n ⊆ s), map_mul, htail, one_mul]
  rfl

private lemma map_P_int_zmod2 (n : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (P (X : PowerSeries ℤ) n) =
      P (X : PowerSeries (ZMod 2)) n := by
  simp only [P, map_prod, map_sub, map_one, map_pow, PowerSeries.map_X]

lemma coeff_E_cube_eq_zero (m : ℕ) (hm : ∀ i : ℕ, i * (i + 1) / 2 ≠ m) :
    coeff m (pentagonalSeries (ZMod 2) ^ 3) = 0 := by
  have hpr : pr2 m (pentagonalSeries (ZMod 2)) = pr2 m (P (X : (ZMod 2)⟦X⟧) m) :=
    pr2_eq_of_coeff m _ _ (fun k hk => coeff_pentagonalSeries_eq_P m k hk)
  have hpr3 : pr2 m (pentagonalSeries (ZMod 2) ^ 3) = pr2 m (P (X : (ZMod 2)⟦X⟧) m ^ 3) := by
    rw [map_pow, map_pow, hpr]
  have hc1 : coeff m (pentagonalSeries (ZMod 2) ^ 3) = coeff m (P (X : (ZMod 2)⟦X⟧) m ^ 3) :=
    pr2_coeff_eq m _ _ hpr3 m le_rfl
  have hjac : coeff m (P (X : PowerSeries ℤ) m ^ 3) = coeff m (J (m + 1)) := by
    apply pr_eq m
    rw [map_pow]
    exact jac m
  have hc2 : coeff m (P (X : (ZMod 2)⟦X⟧) m ^ 3) =
      (Int.castRingHom (ZMod 2)) (coeff m (P (X : PowerSeries ℤ) m ^ 3)) := by
    rw [← PowerSeries.coeff_map, map_pow, map_P_int_zmod2]
  rw [hc1, hc2, hjac, coeff_J_eq_zero m hm, map_zero]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  revert x; decide

private lemma coeff_sq_zmod2 (f : (ZMod 2)⟦X⟧) (m : ℕ) :
    coeff m (f ^ 2) = if 2 ∣ m then coeff (m / 2) f else 0 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change ∑ i ∈ Finset.range (m + 1), coeff i f * coeff (m - i) f =
    if 2 ∣ m then coeff (m / 2) f else 0
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : 2 ∣ k + k := ⟨k, by omega⟩
    rw [if_pos h2, show (k + k) / 2 = k by omega]
    rw [← Finset.sum_range_add_sum_Ico (fun i => coeff i f * coeff (k + k - i) f)
      (show k + 1 ≤ k + k + 1 by omega), Finset.sum_range_succ]
    have htail : ∑ i ∈ Finset.Ico (k + 1) (k + k + 1), coeff i f * coeff (k + k - i) f =
        ∑ i ∈ Finset.range k, coeff i f * coeff (k + k - i) f := by
      rw [Finset.sum_Ico_eq_sum_range, show k + k + 1 - (k + 1) = k by omega,
        ← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show k + 1 + (k - 1 - i) = k + k - i by omega,
        show k + k - (k + k - i) = i by omega, mul_comm]
    rw [htail, show k + k - k = k by omega, zmod2_mul_self]
    have hpair : (∑ i ∈ Finset.range k, coeff i f * coeff (k + k - i) f) + coeff k f +
        (∑ i ∈ Finset.range k, coeff i f * coeff (k + k - i) f) =
        ((∑ i ∈ Finset.range k, coeff i f * coeff (k + k - i) f) +
          (∑ i ∈ Finset.range k, coeff i f * coeff (k + k - i) f)) + coeff k f := by ring
    rw [hpair, zmod2_add_self, zero_add]
  · have h2 : ¬ 2 ∣ 2 * k + 1 := by omega
    rw [if_neg h2]
    rw [← Finset.sum_range_add_sum_Ico (fun i => coeff i f * coeff (2 * k + 1 - i) f)
      (show k + 1 ≤ 2 * k + 1 + 1 by omega)]
    have htail : ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1 + 1), coeff i f * coeff (2 * k + 1 - i) f =
        ∑ i ∈ Finset.range (k + 1), coeff i f * coeff (2 * k + 1 - i) f := by
      rw [Finset.sum_Ico_eq_sum_range, show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega,
        ← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show k + 1 + (k + 1 - 1 - i) = 2 * k + 1 - i by omega,
        show 2 * k + 1 - (2 * k + 1 - i) = i by omega, mul_comm]
    rw [htail, zmod2_add_self]

private lemma expand_two_eq_sq (f : (ZMod 2)⟦X⟧) :
    expand 2 (by decide) f = f ^ 2 := by
  ext m
  rw [coeff_expand, coeff_sq_zmod2]

lemma expand_four_eq_pow4 (f : (ZMod 2)⟦X⟧) :
    expand 4 (by decide) f = f ^ 4 := by
  have h := expand_mul 2 (by decide) 2 (by decide) f
  change expand 4 (by decide) f = expand 2 (by decide) (expand 2 (by decide) f) at h
  rw [h, expand_two_eq_sq, expand_two_eq_sq]
  ring

lemma expand_sixteen_eq_pow16 (f : (ZMod 2)⟦X⟧) :
    expand 16 (by decide) f = f ^ 16 := by
  have h := expand_mul 4 (by decide) 4 (by decide) f
  change expand 16 (by decide) f = expand 4 (by decide) (expand 4 (by decide) f) at h
  rw [h, expand_four_eq_pow4, expand_four_eq_pow4]
  ring

lemma tri_add_four_tri_mod_nine (i j : ℕ) :
    (i * (i + 1) / 2 + 4 * (j * (j + 1) / 2)) % 9 ≠ 2 := by
  intro h
  have h2 : (i * (i + 1) + 4 * (j * (j + 1))) % 9 = 4 := by
    have hi := tri_two i
    have hj := tri_two j
    omega
  have hred : (i * (i + 1) + 4 * (j * (j + 1))) % 9 =
      ((i % 9) * (i % 9 + 1) + 4 * ((j % 9) * (j % 9 + 1))) % 9 := by
    have hi : i = 9 * (i / 9) + i % 9 := (Nat.div_add_mod i 9).symm
    have hj : j = 9 * (j / 9) + j % 9 := (Nat.div_add_mod j 9).symm
    have hdiff : i * (i + 1) + 4 * (j * (j + 1)) =
        ((i % 9) * (i % 9 + 1) + 4 * ((j % 9) * (j % 9 + 1))) +
          9 * (9 * (i / 9) ^ 2 + (i / 9) * (2 * (i % 9) + 1) +
            4 * (9 * (j / 9) ^ 2 + (j / 9) * (2 * (j % 9) + 1))) := by
      conv_lhs => rw [hi, hj]
      ring
    rw [hdiff, Nat.add_mul_mod_self_left]
  rw [hred] at h2
  have htab : ∀ a < 9, ∀ b < 9, (a * (a + 1) + 4 * (b * (b + 1))) % 9 ≠ 4 := by decide
  exact htab (i % 9) (Nat.mod_lt i (by decide)) (j % 9) (Nat.mod_lt j (by decide)) h2

end mod2

section pe
open PowerSeries.WithPiTopology

lemma pe :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) * pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := fun i => by
    simpa [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i + 1) : (ZMod 2)⟦X⟧)) (by simp)
  simp_rw [h2]
  exact tprod_one

end pe

end OMA.P_Ahlgren_R3_H1

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R3.H1 := by
  intro n hn
  have hmul :
      PowerSeries.expand 16 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)) =
      PowerSeries.pentagonalSeries (ZMod 2) ^ 3 *
        PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries (ZMod 2) ^ 3) := by
    rw [OMA.P_Ahlgren_R3_H1.expand_sixteen_eq_pow16,
      OMA.P_Ahlgren_R3_H1.expand_four_eq_pow4]
    have hpe := OMA.P_Ahlgren_R3_H1.pe
    have h1 : PowerSeries.pentagonalSeries (ZMod 2) ^ 16 *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)) =
        PowerSeries.pentagonalSeries (ZMod 2) ^ 15 *
        ((PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)) *
          PowerSeries.pentagonalSeries (ZMod 2)) := by ring
    rw [h1, hpe, mul_one]
    ring
  rw [hmul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_eq_zero
  intro a ha
  have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  change PowerSeries.coeff a (PowerSeries.pentagonalSeries (ZMod 2) ^ 3) *
      PowerSeries.coeff (n - a)
        (PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries (ZMod 2) ^ 3)) = 0
  rw [PowerSeries.coeff_expand]
  split_ifs with h4
  · rcases h4 with ⟨b, hb⟩
    rw [hb, Nat.mul_div_cancel_left b (by decide)]
    by_cases hi : ∃ i : ℕ, i * (i + 1) / 2 = a
    · rcases hi with ⟨i, hi⟩
      by_cases hj : ∃ j : ℕ, j * (j + 1) / 2 = b
      · rcases hj with ⟨j, hj⟩
        exfalso
        apply OMA.P_Ahlgren_R3_H1.tri_add_four_tri_mod_nine i j
        have heq : i * (i + 1) / 2 + 4 * (j * (j + 1) / 2) = n := by omega
        rw [heq]
        exact hn
      · push_neg at hj
        rw [OMA.P_Ahlgren_R3_H1.coeff_E_cube_eq_zero b hj, mul_zero]
    · push_neg at hi
      rw [OMA.P_Ahlgren_R3_H1.coeff_E_cube_eq_zero a hi, zero_mul]
  · rw [mul_zero]
