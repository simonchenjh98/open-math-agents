import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H1

Strict descent at the right boundary `r = c = (m + 3) / 3` for all `l ≥ 1` and `m ≥ 2`.

Proof structure:
1. Monotonicity in `m`: for fixed `l ≥ 1`, `c ≥ 1`, and `c + 1 ≤ m`, the ratio
   `C(m, c + 1)^l / ∑_{i ≤ c} C(m, i)^l` is nondecreasing in `m`. Thus `m ≤ 3c - 1`
   reduces `l = 1` to `m = 3c - 1`, and `l ≥ 2` to `m = 3c`.
2. Case `l = 1` (`m = 3c - 1`): triple Pascal gives the exact recurrence
   `2 (c + 1) (c + 2) (8 Δ(c) - Δ(c + 1)) = 60 C(3c - 1, c)` for
   `Δ(c) = ∑_{i ≤ c} C(3c - 1, i) - C(3c - 1, c + 1)`.
   If `Δ(c) ≤ 0`, then `Δ(c + 1 + t) ≤ -8^t` for all `t`, contradicting
   `4^n C(3n - 1, n + 1) ≤ 27^n` at `t = 20 (c + 1)` since `27^21 < 32^20`.
3. Case `l ≥ 2` (`m = 3k`, `k ≥ 1`):
   - Pure `ℕ` weighted denominator lower bound:
     `2^l (k + 1)^(l - 1) D(k, l) ≤ (k + 2)^(l - 1) D(k + 1, l)`.
   - Exact `l = 2` identity via Vandermonde (`Nat.sum_range_choose_sq`):
     `(k + 1) D(k + 1, 2) = (4k + 2) D(k, 2)`.
   - Uniform Bernoulli lower bound on `∑_{i ≤ k} C(3k, i)^l / C(3k, k)^l` via an exact
     telescoping sum identity for `∑_{j ≤ k} (3j^2 - j) x^j`.
-/

namespace OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H1

private lemma four_mul_le_add_sq (u v : ℕ) : 4 * u * v ≤ (u + v) ^ 2 := by
  rcases le_total u v with h | h
  · have hd : u + (v - u) = v := Nat.add_sub_of_le h
    nlinarith
  · have hd : v + (u - v) = u := Nat.add_sub_of_le h
    nlinarith

private lemma amgm_pow_nat (a b n : ℕ) :
    2 * (2 * a * b) ^ n ≤ (a + b) ^ n * (a ^ n + b ^ n) := by
  have h1 : (4 * a * b) ^ n ≤ ((a + b) ^ 2) ^ n :=
    Nat.pow_le_pow_left (four_mul_le_add_sq a b) n
  have h2 : 4 * a ^ n * b ^ n ≤ (a ^ n + b ^ n) ^ 2 :=
    four_mul_le_add_sq (a ^ n) (b ^ n)
  have h3 : (4 * a * b) ^ n * (4 * a ^ n * b ^ n) ≤
      ((a + b) ^ 2) ^ n * (a ^ n + b ^ n) ^ 2 :=
    Nat.mul_le_mul h1 h2
  have hL : (2 * (2 * a * b) ^ n) ^ 2 = (4 * a * b) ^ n * (4 * a ^ n * b ^ n) := by
    rw [show 4 * a * b = 2 * 2 * a * b by ring]
    simp only [mul_pow]
    ring
  have hR : ((a + b) ^ 2) ^ n * (a ^ n + b ^ n) ^ 2 =
      ((a + b) ^ n * (a ^ n + b ^ n)) ^ 2 := by
    rw [← pow_mul, mul_comm 2 n, pow_mul]
    ring
  have hsq : (2 * (2 * a * b) ^ n) ^ 2 ≤ ((a + b) ^ n * (a ^ n + b ^ n)) ^ 2 := by
    rw [hL, ← hR]
    exact h3
  by_contra hlt
  push_neg at hlt
  nlinarith

private lemma denom_step_bound (l k : ℕ) (hl : 1 ≤ l) :
    2 ^ l * (k + 1) ^ (l - 1) * (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l) ≤
      (k + 2) ^ (l - 1) * (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) := by
  set n := l - 1
  have hnl : n + 1 = l := Nat.sub_add_cancel hl
  have hsum : (k + 1) * (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) =
      ∑ i ∈ Finset.range (k + 1),
        ((k + 1 - i) * ((k + 1).choose i) ^ l + (i + 1) * ((k + 1).choose (i + 1)) ^ l) := by
    rw [Finset.sum_add_distrib]
    have hS1 : ∑ i ∈ Finset.range (k + 1), (k + 1 - i) * ((k + 1).choose i) ^ l =
        ∑ i ∈ Finset.range (k + 2), (k + 1 - i) * ((k + 1).choose i) ^ l := by
      rw [Finset.sum_range_succ]
      simp
    have hS2 : ∑ i ∈ Finset.range (k + 1), (i + 1) * ((k + 1).choose (i + 1)) ^ l =
        ∑ i ∈ Finset.range (k + 2), i * ((k + 1).choose i) ^ l := by
      rw [Finset.sum_range_succ']
      simp
    rw [hS1, hS2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← add_mul, Nat.sub_add_cancel hik]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k + 1) * (2 ^ l * (k + 1) ^ n * (k.choose i) ^ l) ≤
        (k + 2) ^ n *
          ((k + 1 - i) * ((k + 1).choose i) ^ l + (i + 1) * ((k + 1).choose (i + 1)) ^ l) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set a := k + 1 - i
    set b := i + 1
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have hab : a + b = k + 2 := by omega
    have hpos : 0 < a ^ n * b ^ n := Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb)
    have hA : a * (k + 1).choose i = (k + 1) * k.choose i := by
      have h := Nat.choose_mul_succ_eq k i
      dsimp only [a]
      linarith
    have hB : b * (k + 1).choose (i + 1) = (k + 1) * k.choose i := by
      have h := Nat.add_one_mul_choose_eq k i
      dsimp only [b]
      linarith
    apply Nat.le_of_mul_le_mul_right _ hpos
    have hR1 : a * ((k + 1).choose i) ^ l * (a ^ n * b ^ n) =
        ((k + 1) * k.choose i) ^ l * b ^ n := by
      calc a * ((k + 1).choose i) ^ l * (a ^ n * b ^ n)
          = (a * a ^ n) * ((k + 1).choose i) ^ (n + 1) * b ^ n := by rw [hnl]; ring
        _ = a ^ (n + 1) * ((k + 1).choose i) ^ (n + 1) * b ^ n := by rw [← pow_succ']
        _ = (a * (k + 1).choose i) ^ (n + 1) * b ^ n := by rw [mul_pow]
        _ = ((k + 1) * k.choose i) ^ l * b ^ n := by rw [hA, hnl]
    have hR2 : b * ((k + 1).choose (i + 1)) ^ l * (a ^ n * b ^ n) =
        ((k + 1) * k.choose i) ^ l * a ^ n := by
      calc b * ((k + 1).choose (i + 1)) ^ l * (a ^ n * b ^ n)
          = (b * b ^ n) * ((k + 1).choose (i + 1)) ^ (n + 1) * a ^ n := by rw [hnl]; ring
        _ = b ^ (n + 1) * ((k + 1).choose (i + 1)) ^ (n + 1) * a ^ n := by rw [← pow_succ']
        _ = (b * (k + 1).choose (i + 1)) ^ (n + 1) * a ^ n := by rw [mul_pow]
        _ = ((k + 1) * k.choose i) ^ l * a ^ n := by rw [hB, hnl]
    have hR : (k + 2) ^ n *
          (a * ((k + 1).choose i) ^ l + b * ((k + 1).choose (i + 1)) ^ l) * (a ^ n * b ^ n) =
        ((k + 1) * k.choose i) ^ l * ((a + b) ^ n * (a ^ n + b ^ n)) := by
      rw [mul_add, add_mul, mul_assoc ((k + 2) ^ n), mul_assoc ((k + 2) ^ n), hR1, hR2, ← hab]
      ring
    have hL : (k + 1) * (2 ^ l * (k + 1) ^ n * (k.choose i) ^ l) * (a ^ n * b ^ n) =
        ((k + 1) * k.choose i) ^ l * (2 * (2 * a * b) ^ n) := by
      rw [← hnl, pow_succ (2 : ℕ) n, mul_pow, pow_succ (k + 1) n]
      simp only [mul_pow]
      ring
    rw [hL, hR]
    exact Nat.mul_le_mul_left _ (amgm_pow_nat a b n)
  have htot := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hsum] at htot
  have htot' : (k + 1) *
        (2 ^ l * (k + 1) ^ n * ∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l) ≤
      (k + 1) *
        ((k + 2) ^ n * ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) := by
    calc (k + 1) * (2 ^ l * (k + 1) ^ n * ∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l)
        ≤ (k + 2) ^ n * ((k + 1) * ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) := htot
      _ = (k + 1) * ((k + 2) ^ n * ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) := by ring
  exact Nat.le_of_mul_le_mul_left htot' (Nat.succ_pos k)

private lemma choose_down_linear (k j : ℕ) (hk : 1 ≤ k) (hj : j ≤ k) :
    ((1 : ℝ) / 2) ^ j * (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2)) *
        ((3 * k).choose k : ℝ) ≤
      ((3 * k).choose (k - j) : ℝ) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    by_cases hneg : 1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ) + 2) ≤ 0
    · have hp1 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (j + 1) := by positivity
      have hp2 : (0 : ℝ) ≤ ((3 * k).choose k : ℝ) := by positivity
      have h1 : ((1 : ℝ) / 2) ^ (j + 1) *
          (1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ) + 2)) *
          ((3 * k).choose k : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp1 hneg) hp2
      exact h1.trans (by positivity)
    · push_neg at hneg
      have hih := ih (by omega)
      have hstepNat := Nat.choose_succ_right_eq (3 * k) (k - (j + 1))
      have hidx1 : k - (j + 1) + 1 = k - j := by omega
      have hidx2 : 3 * k - (k - (j + 1)) = 2 * k + j + 1 := by omega
      rw [hidx1, hidx2] at hstepNat
      have hstepR : ((3 * k).choose (k - j) : ℝ) * ((k : ℝ) - (j : ℝ)) =
          ((3 * k).choose (k - (j + 1)) : ℝ) * (2 * (k : ℝ) + (j : ℝ) + 1) := by
        have hcast : ((3 * k).choose (k - j) : ℝ) * ((k - j : ℕ) : ℝ) =
            ((3 * k).choose (k - (j + 1)) : ℝ) * ((2 * k + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast hstepNat
        rw [Nat.cast_sub (by omega : j ≤ k)] at hcast
        push_cast at hcast
        linarith
      have hden1 : (0 : ℝ) < 2 * (k : ℝ) + (j : ℝ) + 1 := by positivity
      have hden2 : (0 : ℝ) < 4 * (k : ℝ) + 2 := by positivity
      have hrat : (1 / 2 : ℝ) * (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) ≤
          ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + (j : ℝ) + 1) := by
        rw [le_div_iff₀ hden1]
        have hcl : (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) * (4 * (k : ℝ) + 2) =
            4 * (k : ℝ) + 2 - (6 * (j : ℝ) + 2) := by
          field_simp
          ring
        have hmul : (1 / 2 : ℝ) * (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) *
            (2 * (k : ℝ) + (j : ℝ) + 1) * (4 * (k : ℝ) + 2) ≤
            ((k : ℝ) - (j : ℝ)) * (4 * (k : ℝ) + 2) := by
          have hrew : (1 / 2 : ℝ) * (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) *
              (2 * (k : ℝ) + (j : ℝ) + 1) * (4 * (k : ℝ) + 2) =
              (1 / 2 : ℝ) * (2 * (k : ℝ) + (j : ℝ) + 1) *
                ((1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) * (4 * (k : ℝ) + 2)) := by
            ring
          rw [hrew, hcl]
          nlinarith
        nlinarith
      have hu_nn : (0 : ℝ) ≤ (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2) := by
        have hnum : (0 : ℝ) ≤ 3 * (j : ℝ) ^ 2 - (j : ℝ) := by
          rcases j with _ | j'
          · norm_num
          · push_cast; nlinarith
        exact div_nonneg hnum hden2.le
      have hv_nn : (0 : ℝ) ≤ (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2) := by positivity
      have hprod_le :
          1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ) + 2) ≤
            (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2)) *
              (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) := by
        have hsum_uv : (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ) + 2) =
            (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2) +
              (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2) := by
          push_cast
          ring
        rw [hsum_uv]
        nlinarith [mul_nonneg hu_nn hv_nn]
      have hv_le1 : (0 : ℝ) ≤ 1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2) := by
        have h1 : (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2) ≤
            (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ) + 2) := by
          rw [div_le_div_iff₀ hden2 hden2]
          push_cast
          nlinarith
        linarith
      have hch_eq : ((3 * k).choose (k - (j + 1)) : ℝ) =
          (((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + (j : ℝ) + 1)) *
            ((3 * k).choose (k - j) : ℝ) := by
        rw [show (((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + (j : ℝ) + 1)) *
            ((3 * k).choose (k - j) : ℝ) =
            (((k : ℝ) - (j : ℝ)) * ((3 * k).choose (k - j) : ℝ)) /
            (2 * (k : ℝ) + (j : ℝ) + 1) by ring, eq_div_iff hden1.ne']
        linarith
      rw [hch_eq]
      have hpos1 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ j * ((3 * k).choose k : ℝ) := by positivity
      have hstep1 :
          ((1 : ℝ) / 2) ^ (j + 1) *
              (1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ) + 2)) *
              ((3 * k).choose k : ℝ) ≤
            (1 / 2 : ℝ) * (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) *
              (((1 : ℝ) / 2) ^ j *
                (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2)) *
                ((3 * k).choose k : ℝ)) := by
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hprod_le hpos1]
      have hstep2 :
          (1 / 2 : ℝ) * (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) *
              (((1 : ℝ) / 2) ^ j *
                (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2)) *
                ((3 * k).choose k : ℝ)) ≤
            (1 / 2 : ℝ) * (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) *
              ((3 * k).choose (k - j) : ℝ) :=
        mul_le_mul_of_nonneg_left hih (by positivity)
      have hstep3 :
          (1 / 2 : ℝ) * (1 - (6 * (j : ℝ) + 2) / (4 * (k : ℝ) + 2)) *
              ((3 * k).choose (k - j) : ℝ) ≤
            (((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + (j : ℝ) + 1)) *
              ((3 * k).choose (k - j) : ℝ) :=
        mul_le_mul_of_nonneg_right hrat (by positivity)
      exact hstep1.trans (hstep2.trans hstep3)

private lemma bernoulli_sub (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (l : ℕ) :
    1 - (l : ℝ) * u ≤ (1 - u) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 - (l : ℝ) * u) * (1 - u) ≤ (1 - u) ^ l * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg hu0 (Nat.cast_nonneg (α := ℝ) l)]

private lemma choose_down_pow (l k j : ℕ) (hl : 1 ≤ l) (hk : 1 ≤ k) (hj : j ≤ k) :
    ((1 : ℝ) / (2 : ℝ) ^ l) ^ j *
        (1 - (l : ℝ) * (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2)) *
        (((3 * k).choose k : ℝ) ^ l) ≤
      (((3 * k).choose (k - j) : ℝ) ^ l) := by
  set u : ℝ := (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2)
  have hden : (0 : ℝ) < 4 * (k : ℝ) + 2 := by positivity
  have hu0 : 0 ≤ u := by
    apply div_nonneg _ hden.le
    rcases j with _ | j'
    · norm_num
    · push_cast; nlinarith
  by_cases hneg : 1 - (l : ℝ) * u ≤ 0
  · have hp1 : (0 : ℝ) ≤ ((1 : ℝ) / (2 : ℝ) ^ l) ^ j := by positivity
    have hp2 : (0 : ℝ) ≤ ((3 * k).choose k : ℝ) ^ l := by positivity
    have h1 : ((1 : ℝ) / (2 : ℝ) ^ l) ^ j * (1 - (l : ℝ) * u) *
        (((3 * k).choose k : ℝ) ^ l) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp1 hneg) hp2
    exact (by simpa [u, mul_div_assoc] using h1 : _ ≤ (0 : ℝ)).trans (by positivity)
  · push_neg at hneg
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hu1 : u ≤ 1 := by nlinarith
    have hbern : 1 - (l : ℝ) * u ≤ (1 - u) ^ l := bernoulli_sub u hu0 hu1 l
    have hlin := choose_down_linear k j hk hj
    have hlin_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ j * (1 - u) * ((3 * k).choose k : ℝ) := by
      have : 0 ≤ 1 - u := by linarith
      positivity
    have hpow := pow_le_pow_left₀ hlin_nn hlin l
    have hrew : (((1 : ℝ) / 2) ^ j * (1 - u) * ((3 * k).choose k : ℝ)) ^ l =
        ((1 : ℝ) / (2 : ℝ) ^ l) ^ j * (1 - u) ^ l * (((3 * k).choose k : ℝ) ^ l) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm j l, pow_mul, div_pow, one_pow]
    rw [hrew] at hpow
    have hmul : ((1 : ℝ) / (2 : ℝ) ^ l) ^ j * (1 - (l : ℝ) * u) * (((3 * k).choose k : ℝ) ^ l) ≤
        ((1 : ℝ) / (2 : ℝ) ^ l) ^ j * (1 - u) ^ l * (((3 * k).choose k : ℝ) ^ l) := by
      have hp1 : (0 : ℝ) ≤ ((1 : ℝ) / (2 : ℝ) ^ l) ^ j := by positivity
      have hp2 : (0 : ℝ) ≤ ((3 * k).choose k : ℝ) ^ l := by positivity
      have := mul_le_mul_of_nonneg_left hbern hp1
      exact mul_le_mul_of_nonneg_right this hp2
    simpa [u, mul_div_assoc] using hmul.trans hpow

private lemma geom_sum_real (x : ℝ) (n : ℕ) :
    (1 - x) * (∑ j ∈ Finset.range n, x ^ j) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma weighted_geom_sum_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (1 - x) ^ 3 * (∑ j ∈ Finset.range n, (3 * (j : ℝ) ^ 2 - (j : ℝ)) * x ^ j) ≤
      2 * x * (1 + 2 * x) := by
  have hid : ∀ m : ℕ,
      (1 - x) ^ 3 * (∑ j ∈ Finset.range m, (3 * (j : ℝ) ^ 2 - (j : ℝ)) * x ^ j) +
        x ^ m * ((3 * (m : ℝ) ^ 2 - (m : ℝ)) * (1 - x) ^ 2 +
          (6 * (m : ℝ) + 2) * x * (1 - x) + 6 * x ^ 2) =
      2 * x * (1 + 2 * x) := by
    intro m
    induction m with
    | zero =>
      simp
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      push_cast
      linarith
  have hrem : (0 : ℝ) ≤ x ^ n * ((3 * (n : ℝ) ^ 2 - (n : ℝ)) * (1 - x) ^ 2 +
      (6 * (n : ℝ) + 2) * x * (1 - x) + 6 * x ^ 2) := by
    have h1 : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2 - (n : ℝ) := by
      rcases n with _ | n'
      · norm_num
      · push_cast; nlinarith
    have h2 : (0 : ℝ) ≤ 1 - x := by linarith
    have h3 : (0 : ℝ) ≤ x ^ n := by positivity
    have h4 : (0 : ℝ) ≤ (3 * (n : ℝ) ^ 2 - (n : ℝ)) * (1 - x) ^ 2 +
        (6 * (n : ℝ) + 2) * x * (1 - x) + 6 * x ^ 2 := by positivity
    exact mul_nonneg h3 h4
  linarith [hid n]

private lemma sum_bernoulli_lower (l k : ℕ) (hl : 2 ≤ l) (hk : 1 ≤ k) :
    let x : ℝ := (1 : ℝ) / (2 : ℝ) ^ l
    ((1 - x ^ (k + 1)) / (1 - x) -
        (l : ℝ) * x * (1 + 2 * x) / ((2 * (k : ℝ) + 1) * (1 - x) ^ 3)) *
        (((3 * k).choose k : ℝ) ^ l) ≤
      ∑ i ∈ Finset.range (k + 1), (((3 * k).choose i : ℝ) ^ l) := by
  intro x
  have h2l : (4 : ℝ) ≤ (2 : ℝ) ^ l := by
    have hnat : 4 ≤ 2 ^ l := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    exact_mod_cast hnat
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    dsimp only [x]
    rw [div_lt_one (by positivity)]
    linarith
  have h1x : 0 < 1 - x := by linarith
  have hsum_step :
      ∑ j ∈ Finset.range (k + 1),
          x ^ j * (1 - (l : ℝ) * (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2)) *
            (((3 * k).choose k : ℝ) ^ l) ≤
        ∑ j ∈ Finset.range (k + 1), (((3 * k).choose (k - j) : ℝ) ^ l) := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact choose_down_pow l k j (by omega) hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hrefl : ∑ j ∈ Finset.range (k + 1), (((3 * k).choose (k - j) : ℝ) ^ l) =
      ∑ i ∈ Finset.range (k + 1), (((3 * k).choose i : ℝ) ^ l) := by
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun i => (((3 * k).choose i : ℝ) ^ l)) (k + 1)
  rw [hrefl] at hsum_step
  have hsplit :
      ∑ j ∈ Finset.range (k + 1),
          x ^ j * (1 - (l : ℝ) * (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ) + 2)) *
            (((3 * k).choose k : ℝ) ^ l) =
        ((∑ j ∈ Finset.range (k + 1), x ^ j) -
          (l : ℝ) / (4 * (k : ℝ) + 2) *
            (∑ j ∈ Finset.range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * x ^ j)) *
          (((3 * k).choose k : ℝ) ^ l) := by
    rw [← Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit] at hsum_step
  have hgeom : ∑ j ∈ Finset.range (k + 1), x ^ j = (1 - x ^ (k + 1)) / (1 - x) := by
    rw [eq_div_iff h1x.ne', mul_comm]
    exact geom_sum_real x (k + 1)
  have hw := weighted_geom_sum_le x hx0 hx1 (k + 1)
  have hw_div : ∑ j ∈ Finset.range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * x ^ j ≤
      2 * x * (1 + 2 * x) / (1 - x) ^ 3 := by
    rw [le_div_iff₀ (pow_pos h1x 3), mul_comm]
    exact hw
  have hcoeff :
      (1 - x ^ (k + 1)) / (1 - x) -
          (l : ℝ) * x * (1 + 2 * x) / ((2 * (k : ℝ) + 1) * (1 - x) ^ 3) ≤
        (∑ j ∈ Finset.range (k + 1), x ^ j) -
          (l : ℝ) / (4 * (k : ℝ) + 2) *
            (∑ j ∈ Finset.range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * x ^ j) := by
    rw [hgeom]
    have hmul : (l : ℝ) / (4 * (k : ℝ) + 2) *
          (∑ j ∈ Finset.range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * x ^ j) ≤
        (l : ℝ) / (4 * (k : ℝ) + 2) * (2 * x * (1 + 2 * x) / (1 - x) ^ 3) :=
      mul_le_mul_of_nonneg_left hw_div (by positivity)
    have heq : (l : ℝ) / (4 * (k : ℝ) + 2) * (2 * x * (1 + 2 * x) / (1 - x) ^ 3) =
        (l : ℝ) * x * (1 + 2 * x) / ((2 * (k : ℝ) + 1) * (1 - x) ^ 3) := by
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (1 - x) ^ 3 ≠ 0 := (pow_pos h1x 3).ne'
      field_simp
      ring
    linarith
  exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans hsum_step

private lemma nat_linear_le_pow4 (k : ℕ) (hk : 1 ≤ k) : 3 * k + 1 ≤ 4 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · norm_num
    · have h := ih (by omega)
      rw [pow_succ]
      omega

private lemma nat_linear_le_pow8 (k : ℕ) (hk : 1 ≤ k) : 16 * (k + 1) ≤ 8 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · norm_num
    · have h := ih (by omega)
      rw [pow_succ]
      omega

private lemma eight_mul_le_three_pow2 (l : ℕ) (hl : 3 ≤ l) : 8 * l ≤ 3 * 2 ^ l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases lt_or_ge l 3 with hlt | hge
    · have : l = 2 := by omega
      subst this
      norm_num
    · have h := ih hge
      rw [pow_succ]
      omega

private lemma n_mul_three_fourths_pow_le (n : ℕ) :
    (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1) ≤ 7 / 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | n
    · norm_num
    · rcases n with _ | n
      · norm_num
      · rcases n with _ | n
        · norm_num
        · have hstep : ((n + 3 + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
            push_cast; linarith
          have hpow : (3 / 4 : ℝ) ^ (n + 3) = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (n + 2) := by
            rw [pow_succ']
          have h1 : ((n + 3 + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (n + 3) ≤
              ((n + 3 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (n + 2) := by
            rw [hpow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hstep (by positivity)
          exact h1.trans ih

private lemma pow_sub_pow_le (a b : ℝ) (hb0 : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 3 / 4) (n : ℕ) :
    a ^ n - b ^ n ≤ (a - b) * (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · have h1 : a ^ (n + 2) - b ^ (n + 2) =
          a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by
        rw [pow_succ', pow_succ']
        ring
      rw [h1]
      have hterm1 : a * (a ^ (n + 1) - b ^ (n + 1)) ≤
          (3 / 4 : ℝ) * ((a - b) * ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ n) := by
        have hdiff_nn : 0 ≤ a ^ (n + 1) - b ^ (n + 1) :=
          sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba (n + 1))
        calc a * (a ^ (n + 1) - b ^ (n + 1))
            ≤ (3 / 4 : ℝ) * (a ^ (n + 1) - b ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right ha hdiff_nn
          _ ≤ (3 / 4 : ℝ) * ((a - b) * ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
      have hterm2 : (a - b) * b ^ (n + 1) ≤ (a - b) * (3 / 4 : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 (hba.trans ha) (n + 1)) (by linarith)
      have hcombine :
          (3 / 4 : ℝ) * ((a - b) * ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ n) +
            (a - b) * (3 / 4 : ℝ) ^ (n + 1) =
          (a - b) * ((n + 2 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (n + 1) := by
        rw [pow_succ' (3 / 4 : ℝ) n]
        push_cast
        ring
      linarith

private lemma central_binom_step (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = (4 * k + 2) * (2 * k).choose k := by
  have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h2 := Nat.choose_mul_succ_eq (2 * k) k
  have hsub : 2 * k + 1 - k = k + 1 := by omega
  rw [hsub] at h2
  have h2k2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  rw [h2k2]
  have hmul : (k + 1) * ((k + 1) * (2 * k + 1 + 1).choose (k + 1)) =
      (k + 1) * ((4 * k + 2) * (2 * k).choose k) := by
    calc (k + 1) * ((k + 1) * (2 * k + 1 + 1).choose (k + 1))
        = (k + 1) * ((2 * k + 1 + 1).choose (k + 1) * (k + 1)) := by ring
      _ = (k + 1) * ((2 * k + 1 + 1) * (2 * k + 1).choose k) := by rw [← h1]
      _ = (2 * k + 1 + 1) * ((2 * k + 1).choose k * (k + 1)) := by ring
      _ = (2 * k + 1 + 1) * ((2 * k).choose k * (2 * k + 1)) := by rw [← h2]
      _ = (k + 1) * ((4 * k + 2) * (2 * k).choose k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private theorem core_ge_two (l k : ℕ) (hl : 2 ≤ l) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (k + 2), ((3 * k).choose i) ^ l) *
        (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l) <
      (∑ i ∈ Finset.range (k + 1), ((3 * k).choose i) ^ l) *
        (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) := by
  have hSpos : (0 : ℝ) < (((3 * k).choose k : ℝ) ^ l) := by
    have : 0 < (3 * k).choose k := Nat.choose_pos (by omega)
    positivity
  have hDpos : (0 : ℝ) < (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) := by
    have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l := by
      have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
      have hle := Finset.single_le_sum (f := fun i => (k.choose i : ℝ) ^ l)
        (fun i _ => by positivity) h0
      simpa using hle
    linarith
  have hch_next : ((3 * k).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      ((3 * k).choose k : ℝ) * (2 * (k : ℝ)) := by
    have hnat := Nat.choose_succ_right_eq (3 * k) k
    have hsub : 3 * k - k = 2 * k := by omega
    rw [hsub] at hnat
    have hcast : ((3 * k).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((3 * k).choose k : ℝ) * ((2 * k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hnext_pow : (((3 * k).choose (k + 1) : ℝ) ^ l) =
      (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l * (((3 * k).choose k : ℝ) ^ l) := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : ((3 * k).choose (k + 1) : ℝ) =
        (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((3 * k).choose k : ℝ) := by
      rw [show (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((3 * k).choose k : ℝ) =
          (2 * (k : ℝ) * ((3 * k).choose k : ℝ)) / ((k : ℝ) + 1) by ring, eq_div_iff hk1.ne']
      linarith
    rw [h1, mul_pow]
  have hgoal_real :
      (((3 * k).choose (k + 1) : ℝ) ^ l) *
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) <
        (∑ i ∈ Finset.range (k + 1), ((3 * k).choose i : ℝ) ^ l) *
          ((∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ l) -
            (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l)) := by
    have hbern := sum_bernoulli_lower l k hl hk
    rcases eq_or_lt_of_le hl with rfl | hl3
    · -- Branch l = 2
      have hD0 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ 2 = ((2 * k).choose k : ℝ) := by
        have hnat := Nat.sum_range_choose_sq k
        have hcast : ((∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 2 : ℕ) : ℝ) =
            (((2 * k).choose k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        exact hcast
      have hD1 : ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ 2 =
          ((2 * (k + 1)).choose (k + 1) : ℝ) := by
        have hnat := Nat.sum_range_choose_sq (k + 1)
        have hcast : ((∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 2 : ℕ) : ℝ) =
            (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        exact hcast
      have hDstep : (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ 2) -
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ 2) =
          ((3 * (k : ℝ) + 1) / ((k : ℝ) + 1)) *
            (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ 2) := by
        rw [hD0, hD1]
        have hc : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
            (4 * (k : ℝ) + 2) * ((2 * k).choose k : ℝ) := by
          have hcast : ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
              ((4 * k + 2 : ℕ) : ℝ) * ((2 * k).choose k : ℝ) := by
            exact_mod_cast central_binom_step k
          push_cast at hcast
          exact hcast
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [show ((3 * (k : ℝ) + 1) / ((k : ℝ) + 1)) * ((2 * k).choose k : ℝ) =
            ((3 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ)) / ((k : ℝ) + 1) by ring, eq_div_iff hk1]
        linarith
      rw [hDstep, hnext_pow]
      have hpow4 : (3 * (k : ℝ) + 1) ≤ (4 : ℝ) ^ k := by
        have hcast : ((3 * k + 1 : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by
          exact_mod_cast nat_linear_le_pow4 k hk
        push_cast at hcast
        exact hcast
      have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have htail : (3 * (k : ℝ) + 1) * ((1 / 4 : ℝ) ^ (k + 1)) ≤ 1 / 4 := by
        rw [pow_succ, div_pow, one_pow]
        have hdiv : (3 * (k : ℝ) + 1) / (4 : ℝ) ^ k ≤ 1 := by
          rw [div_le_iff₀ h4k_pos]
          linarith
        nlinarith [show (3 * (k : ℝ) + 1) * ((1 / (4 : ℝ) ^ k) * (1 / 4 : ℝ)) =
            ((3 * (k : ℝ) + 1) / (4 : ℝ) ^ k) * (1 / 4 : ℝ) by ring]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlb2 :
          (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) - 16 / (9 * (2 * (k : ℝ) + 1)) =
            (1 - ((1 : ℝ) / (2 : ℝ) ^ 2) ^ (k + 1)) / (1 - (1 : ℝ) / (2 : ℝ) ^ 2) -
              (2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 2) * (1 + 2 * ((1 : ℝ) / (2 : ℝ) ^ 2)) /
                ((2 * (k : ℝ) + 1) * (1 - (1 : ℝ) / (2 : ℝ) ^ 2) ^ 3) := by
        have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      have hkey : (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 <
          ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) - 16 / (9 * (2 * (k : ℝ) + 1))) *
            ((3 * (k : ℝ) + 1) / ((k : ℝ) + 1)) := by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h2k1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
        have h1 : (3 * (k : ℝ) + 1) * (16 / (9 * (2 * (k : ℝ) + 1))) < 8 / 3 := by
          have hcross : (3 * (k : ℝ) + 1) * 16 < (8 / 3 : ℝ) * (9 * (2 * (k : ℝ) + 1)) := by
            linarith
          have hrew : (3 * (k : ℝ) + 1) * (16 / (9 * (2 * (k : ℝ) + 1))) =
              ((3 * (k : ℝ) + 1) * 16) / (9 * (2 * (k : ℝ) + 1)) := by ring
          rw [hrew, div_lt_iff₀ (by positivity)]
          exact hcross
        have h2 : 4 / ((k : ℝ) + 1) ≤ 2 := by
          rw [div_le_iff₀ hk1]
          linarith
        have h3 : (4 * (k : ℝ) ^ 2) / ((k : ℝ) + 1) =
            4 * (k : ℝ) - 4 + 4 / ((k : ℝ) + 1) := by
          field_simp
          ring
        have h4 : (4 / 3 : ℝ) * (3 * (k : ℝ) + 1) - (4 * (k : ℝ) ^ 2) / ((k : ℝ) + 1) =
            16 / 3 - 4 / ((k : ℝ) + 1) := by
          rw [h3]
          ring
        have h5 : (4 * (k : ℝ) ^ 2) / ((k : ℝ) + 1) <
            ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) - 16 / (9 * (2 * (k : ℝ) + 1))) *
              (3 * (k : ℝ) + 1) := by
          have hRHS : ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) -
              16 / (9 * (2 * (k : ℝ) + 1))) * (3 * (k : ℝ) + 1) =
              (4 / 3 : ℝ) * (3 * (k : ℝ) + 1) -
              (4 / 3 : ℝ) * ((3 * (k : ℝ) + 1) * ((1 / 4 : ℝ) ^ (k + 1))) -
              (3 * (k : ℝ) + 1) * (16 / (9 * (2 * (k : ℝ) + 1))) := by ring
          rw [hRHS]
          linarith
        have hdiv : ((4 * (k : ℝ) ^ 2) / ((k : ℝ) + 1)) / ((k : ℝ) + 1) <
            (((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) - 16 / (9 * (2 * (k : ℝ) + 1))) *
              (3 * (k : ℝ) + 1)) / ((k : ℝ) + 1) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_lt_mul_of_pos_right h5 (inv_pos.mpr hk1)
        have hL_eq : (4 * (k : ℝ) ^ 2 / ((k : ℝ) + 1)) / ((k : ℝ) + 1) =
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
          field_simp
          ring
        have hR_eq : (((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) -
            16 / (9 * (2 * (k : ℝ) + 1))) * (3 * (k : ℝ) + 1)) / ((k : ℝ) + 1) =
            ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) -
            16 / (9 * (2 * (k : ℝ) + 1))) * ((3 * (k : ℝ) + 1) / ((k : ℝ) + 1)) := by
          ring
        rw [hL_eq, hR_eq] at hdiv
        exact hdiv
      have hS_lb : ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) -
            16 / (9 * (2 * (k : ℝ) + 1))) * (((3 * k).choose k : ℝ) ^ 2) ≤
          ∑ i ∈ Finset.range (k + 1), ((3 * k).choose i : ℝ) ^ 2 := by
        rw [hlb2]
        exact hbern
      have hrhs_pos : (0 : ℝ) < (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) *
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ 2) :=
        mul_pos (by positivity) hDpos
      calc (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 * (((3 * k).choose k : ℝ) ^ 2) *
            (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ 2)
          < (((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) - 16 / (9 * (2 * (k : ℝ) + 1))) *
              ((3 * (k : ℝ) + 1) / ((k : ℝ) + 1))) *
              ((((3 * k).choose k : ℝ) ^ 2) *
                (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ 2)) := by
            rw [mul_assoc]
            exact mul_lt_mul_of_pos_right hkey (mul_pos hSpos hDpos)
        _ = (((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) - 16 / (9 * (2 * (k : ℝ) + 1))) *
              (((3 * k).choose k : ℝ) ^ 2)) *
              (((3 * (k : ℝ) + 1) / ((k : ℝ) + 1)) *
                (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ 2)) := by ring
        _ ≤ (∑ i ∈ Finset.range (k + 1), ((3 * k).choose i : ℝ) ^ 2) *
              (((3 * (k : ℝ) + 1) / ((k : ℝ) + 1)) *
                (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hS_lb hrhs_pos.le
    · -- Branch 3 ≤ l
      have hl_ge3 : 3 ≤ l := hl3
      set x : ℝ := (1 : ℝ) / (2 : ℝ) ^ l
      set P : ℝ := (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1)
      have h2l_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ l := by
        have hnat : 8 ≤ 2 ^ l := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl_ge3
        exact_mod_cast hnat
      have hx0 : 0 < x := by positivity
      have hx_le : x ≤ 1 / 8 := by
        dsimp only [x]
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h1x_ge : 7 / 8 ≤ 1 - x := by linarith
      have h1x_pos : 0 < 1 - x := by linarith
      have hP_pos : 0 < P := by positivity
      have hden_real :
          (2 : ℝ) ^ l * (P - x) * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) ≤
            (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ l) -
              (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) := by
        have hnat := denom_step_bound l k (by omega)
        have hcast : (2 : ℝ) ^ l * ((k : ℝ) + 1) ^ (l - 1) *
              (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) ≤
            ((k : ℝ) + 2) ^ (l - 1) *
              (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ l) := by
          have h' : ((2 ^ l * (k + 1) ^ (l - 1) *
                ∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l : ℕ) : ℝ) ≤
              (((k + 2) ^ (l - 1) *
                ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at h'
          exact h'
        have hk2p : (0 : ℝ) < ((k : ℝ) + 2) ^ (l - 1) := by positivity
        have hD1_ge : (2 : ℝ) ^ l * P * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) ≤
            ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ l := by
          dsimp only [P]
          rw [div_pow]
          have hmul_le : (2 : ℝ) ^ l * (((k : ℝ) + 1) ^ (l - 1) / ((k : ℝ) + 2) ^ (l - 1)) *
              (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) * ((k : ℝ) + 2) ^ (l - 1) ≤
              (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ l) *
                ((k : ℝ) + 2) ^ (l - 1) := by
            have hL : (2 : ℝ) ^ l * (((k : ℝ) + 1) ^ (l - 1) / ((k : ℝ) + 2) ^ (l - 1)) *
                (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) * ((k : ℝ) + 2) ^ (l - 1) =
                (2 : ℝ) ^ l * ((k : ℝ) + 1) ^ (l - 1) *
                  (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) := by
              have hne : ((k : ℝ) + 2) ^ (l - 1) ≠ 0 := hk2p.ne'
              field_simp
            rw [hL, mul_comm (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ l)]
            exact hcast
          exact le_of_mul_le_mul_right hmul_le hk2p
        have h2lx : (2 : ℝ) ^ l * x = 1 := by
          dsimp only [x]
          field_simp
        linarith [show (2 : ℝ) ^ l * (P - x) *
            (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) =
            (2 : ℝ) ^ l * P * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) -
            ((2 : ℝ) ^ l * x) * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) by ring, h2lx]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      -- Bound 1: x / P - x ≤ (7 / 16) / (k + 1)
      have hxP_le : x / P - x ≤ (7 / 16 : ℝ) / ((k : ℝ) + 1) := by
        set n := l - 1
        have hnl : n + 1 = l := Nat.sub_add_cancel (by omega)
        set a : ℝ := (1 / 2 : ℝ) + 1 / (2 * ((k : ℝ) + 1))
        set b : ℝ := 1 / 2
        have ha_eq : a = ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
          dsimp only [a]; field_simp; ring
        have ha_le : a ≤ 3 / 4 := by
          dsimp only [a]
          have : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        have hba : b ≤ a := by
          dsimp only [a, b]
          have : (0 : ℝ) ≤ 1 / (2 * ((k : ℝ) + 1)) := by positivity
          linarith
        have hxP_eq : x / P = (1 / 2 : ℝ) * a ^ n := by
          dsimp only [x, P]
          rw [← hnl, pow_succ (2 : ℝ) n, div_pow, ha_eq, div_pow, mul_pow]
          have hk1 : ((k : ℝ) + 1) ^ n ≠ 0 := by positivity
          have hk2 : ((k : ℝ) + 2) ^ n ≠ 0 := by positivity
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp
        have hx_eq : x = (1 / 2 : ℝ) * b ^ n := by
          dsimp only [x, b]
          rw [← hnl, pow_succ (2 : ℝ) n, div_pow, one_pow]
          field_simp
        rw [hxP_eq, hx_eq, ← mul_sub]
        have hpow_sub := pow_sub_pow_le a b (by norm_num) hba ha_le n
        have hn_le := n_mul_three_fourths_pow_le n
        have hab_eq : a - b = 1 / (2 * ((k : ℝ) + 1)) := by
          dsimp only [a, b]; ring
        have hstep : a ^ n - b ^ n ≤ (1 / (2 * ((k : ℝ) + 1))) * (7 / 4 : ℝ) := by
          calc a ^ n - b ^ n
              ≤ (a - b) * (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1) := hpow_sub
            _ = (a - b) * ((n : ℝ) * (3 / 4 : ℝ) ^ (n - 1)) := by ring
            _ ≤ (a - b) * (7 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left hn_le (by rw [hab_eq]; positivity)
            _ = (1 / (2 * ((k : ℝ) + 1))) * (7 / 4 : ℝ) := by rw [hab_eq]
        nlinarith [show (1 / 2 : ℝ) * ((1 / (2 * ((k : ℝ) + 1))) * (7 / 4 : ℝ)) =
            (7 / 16 : ℝ) / ((k : ℝ) + 1) by ring]
      have hfac1 : (1 - x) * (1 - 1 / (2 * ((k : ℝ) + 1))) ≤ 1 - x / P := by
        have : x / P - x ≤ (1 - x) / (2 * ((k : ℝ) + 1)) := by
          have h1 : (7 / 16 : ℝ) / ((k : ℝ) + 1) ≤ (1 - x) / (2 * ((k : ℝ) + 1)) := by
            rw [div_le_div_iff₀ hk1_pos (by positivity)]
            linarith
          exact hxP_le.trans h1
        nlinarith [show (1 - x) * (1 - 1 / (2 * ((k : ℝ) + 1))) =
            (1 - x) - (1 - x) / (2 * ((k : ℝ) + 1)) by ring]
      -- Bound 2: (1 - x) * lb_s > 1 - 1 / (2 * (k + 1))
      set lb_s : ℝ := (1 - x ^ (k + 1)) / (1 - x) -
          (l : ℝ) * x * (1 + 2 * x) / ((2 * (k : ℝ) + 1) * (1 - x) ^ 3)
      have hfac2 : 1 - 1 / (2 * ((k : ℝ) + 1)) < (1 - x) * lb_s := by
        have hrew : (1 - x) * lb_s =
            1 - x ^ (k + 1) - (l : ℝ) * x * (1 + 2 * x) / ((2 * (k : ℝ) + 1) * (1 - x) ^ 2) := by
          dsimp only [lb_s]
          have hne : (1 - x) ≠ 0 := h1x_pos.ne'
          field_simp
          ring
        rw [hrew]
        have hx_pow : x ^ (k + 1) ≤ (1 / 16 : ℝ) / ((k : ℝ) + 1) := by
          have h1 : x ^ (k + 1) ≤ (1 / 8 : ℝ) ^ (k + 1) :=
            pow_le_pow_left₀ hx0.le hx_le (k + 1)
          have h2 : (16 : ℝ) * ((k : ℝ) + 1) ≤ (8 : ℝ) ^ (k + 1) := by
            have hcast : ((16 * (k + 1) : ℕ) : ℝ) ≤ ((8 ^ (k + 1) : ℕ) : ℝ) := by
              exact_mod_cast nat_linear_le_pow8 k hk
            push_cast at hcast
            exact hcast
          have h3 : (1 / 8 : ℝ) ^ (k + 1) ≤ (1 / 16 : ℝ) / ((k : ℝ) + 1) := by
            rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hk1_pos]
            linarith
          exact h1.trans h3
        have hlx : (l : ℝ) * x ≤ 3 / 8 := by
          dsimp only [x]
          rw [show (l : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ l) = (l : ℝ) / (2 : ℝ) ^ l by ring,
            div_le_iff₀ (by positivity)]
          have hcast : ((8 * l : ℕ) : ℝ) ≤ ((3 * 2 ^ l : ℕ) : ℝ) := by
            exact_mod_cast eight_mul_le_three_pow2 l hl_ge3
          push_cast at hcast
          linarith
        have hnum_le : (l : ℝ) * x * (1 + 2 * x) ≤ 15 / 32 := by
          have h12x : 1 + 2 * x ≤ 5 / 4 := by linarith
          nlinarith [mul_le_mul hlx h12x (by positivity) (by norm_num)]
        have hden_ge : (3 / 2 : ℝ) * ((k : ℝ) + 1) * (49 / 64 : ℝ) ≤
            (2 * (k : ℝ) + 1) * (1 - x) ^ 2 := by
          have hk2 : (3 / 2 : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) + 1 := by linarith
          have h1x2 : (49 / 64 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith
          exact mul_le_mul hk2 h1x2 (by norm_num) (by positivity)
        have hterm2 : (l : ℝ) * x * (1 + 2 * x) / ((2 * (k : ℝ) + 1) * (1 - x) ^ 2) ≤
            (20 / 49 : ℝ) / ((k : ℝ) + 1) := by
          have hstep_div : (l : ℝ) * x * (1 + 2 * x) / ((2 * (k : ℝ) + 1) * (1 - x) ^ 2) ≤
              (15 / 32 : ℝ) / ((3 / 2 : ℝ) * ((k : ℝ) + 1) * (49 / 64 : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            exact mul_le_mul hnum_le hden_ge (by positivity) (by norm_num)
          have hsimp : (15 / 32 : ℝ) / ((3 / 2 : ℝ) * ((k : ℝ) + 1) * (49 / 64 : ℝ)) =
              (20 / 49 : ℝ) / ((k : ℝ) + 1) := by
            have hne : ((k : ℝ) + 1) ≠ 0 := hk1_pos.ne'
            field_simp
            ring
          linarith
        have hsum_small : (1 / 16 : ℝ) / ((k : ℝ) + 1) + (20 / 49 : ℝ) / ((k : ℝ) + 1) <
            1 / (2 * ((k : ℝ) + 1)) := by
          have h1 : ((1 / 16 : ℝ) + 20 / 49) / ((k : ℝ) + 1) < (1 / 2 : ℝ) / ((k : ℝ) + 1) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_lt_mul_of_pos_right (by norm_num) (inv_pos.mpr hk1_pos)
          linarith [show ((1 / 16 : ℝ) + 20 / 49) / ((k : ℝ) + 1) =
              (1 / 16 : ℝ) / ((k : ℝ) + 1) + (20 / 49 : ℝ) / ((k : ℝ) + 1) by ring,
            show (1 / 2 : ℝ) / ((k : ℝ) + 1) = 1 / (2 * ((k : ℝ) + 1)) by ring]
        linarith
      have hfac_pos : 0 < 1 - 1 / (2 * ((k : ℝ) + 1)) := by
        have : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have hlb_pos : 0 < lb_s := by
        have : 0 < (1 - x) * lb_s := hfac_pos.trans hfac2
        by_contra hle
        push_neg at hle
        nlinarith
      have hPx_pos : 0 < P - x := by
        have h1 : 0 < 1 - x / P := (mul_pos h1x_pos hfac_pos).trans_le hfac1
        have h2 : x / P < 1 := by linarith
        have h3 : x < P := (div_lt_one hP_pos).mp h2
        linarith
      -- Multiply Bound 1 and Bound 2
      have hmain_rat : ((k : ℝ) / ((k : ℝ) + 1)) * P < lb_s * (P - x) := by
        have hsq : (k : ℝ) / ((k : ℝ) + 1) < (1 - 1 / (2 * ((k : ℝ) + 1))) ^ 2 := by
          have h1 : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
            field_simp; ring
          rw [h1]
          have hsqpos : (0 : ℝ) < (1 / (2 * ((k : ℝ) + 1))) ^ 2 := by positivity
          nlinarith [show (1 - 1 / (2 * ((k : ℝ) + 1))) ^ 2 =
              1 - 1 / ((k : ℝ) + 1) + (1 / (2 * ((k : ℝ) + 1))) ^ 2 by ring]
        have hprod1 : (1 - x) * (1 - 1 / (2 * ((k : ℝ) + 1))) ^ 2 <
            (1 - x) * lb_s * (1 - x / P) := by
          have hA : (1 - 1 / (2 * ((k : ℝ) + 1))) *
              ((1 - x) * (1 - 1 / (2 * ((k : ℝ) + 1)))) <
              ((1 - x) * lb_s) * (1 - x / P) := by
            calc (1 - 1 / (2 * ((k : ℝ) + 1))) * ((1 - x) * (1 - 1 / (2 * ((k : ℝ) + 1))))
                < ((1 - x) * lb_s) * ((1 - x) * (1 - 1 / (2 * ((k : ℝ) + 1)))) :=
                  mul_lt_mul_of_pos_right hfac2 (mul_pos h1x_pos hfac_pos)
              _ ≤ ((1 - x) * lb_s) * (1 - x / P) :=
                  mul_le_mul_of_nonneg_left hfac1 (mul_pos h1x_pos hlb_pos).le
          linarith [show (1 - x) * (1 - 1 / (2 * ((k : ℝ) + 1))) ^ 2 =
              (1 - 1 / (2 * ((k : ℝ) + 1))) * ((1 - x) * (1 - 1 / (2 * ((k : ℝ) + 1)))) by ring]
        have hprod2 : (k : ℝ) / ((k : ℝ) + 1) < lb_s * (1 - x / P) := by
          have h1 := (mul_lt_mul_of_pos_left hsq h1x_pos).trans hprod1
          have h2 : (1 - x) * ((k : ℝ) / ((k : ℝ) + 1)) < (1 - x) * (lb_s * (1 - x / P)) := by
            linarith
          exact lt_of_mul_lt_mul_left h2 h1x_pos.le
        have h3 := mul_lt_mul_of_pos_right hprod2 hP_pos
        have hR : lb_s * (1 - x / P) * P = lb_s * (P - x) := by
          have hne : P ≠ 0 := hP_pos.ne'
          field_simp
        rw [hR] at h3
        exact h3
      have hpow_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ l ≤ ((k : ℝ) / ((k : ℝ) + 1)) * P := by
        have hstep : (k : ℝ) / ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
          rw [div_le_div_iff₀ hk1_pos (by positivity)]
          nlinarith
        have hnl : (l - 1) + 1 = l := Nat.sub_add_cancel (by omega)
        conv_lhs => rw [← hnl, pow_succ']
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hstep (l - 1)) (by positivity)
      have hkey : (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l < lb_s * ((2 : ℝ) ^ l * (P - x)) := by
        have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
        have hL_eq : (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l =
            (2 : ℝ) ^ l * ((k : ℝ) / ((k : ℝ) + 1)) ^ l := by
          rw [mul_div_assoc, mul_pow]
        have hR_eq : lb_s * ((2 : ℝ) ^ l * (P - x)) = (2 : ℝ) ^ l * (lb_s * (P - x)) := by ring
        rw [hL_eq, hR_eq]
        exact mul_lt_mul_of_pos_left (hpow_le.trans_lt hmain_rat) h2l_pos
      rw [hnext_pow]
      have hS_lb : lb_s * (((3 * k).choose k : ℝ) ^ l) ≤
          ∑ i ∈ Finset.range (k + 1), ((3 * k).choose i : ℝ) ^ l := hbern
      have hSsum_pos : (0 : ℝ) < ∑ i ∈ Finset.range (k + 1), ((3 * k).choose i : ℝ) ^ l :=
        (mul_pos hlb_pos hSpos).trans_le hS_lb
      calc (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l * (((3 * k).choose k : ℝ) ^ l) *
            (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l)
          < (lb_s * ((2 : ℝ) ^ l * (P - x))) *
              ((((3 * k).choose k : ℝ) ^ l) *
                (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l)) := by
            rw [mul_assoc]
            exact mul_lt_mul_of_pos_right hkey (mul_pos hSpos hDpos)
        _ = (lb_s * (((3 * k).choose k : ℝ) ^ l)) *
              ((2 : ℝ) ^ l * (P - x) *
                (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l)) := by ring
        _ ≤ (∑ i ∈ Finset.range (k + 1), ((3 * k).choose i : ℝ) ^ l) *
              ((2 : ℝ) ^ l * (P - x) *
                (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l)) :=
            mul_le_mul_of_nonneg_right hS_lb (by positivity)
        _ ≤ (∑ i ∈ Finset.range (k + 1), ((3 * k).choose i : ℝ) ^ l) *
              ((∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ l) -
                (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l)) :=
            mul_le_mul_of_nonneg_left hden_real hSsum_pos.le
  have hgoal_real' :
      (∑ i ∈ Finset.range (k + 2), ((3 * k).choose i : ℝ) ^ l) *
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ^ l) <
        (∑ i ∈ Finset.range (k + 1), ((3 * k).choose i : ℝ) ^ l) *
          (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) ^ l) := by
    rw [Finset.sum_range_succ (fun i => ((3 * k).choose i : ℝ) ^ l) (k + 1)]
    linarith
  have hcast : (((∑ i ∈ Finset.range (k + 2), ((3 * k).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l) : ℕ) : ℝ) <
      (((∑ i ∈ Finset.range (k + 1), ((3 * k).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) : ℕ) : ℝ) := by
    push_cast
    exact hgoal_real'
  exact_mod_cast hcast

private lemma mono_m_step (l c m : ℕ) (hm : c + 1 ≤ m) :
    (m.choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), ((m + 1).choose i) ^ l) ≤
      ((m + 1).choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), (m.choose i) ^ l) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hic : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hbase : m.choose (c + 1) * (m + 1).choose i ≤ (m + 1).choose (c + 1) * m.choose i := by
    have h1 := Nat.choose_mul_succ_eq m i
    have h2 := Nat.choose_mul_succ_eq m (c + 1)
    have hpos : 0 < m + 1 - i := by omega
    apply Nat.le_of_mul_le_mul_right _ hpos
    have hle : m + 1 - (c + 1) ≤ m + 1 - i := by omega
    calc m.choose (c + 1) * (m + 1).choose i * (m + 1 - i)
        = m.choose (c + 1) * ((m + 1).choose i * (m + 1 - i)) := by ring
      _ = m.choose (c + 1) * (m.choose i * (m + 1)) := by rw [← h1]
      _ = (m.choose (c + 1) * (m + 1)) * m.choose i := by ring
      _ = ((m + 1).choose (c + 1) * (m + 1 - (c + 1))) * m.choose i := by rw [h2]
      _ = ((m + 1).choose (c + 1) * m.choose i) * (m + 1 - (c + 1)) := by ring
      _ ≤ ((m + 1).choose (c + 1) * m.choose i) * (m + 1 - i) := Nat.mul_le_mul_left _ hle
  have hpow := Nat.pow_le_pow_left hbase l
  simpa only [mul_pow] using hpow

private lemma mono_m_le (l c m m' : ℕ) (hm : c + 1 ≤ m) (hmm' : m ≤ m') :
    (m.choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), (m'.choose i) ^ l) ≤
      (m'.choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), (m.choose i) ^ l) := by
  induction hmm' with
  | refl => exact le_rfl
  | @step n hmn ih =>
    have hstep := mono_m_step l c n (hm.trans hmn)
    have hSpos : 0 < ∑ i ∈ Finset.range (c + 1), (n.choose i) ^ l := by
      have h0 : 0 ∈ Finset.range (c + 1) := Finset.mem_range.mpr (Nat.succ_pos c)
      have hle := Finset.single_le_sum (f := fun i => (n.choose i) ^ l) (fun _ _ => Nat.zero_le _) h0
      simp only [Nat.choose_zero_right, one_pow] at hle
      omega
    apply Nat.le_of_mul_le_mul_right _ hSpos
    calc (m.choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), ((n + 1).choose i) ^ l) *
          (∑ i ∈ Finset.range (c + 1), (n.choose i) ^ l)
        = ((m.choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), (n.choose i) ^ l)) *
          (∑ i ∈ Finset.range (c + 1), ((n + 1).choose i) ^ l) := by ring
      _ ≤ ((n.choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), (m.choose i) ^ l)) *
          (∑ i ∈ Finset.range (c + 1), ((n + 1).choose i) ^ l) :=
          Nat.mul_le_mul_right _ ih
      _ = ((n.choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), ((n + 1).choose i) ^ l)) *
          (∑ i ∈ Finset.range (c + 1), (m.choose i) ^ l) := by ring
      _ ≤ (((n + 1).choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), (n.choose i) ^ l)) *
          (∑ i ∈ Finset.range (c + 1), (m.choose i) ^ l) :=
          Nat.mul_le_mul_right _ hstep
      _ = ((n + 1).choose (c + 1)) ^ l * (∑ i ∈ Finset.range (c + 1), (m.choose i) ^ l) *
          (∑ i ∈ Finset.range (c + 1), (n.choose i) ^ l) := by ring

private lemma sum_choose_succ_step (m r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (m + 1).choose i + m.choose r =
      2 * (∑ i ∈ Finset.range (r + 1), m.choose i) := by
  rw [Finset.sum_range_succ' (fun i => (m + 1).choose i) r]
  simp only [Nat.choose_zero_right]
  have hsplit : ∑ i ∈ Finset.range r, (m + 1).choose (i + 1) =
      (∑ i ∈ Finset.range r, m.choose i) + (∑ i ∈ Finset.range r, m.choose (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Nat.choose_succ_succ' m i
  rw [hsplit]
  have hA : (∑ i ∈ Finset.range r, m.choose i) + m.choose r =
      ∑ i ∈ Finset.range (r + 1), m.choose i := (Finset.sum_range_succ _ r).symm
  have hB : (∑ i ∈ Finset.range r, m.choose (i + 1)) + 1 =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
    have := Finset.sum_range_succ' (fun i => m.choose i) r
    simp only [Nat.choose_zero_right] at this
    exact this.symm
  omega

private lemma sum_choose_add_three_int (m c : ℕ) (hc : 1 ≤ c) :
    (∑ i ∈ Finset.range (c + 2), ((m + 3).choose i : ℤ)) =
      8 * (∑ i ∈ Finset.range (c + 1), (m.choose i : ℤ)) +
        (m.choose (c + 1) : ℤ) - 4 * (m.choose c : ℤ) - (m.choose (c - 1) : ℤ) := by
  have hs1 (n r : ℕ) : (∑ i ∈ Finset.range (r + 1), ((n + 1).choose i : ℤ)) + (n.choose r : ℤ) =
      2 * (∑ i ∈ Finset.range (r + 1), (n.choose i : ℤ)) := by
    have hcast : ((∑ i ∈ Finset.range (r + 1), (n + 1).choose i + n.choose r : ℕ) : ℤ) =
        ((2 * (∑ i ∈ Finset.range (r + 1), n.choose i) : ℕ) : ℤ) := by
      exact_mod_cast sum_choose_succ_step n r
    push_cast at hcast
    exact hcast
  have hA := hs1 (m + 2) (c + 1)
  have hB := hs1 (m + 1) (c + 1)
  have hC := hs1 m (c + 1)
  have hS : (∑ i ∈ Finset.range (c + 2), (m.choose i : ℤ)) =
      (∑ i ∈ Finset.range (c + 1), (m.choose i : ℤ)) + (m.choose (c + 1) : ℤ) := by
    rw [Finset.sum_range_succ]
  have hP1 : ((m + 1).choose (c + 1) : ℤ) = (m.choose c : ℤ) + (m.choose (c + 1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' m c
  have hP2 : ((m + 2).choose (c + 1) : ℤ) =
      ((m + 1).choose c : ℤ) + ((m + 1).choose (c + 1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (m + 1) c
  have hP3 : ((m + 1).choose c : ℤ) = (m.choose (c - 1) : ℤ) + (m.choose c : ℤ) := by
    have hsub : c - 1 + 1 = c := Nat.sub_add_cancel hc
    have h := Nat.choose_succ_succ' m (c - 1)
    rw [hsub] at h
    exact_mod_cast h
  linarith

private lemma delta_recurrence (c : ℕ) (hc : 1 ≤ c) :
    let Δ (k : ℕ) : ℤ :=
      (∑ i ∈ Finset.range (k + 1), ((3 * k - 1).choose i : ℤ)) - ((3 * k - 1).choose (k + 1) : ℤ)
    Δ (c + 1) < 8 * Δ c := by
  intro Δ
  have hm3 : 3 * (c + 1) - 1 = (3 * c - 1) + 3 := by omega
  have hsum := sum_choose_add_three_int (3 * c - 1) c hc
  rw [← hm3] at hsum
  set N := 3 * c - 1
  have hC_prev : ((N.choose (c - 1) : ℤ)) * (2 * (c : ℤ)) = (N.choose c : ℤ) * (c : ℤ) := by
    have h := Nat.choose_succ_right_eq N (c - 1)
    have h1 : c - 1 + 1 = c := by omega
    have h2 : N - (c - 1) = 2 * c := by omega
    rw [h1, h2] at h
    have hcast : ((N.choose c : ℤ)) * (c : ℤ) = ((N.choose (c - 1) : ℤ)) * ((2 * c : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at hcast
    linarith
  have hC_next : ((N.choose (c + 1) : ℤ)) * ((c : ℤ) + 1) =
      (N.choose c : ℤ) * (2 * (c : ℤ) - 1) := by
    have h := Nat.choose_succ_right_eq N c
    have hsub : N - c = 2 * c - 1 := by omega
    rw [hsub] at h
    have hcast : ((N.choose (c + 1) : ℤ)) * ((c + 1 : ℕ) : ℤ) =
        ((N.choose c : ℤ)) * ((2 * c - 1 : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * c)] at hcast
    push_cast at hcast
    linarith
  have hC_jump : (((N + 3).choose (c + 2) : ℤ)) * (2 * ((c : ℤ) + 1) * ((c : ℤ) + 2)) =
      (N.choose c : ℤ) * (3 * (3 * (c : ℤ) + 1) * (3 * (c : ℤ) + 2)) := by
    have h1 := Nat.add_one_mul_choose_eq (N + 2) (c + 1)
    have h2 := Nat.add_one_mul_choose_eq (N + 1) c
    have h3 := Nat.choose_mul_succ_eq N c
    have hs3 : N + 1 - c = 2 * c := by omega
    rw [hs3] at h3
    have hN1 : N + 1 = 3 * c := by omega
    have hN2 : N + 2 = 3 * c + 1 := by omega
    have hN3 : N + 3 = 3 * c + 2 := by omega
    have hmul : ((N + 3).choose (c + 2)) * (c + 2) * (c + 1) * (2 * c) =
        N.choose c * (3 * c) * (3 * c + 1) * (3 * c + 2) := by
      have h1' : (N + 3).choose (c + 2) * (c + 2) = (N + 3) * (N + 2).choose (c + 1) := h1.symm
      have h2' : (N + 2).choose (c + 1) * (c + 1) = (N + 2) * (N + 1).choose c := h2.symm
      calc ((N + 3).choose (c + 2)) * (c + 2) * (c + 1) * (2 * c)
          = ((N + 3) * (N + 2).choose (c + 1)) * (c + 1) * (2 * c) := by rw [h1']
        _ = (N + 3) * ((N + 2).choose (c + 1) * (c + 1)) * (2 * c) := by ring
        _ = (N + 3) * ((N + 2) * (N + 1).choose c) * (2 * c) := by rw [h2']
        _ = (N + 3) * (N + 2) * ((N + 1).choose c * (2 * c)) := by ring
        _ = (N + 3) * (N + 2) * (N.choose c * (N + 1)) := by rw [← h3]
        _ = N.choose c * (3 * c) * (3 * c + 1) * (3 * c + 2) := by rw [hN1, hN2, hN3]; ring
    have hcast : (((N + 3).choose (c + 2) : ℤ)) * ((c : ℤ) + 2) * ((c : ℤ) + 1) * (2 * (c : ℤ)) =
        (N.choose c : ℤ) * (3 * (c : ℤ)) * (3 * (c : ℤ) + 1) * (3 * (c : ℤ) + 2) := by
      have h' : ((((N + 3).choose (c + 2)) * (c + 2) * (c + 1) * (2 * c) : ℕ) : ℤ) =
          (((N.choose c * (3 * c) * (3 * c + 1) * (3 * c + 2) : ℕ) : ℤ)) := by
        exact_mod_cast hmul
      push_cast at h'
      exact h'
    have hc_ne : (c : ℤ) ≠ 0 := by omega
    apply mul_right_cancel₀ hc_ne
    linarith
  have hmul_eq : (2 * ((c : ℤ) + 1) * ((c : ℤ) + 2)) * (8 * Δ c - Δ (c + 1)) =
      60 * (N.choose c : ℤ) := by
    have hprev2 : 2 * (N.choose (c - 1) : ℤ) = (N.choose c : ℤ) := by
      have hc_ne : (c : ℤ) ≠ 0 := by omega
      apply mul_right_cancel₀ hc_ne
      linarith
    have hDdiff : 8 * Δ c - Δ (c + 1) =
        ((N + 3).choose (c + 2) : ℤ) - 9 * (N.choose (c + 1) : ℤ) +
          4 * (N.choose c : ℤ) + (N.choose (c - 1) : ℤ) := by
      dsimp only [Δ]
      rw [hsum, hm3]
      ring
    rw [hDdiff]
    linear_combination hC_jump - 18 * ((c : ℤ) + 2) * hC_next +
      ((c : ℤ) + 1) * ((c : ℤ) + 2) * hprev2
  have hCpos : (0 : ℤ) < (N.choose c : ℤ) := by
    have : 0 < N.choose c := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hfacpos : (0 : ℤ) < 2 * ((c : ℤ) + 1) * ((c : ℤ) + 2) := by positivity
  nlinarith

private lemma pow4_mul_choose_le_pow27 (k : ℕ) (hk : 1 ≤ k) :
    4 ^ k * (3 * k - 1).choose (k + 1) ≤ 27 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · rcases k with _ | k
      · norm_num
      · rcases k with _ | k'
        · norm_num
        · set m := k' + 3
          have hm : 3 ≤ m := by omega
          have hprev := ih (by omega)
          have h1 := Nat.add_one_mul_choose_eq (3 * m + 1) (m + 1)
          have h2 := Nat.choose_mul_succ_eq (3 * m) (m + 1)
          have h3 := Nat.choose_mul_succ_eq (3 * m - 1) (m + 1)
          have hs2 : 3 * m + 1 - (m + 1) = 2 * m := by omega
          have hs3 : 3 * m - 1 + 1 = 3 * m := by omega
          have hs4 : 3 * m - (m + 1) = 2 * m - 1 := by omega
          rw [hs2] at h2
          rw [hs3, hs4] at h3
          have h3m2 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
          rw [h3m2]
          have h1' : (3 * m + 2).choose (m + 2) * (m + 2) =
              (3 * m + 2) * (3 * m + 1).choose (m + 1) := h1.symm
          have hstep_eq : (3 * m + 2).choose (m + 2) * ((m + 2) * (2 * m) * (2 * m - 1)) =
              (3 * m - 1).choose (m + 1) * ((3 * m) * (3 * m + 1) * (3 * m + 2)) := by
            calc (3 * m + 2).choose (m + 2) * ((m + 2) * (2 * m) * (2 * m - 1))
                = ((3 * m + 2).choose (m + 2) * (m + 2)) * (2 * m) * (2 * m - 1) := by ring
              _ = ((3 * m + 2) * (3 * m + 1).choose (m + 1)) * (2 * m) * (2 * m - 1) := by rw [h1']
              _ = (3 * m + 2) * ((3 * m + 1).choose (m + 1) * (2 * m)) * (2 * m - 1) := by ring
              _ = (3 * m + 2) * ((3 * m).choose (m + 1) * (3 * m + 1)) * (2 * m - 1) := by rw [← h2]
              _ = (3 * m + 2) * (3 * m + 1) * ((3 * m).choose (m + 1) * (2 * m - 1)) := by ring
              _ = (3 * m + 2) * (3 * m + 1) * ((3 * m - 1).choose (m + 1) * (3 * m)) := by rw [← h3]
              _ = (3 * m - 1).choose (m + 1) * ((3 * m) * (3 * m + 1) * (3 * m + 2)) := by ring
          have hpoly : 4 * ((3 * m) * (3 * m + 1) * (3 * m + 2)) ≤
              27 * ((m + 2) * (2 * m) * (2 * m - 1)) := by
            have hd : 2 * m - 1 + 1 = 2 * m := by omega
            nlinarith
          have hpos : 0 < (m + 2) * (2 * m) * (2 * m - 1) := by
            have : 1 ≤ 2 * m - 1 := by omega
            positivity
          have hratio : 4 * (3 * m + 2).choose (m + 2) ≤ 27 * (3 * m - 1).choose (m + 1) := by
            apply Nat.le_of_mul_le_mul_right _ hpos
            calc 4 * (3 * m + 2).choose (m + 2) * ((m + 2) * (2 * m) * (2 * m - 1))
                = 4 * ((3 * m + 2).choose (m + 2) * ((m + 2) * (2 * m) * (2 * m - 1))) := by ring
              _ = 4 * ((3 * m - 1).choose (m + 1) * ((3 * m) * (3 * m + 1) * (3 * m + 2))) := by
                  rw [hstep_eq]
              _ = (3 * m - 1).choose (m + 1) * (4 * ((3 * m) * (3 * m + 1) * (3 * m + 2))) := by ring
              _ ≤ (3 * m - 1).choose (m + 1) * (27 * ((m + 2) * (2 * m) * (2 * m - 1))) :=
                  Nat.mul_le_mul_left _ hpoly
              _ = 27 * (3 * m - 1).choose (m + 1) * ((m + 2) * (2 * m) * (2 * m - 1)) := by ring
          calc 4 ^ (m + 1) * (3 * m + 2).choose (m + 2)
              = 4 ^ m * (4 * (3 * m + 2).choose (m + 2)) := by rw [pow_succ]; ring
            _ ≤ 4 ^ m * (27 * (3 * m - 1).choose (m + 1)) := Nat.mul_le_mul_left _ hratio
            _ = 27 * (4 ^ m * (3 * m - 1).choose (m + 1)) := by ring
            _ ≤ 27 * 27 ^ m := Nat.mul_le_mul_left _ hprev
            _ = 27 ^ (m + 1) := by rw [pow_succ']

private lemma delta_pos (c : ℕ) (hc : 1 ≤ c) :
    (3 * c - 1).choose (c + 1) < ∑ i ∈ Finset.range (c + 1), (3 * c - 1).choose i := by
  let Δ (k : ℕ) : ℤ :=
    (∑ i ∈ Finset.range (k + 1), ((3 * k - 1).choose i : ℤ)) - ((3 * k - 1).choose (k + 1) : ℤ)
  suffices hpos : 0 < Δ c by
    dsimp only [Δ] at hpos
    have : ((3 * c - 1).choose (c + 1) : ℤ) <
        ((∑ i ∈ Finset.range (c + 1), (3 * c - 1).choose i : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  by_contra hle
  push_neg at hle
  have h1 : Δ (c + 1) ≤ -1 := by
    have hrec := delta_recurrence c hc
    dsimp only [Δ] at hle hrec ⊢
    omega
  have hneg : ∀ t : ℕ, Δ (c + 1 + t) ≤ -((8 : ℤ) ^ t) := by
    intro t
    induction t with
    | zero => simpa using h1
    | succ t ih =>
      have hrec := delta_recurrence (c + 1 + t) (by omega)
      have heq : c + 1 + (t + 1) = (c + 1 + t) + 1 := by omega
      rw [heq, pow_succ]
      dsimp only [Δ] at ih hrec ⊢
      linarith
  set t := 20 * (c + 1)
  have ht := hneg t
  have hlow : -(((3 * (c + 1 + t) - 1).choose (c + 1 + t + 1) : ℤ)) ≤ Δ (c + 1 + t) := by
    dsimp only [Δ]
    have hsum_nn : (0 : ℤ) ≤ ∑ i ∈ Finset.range (c + 1 + t + 1),
        ((3 * (c + 1 + t) - 1).choose i : ℤ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hbound : 8 ^ t ≤ (3 * (c + 1 + t) - 1).choose (c + 1 + t + 1) := by
    have : ((8 ^ t : ℕ) : ℤ) ≤ ((3 * (c + 1 + t) - 1).choose (c + 1 + t + 1) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  have h27 := pow4_mul_choose_le_pow27 (c + 1 + t) (by omega)
  have hmul : 4 ^ (c + 1 + t) * 8 ^ t ≤ 27 ^ (c + 1 + t) :=
    (Nat.mul_le_mul_left _ hbound).trans h27
  have h32 : (32 ^ 20) ^ (c + 1) ≤ 4 ^ (c + 1 + t) * 8 ^ t := by
    calc (32 ^ 20) ^ (c + 1)
        = 32 ^ (20 * (c + 1)) := by rw [← pow_mul]
      _ = (4 * 8) ^ t := by rfl
      _ = 4 ^ t * 8 ^ t := by rw [mul_pow]
      _ ≤ (4 ^ (c + 1) * 4 ^ t) * 8 ^ t :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
      _ = 4 ^ (c + 1 + t) * 8 ^ t := by rw [← pow_add]
  have h27eq : 27 ^ (c + 1 + t) = (27 ^ 21) ^ (c + 1) := by
    rw [← pow_mul]
    congr 1
    dsimp only [t]
    omega
  have hbase : 27 ^ 21 < 32 ^ 20 := by norm_num
  have hpow_lt : (27 ^ 21) ^ (c + 1) < (32 ^ 20) ^ (c + 1) :=
    Nat.pow_lt_pow_left hbase (Nat.succ_ne_zero c)
  omega

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro l m hl hm
  set c := (m + 3) / 3
  have hc1 : 1 ≤ c := by omega
  have hcm : c + 1 ≤ m := by omega
  have hm_le : m ≤ 3 * c - 1 := by omega
  have hDpos : 0 < ∑ i ∈ Finset.range (c + 1), (c.choose i) ^ l := by
    have h0 := Finset.single_le_sum (f := fun i => (c.choose i) ^ l) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos c))
    simp only [Nat.choose_zero_right, one_pow] at h0
    omega
  have hSpos : 0 < ∑ i ∈ Finset.range (c + 1), (m.choose i) ^ l := by
    have h0 := Finset.single_le_sum (f := fun i => (m.choose i) ^ l) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos c))
    simp only [Nat.choose_zero_right, one_pow] at h0
    omega
  rcases eq_or_lt_of_le hl with rfl | hl2
  · simp only [pow_one, Nat.sum_range_choose, Finset.sum_range_succ _ (c + 1)]
    have hmono := mono_m_le 1 c m (3 * c - 1) hcm hm_le
    simp only [pow_one] at hmono
    have hdel := delta_pos c hc1
    have hS3pos : 0 < ∑ i ∈ Finset.range (c + 1), (3 * c - 1).choose i := by
      have h0 := Finset.single_le_sum (f := fun i => (3 * c - 1).choose i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos c))
      simp only [Nat.choose_zero_right] at h0
      omega
    have hlt_m : m.choose (c + 1) < ∑ i ∈ Finset.range (c + 1), m.choose i := by
      have hprod : m.choose (c + 1) * ∑ i ∈ Finset.range (c + 1), (3 * c - 1).choose i <
          (∑ i ∈ Finset.range (c + 1), m.choose i) *
            ∑ i ∈ Finset.range (c + 1), (3 * c - 1).choose i := by
        calc m.choose (c + 1) * ∑ i ∈ Finset.range (c + 1), (3 * c - 1).choose i
            ≤ (3 * c - 1).choose (c + 1) * ∑ i ∈ Finset.range (c + 1), m.choose i := hmono
          _ < (∑ i ∈ Finset.range (c + 1), (3 * c - 1).choose i) *
              ∑ i ∈ Finset.range (c + 1), m.choose i := Nat.mul_lt_mul_of_pos_right hdel hSpos
          _ = (∑ i ∈ Finset.range (c + 1), m.choose i) *
              ∑ i ∈ Finset.range (c + 1), (3 * c - 1).choose i := by ring
      by_contra hge
      push_neg at hge
      nlinarith
    have h2c : 0 < 2 ^ c := by positivity
    rw [pow_succ]
    nlinarith
  · have hcore := core_ge_two l c hl2 hc1
    have hmono := mono_m_le l c m (3 * c) hcm (by omega)
    have hS3pos : 0 < ∑ i ∈ Finset.range (c + 1), ((3 * c).choose i) ^ l := by
      have h0 := Finset.single_le_sum (f := fun i => ((3 * c).choose i) ^ l)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos c))
      simp only [Nat.choose_zero_right, one_pow] at h0
      omega
    rw [Finset.sum_range_succ (fun i => ((3 * c).choose i) ^ l) (c + 1)] at hcore
    rw [Finset.sum_range_succ (fun i => (m.choose i) ^ l) (c + 1)]
    have hDlt : ∑ i ∈ Finset.range (c + 1), (c.choose i) ^ l <
        ∑ i ∈ Finset.range (c + 2), ((c + 1).choose i) ^ l := by
      have h1 := denom_step_bound l c hl
      have h2l : (c + 2) ^ (l - 1) < (2 ^ l : ℕ) * (c + 1) ^ (l - 1) := by
        have hstep : c + 2 ≤ 2 * (c + 1) := by omega
        have hp : (c + 2) ^ (l - 1) ≤ (2 * (c + 1)) ^ (l - 1) := Nat.pow_le_pow_left hstep (l - 1)
        rw [mul_pow] at hp
        have hnl : l - 1 + 1 = l := Nat.sub_add_cancel hl
        rw [← hnl, pow_succ]
        have hpos : 0 < 2 ^ (l - 1) * (c + 1) ^ (l - 1) := by positivity
        omega
      nlinarith
    set Dm := ∑ i ∈ Finset.range (c + 1), (c.choose i) ^ l
    set Dp := ∑ i ∈ Finset.range (c + 2), ((c + 1).choose i) ^ l
    set Sm := ∑ i ∈ Finset.range (c + 1), (m.choose i) ^ l
    set S3 := ∑ i ∈ Finset.range (c + 1), ((3 * c).choose i) ^ l
    have hcore' : ((3 * c).choose (c + 1)) ^ l * Dm < S3 * (Dp - Dm) := by
      have : (S3 + ((3 * c).choose (c + 1)) ^ l) * Dm < S3 * Dp := hcore
      have hsub : S3 * Dm + S3 * (Dp - Dm) = S3 * Dp := by
        rw [← mul_add, Nat.add_sub_of_le hDlt.le]
      nlinarith
    have hfin : (m.choose (c + 1)) ^ l * Dm < Sm * (Dp - Dm) := by
      have hprod : (m.choose (c + 1)) ^ l * Dm * S3 < Sm * (Dp - Dm) * S3 := by
        calc (m.choose (c + 1)) ^ l * Dm * S3
            = ((m.choose (c + 1)) ^ l * S3) * Dm := by ring
          _ ≤ (((3 * c).choose (c + 1)) ^ l * Sm) * Dm := Nat.mul_le_mul_right _ hmono
          _ = Sm * (((3 * c).choose (c + 1)) ^ l * Dm) := by ring
          _ < Sm * (S3 * (Dp - Dm)) := Nat.mul_lt_mul_of_pos_left hcore' hSpos
          _ = Sm * (Dp - Dm) * S3 := by ring
      by_contra hge
      push_neg at hge
      nlinarith
    have hsub : Sm * Dm + Sm * (Dp - Dm) = Sm * Dp := by
      rw [← mul_add, Nat.add_sub_of_le hDlt.le]
    nlinarith

end OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H1
