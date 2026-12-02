import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3
import Mathlib

namespace OMA.Erdos288R3H1

open Finset
open scoped Classical

private lemma log_factorial_eq_sum_Icc (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, ← ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

private lemma card_filter_dvd_Icc (n d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
  have heq : (Finset.Icc 1 n).filter (fun m => d ∣ m) =
      (Finset.Icc 1 (n / d)).image (fun k => d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hm1
      · have hle : d * k ≤ n := hmn
        have hdm := Nat.div_add_mod n d
        have hml := Nat.mod_lt n (by omega : 0 < d)
        by_contra hgt
        have hge : n / d + 1 ≤ k := by omega
        have hmul : d * (n / d + 1) ≤ d * k := Nat.mul_le_mul_left d hge
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · calc d * k ≤ d * (n / d) := Nat.mul_le_mul_left d hkn
          _ ≤ n := Nat.mul_div_le n d
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.mul_left_cancel (by omega) h),
    Nat.card_Icc]
  omega

private lemma log_factorial_eq_sum_vonMangoldt (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  rw [log_factorial_eq_sum_Icc]
  have h1 : ∀ m ∈ Finset.Icc 1 n,
      Real.log (m : ℝ) = ∑ d ∈ Finset.Icc 1 n, if d ∣ m then ArithmeticFunction.vonMangoldt d else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdm, hm0⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
      have hdn : d ≤ n := (Nat.le_of_dvd (by omega) hdm).trans hmn
      exact ⟨⟨hd1, hdn⟩, hdm⟩
    · rintro ⟨⟨_, _⟩, hdm⟩
      exact ⟨hdm, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_dvd_Icc n d hd1]

private lemma log_factorial_div_eq_sum (n k : ℕ) (hk : 1 ≤ k) :
    Real.log ((n / k).factorial : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (((n / d) / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  rw [log_factorial_eq_sum_vonMangoldt (n / k)]
  have hsub : Finset.Icc 1 (n / k) ⊆ Finset.Icc 1 n := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.div_le_self n k)⟩
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm k d, ← Nat.div_div_eq_div_mul]
  · intro d hd hnot
    have hgt : n / k < d := by
      have h1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    have h0 : (n / d) / k = 0 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm d k, ← Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt hgt
    rw [h0]
    simp

private def f30z (m : ℕ) : ℤ :=
  (m : ℤ) + (m / 30 : ℕ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ)

private lemma f30z_le_one (m : ℕ) : f30z m ≤ 1 := by
  unfold f30z
  omega

private lemma f30z_ge_two_bands (m : ℕ) :
    (if 1 ≤ m ∧ m < 6 then (1 : ℤ) else 0) + (if 7 ≤ m ∧ m < 10 then 1 else 0) ≤ f30z m := by
  unfold f30z
  split_ifs <;> omega

private noncomputable def T30 (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) + Real.log ((n / 30).factorial : ℝ) -
    Real.log ((n / 2).factorial : ℝ) - Real.log ((n / 3).factorial : ℝ) -
    Real.log ((n / 5).factorial : ℝ)

private lemma T30_eq_sum (n : ℕ) :
    T30 n = ∑ d ∈ Finset.Icc 1 n, (f30z (n / d) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  unfold T30
  rw [log_factorial_eq_sum_vonMangoldt n,
    log_factorial_div_eq_sum n 30 (by decide),
    log_factorial_div_eq_sum n 2 (by decide),
    log_factorial_div_eq_sum n 3 (by decide),
    log_factorial_div_eq_sum n 5 (by decide)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold f30z
  push_cast
  ring

private lemma psi_nat_eq_sum_Icc (n : ℕ) :
    Chebyshev.psi (n : ℝ) = ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

private lemma T30_le_psi (n : ℕ) : T30 n ≤ Chebyshev.psi (n : ℝ) := by
  rw [T30_eq_sum, psi_nat_eq_sum_Icc]
  refine Finset.sum_le_sum fun d _ => ?_
  have hf : (f30z (n / d) : ℝ) ≤ 1 := by exact_mod_cast f30z_le_one (n / d)
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

private lemma div_ge_iff_le_div {n d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    k ≤ n / d ↔ d ≤ n / k := by
  have hd0 : 0 < d := by omega
  have hk0 : 0 < k := by omega
  constructor
  · intro h
    have hmul : d * k ≤ n := (Nat.mul_le_mul_left d h).trans (Nat.mul_div_le n d)
    have hdm := Nat.div_add_mod n k
    have hml := Nat.mod_lt n hk0
    by_contra hgt
    have hge : n / k + 1 ≤ d := by omega
    have hmul2 : k * (n / k + 1) ≤ k * d := Nat.mul_le_mul_left k hge
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k d] at hmul2
    omega
  · intro h
    have hmul : k * d ≤ n := (Nat.mul_le_mul_left k h).trans (Nat.mul_div_le n k)
    have hdm := Nat.div_add_mod n d
    have hml := Nat.mod_lt n hd0
    by_contra hgt
    have hge : n / d + 1 ≤ k := by omega
    have hmul2 : d * (n / d + 1) ≤ d * k := Nat.mul_le_mul_left d hge
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k] at hmul2
    omega

private lemma psi_sub_psi_eq_Ioc {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) =
      ∑ d ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt d := by
  rw [psi_nat_eq_sum_Icc, psi_nat_eq_sum_Icc]
  have hsplit : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc] at h1; simp only [Finset.mem_Ioc] at h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  ring

private lemma psi_band_le_T30 (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) +
      Chebyshev.psi ((n / 7 : ℕ) : ℝ) - Chebyshev.psi ((n / 10 : ℕ) : ℝ) ≤ T30 n := by
  have h1 : Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 n,
        if 1 ≤ n / d ∧ n / d < 6 then ArithmeticFunction.vonMangoldt d else 0 := by
    rw [psi_sub_psi_eq_Ioc (Nat.div_le_self n 6), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hgt, hle⟩
      have hd1 : 1 ≤ d := by omega
      have hge1 : 1 ≤ n / d := (div_ge_iff_le_div hd1 (by decide)).mpr (by simpa using hle)
      have hlt6 : n / d < 6 := by
        by_contra h6
        have := (div_ge_iff_le_div hd1 (by decide)).mp (by omega : 6 ≤ n / d)
        omega
      exact ⟨⟨hd1, hle⟩, hge1, hlt6⟩
    · rintro ⟨⟨hd1, hle⟩, _, hlt6⟩
      have hgt : n / 6 < d := by
        by_contra hle6
        have := (div_ge_iff_le_div hd1 (by decide)).mpr (by omega : d ≤ n / 6)
        omega
      exact ⟨hgt, hle⟩
  have h2 : Chebyshev.psi ((n / 7 : ℕ) : ℝ) - Chebyshev.psi ((n / 10 : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 n,
        if 7 ≤ n / d ∧ n / d < 10 then ArithmeticFunction.vonMangoldt d else 0 := by
    have hle7 : n / 10 ≤ n / 7 := by omega
    rw [psi_sub_psi_eq_Ioc hle7, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hgt, hle⟩
      have hd1 : 1 ≤ d := by omega
      have hdn : d ≤ n := hle.trans (Nat.div_le_self n 7)
      have hge7 : 7 ≤ n / d := (div_ge_iff_le_div hd1 (by decide)).mpr hle
      have hlt10 : n / d < 10 := by
        by_contra h10
        have := (div_ge_iff_le_div hd1 (by decide)).mp (by omega : 10 ≤ n / d)
        omega
      exact ⟨⟨hd1, hdn⟩, hge7, hlt10⟩
    · rintro ⟨⟨hd1, _⟩, hge7, hlt10⟩
      have hle7' : d ≤ n / 7 := (div_ge_iff_le_div hd1 (by decide)).mp hge7
      have hgt10 : n / 10 < d := by
        by_contra hle10
        have := (div_ge_iff_le_div hd1 (by decide)).mpr (by omega : d ≤ n / 10)
        omega
      exact ⟨hgt10, hle7'⟩
  have hsum : Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) +
      Chebyshev.psi ((n / 7 : ℕ) : ℝ) - Chebyshev.psi ((n / 10 : ℕ) : ℝ) =
      (Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ)) +
        (Chebyshev.psi ((n / 7 : ℕ) : ℝ) - Chebyshev.psi ((n / 10 : ℕ) : ℝ)) := by ring
  rw [hsum, h1, h2, ← Finset.sum_add_distrib, T30_eq_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have hband : (((if 1 ≤ n / d ∧ n / d < 6 then (1 : ℤ) else 0) +
      (if 7 ≤ n / d ∧ n / d < 10 then 1 else 0) : ℤ) : ℝ) ≤ (f30z (n / d) : ℝ) := by
    exact_mod_cast f30z_ge_two_bands (n / d)
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  have hmul := mul_le_mul_of_nonneg_right hband hL
  have hlhs : (if 1 ≤ n / d ∧ n / d < 6 then ArithmeticFunction.vonMangoldt d else 0) +
      (if 7 ≤ n / d ∧ n / d < 10 then ArithmeticFunction.vonMangoldt d else 0) =
      (((if 1 ≤ n / d ∧ n / d < 6 then (1 : ℤ) else 0) +
        (if 7 ≤ n / d ∧ n / d < 10 then 1 else 0) : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
    split_ifs <;> push_cast <;> ring
  linarith

private noncomputable def gStir (x : ℝ) : ℝ := x * Real.log x - x

private lemma gStir_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : gStir a ≤ gStir b := by
  unfold gStir
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlog_div : Real.log a - Real.log b ≤ a / b - 1 := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have hmul : b * (Real.log a - Real.log b) ≤ a - b := by
    have h1 := mul_le_mul_of_nonneg_left hlog_div hb0.le
    have h2 : b * (a / b - 1) = a - b := by field_simp [hb0.ne']
    linarith
  have hba : 0 ≤ (b - a) * Real.log a := mul_nonneg (by linarith) hloga
  nlinarith

private lemma gStir_step_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) :
    gStir b - gStir a ≤ Real.log b := by
  unfold gStir
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hlog_div : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
    have h1 := mul_le_mul_of_nonneg_left hlog_div ha0.le
    have h2 : a * (b / a - 1) = b - a := by field_simp [ha0.ne']
    linarith
  have h1 : (b - a) * Real.log b ≤ Real.log b := by nlinarith
  nlinarith

private lemma log_factorial_lower {m : ℕ} (hm : 1 ≤ m) :
    gStir (m : ℝ) + 1 ≤ Real.log (m.factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp [gStir]
  | succ k hk ih =>
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep := gStir_step_le hkR (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      (by push_cast; linarith)
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    linarith

private lemma log_factorial_upper {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ gStir (m : ℝ) + Real.log (m : ℝ) + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp [gStir]
  | succ k hk ih =>
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
    have hk10 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog_div : Real.log (k : ℝ) - Real.log ((k : ℝ) + 1) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 := by
      rw [← Real.log_div hk0.ne' hk10.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hk0 hk10)
    have hmul : ((k : ℝ) + 1) * (Real.log (k : ℝ) - Real.log ((k : ℝ) + 1)) ≤ -1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_div hk10.le
      have h2 : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by
        field_simp [hk10.ne']
        ring
      linarith
    have hmul_exp : (k : ℝ) * Real.log (k : ℝ) + Real.log (k : ℝ) -
        ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) ≤ -1 := by
      have hexp : ((k : ℝ) + 1) * (Real.log (k : ℝ) - Real.log ((k : ℝ) + 1)) =
          (k : ℝ) * Real.log (k : ℝ) + Real.log (k : ℝ) - ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) := by
        ring
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    unfold gStir at ih ⊢
    push_cast
    linarith

private noncomputable def A_cheb : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

private lemma A_cheb_pos : 0 < A_cheb := by
  unfold A_cheb
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  linarith

private lemma gStir_T30_exact {x : ℝ} (hx : 0 < x) :
    gStir x + gStir (x / 30) - gStir (x / 2) - gStir (x / 3) - gStir (x / 5) = A_cheb * x := by
  unfold gStir A_cheb
  rw [Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num)]
  have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h30]
  ring

private lemma nat_div_bounds {n k : ℕ} (hk : 1 ≤ k) :
    (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k : ℕ) : ℝ) ∧ ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdm := Nat.div_add_mod n k
  have hml := Nat.mod_lt n (by omega : 0 < k)
  have h1 : (k : ℝ) * ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by
    have : k * (n / k) ≤ n := Nat.mul_div_le n k
    exact_mod_cast this
  have h2 : (n : ℝ) ≤ (k : ℝ) * (((n / k : ℕ) : ℝ) + 1) := by
    have : n ≤ k * (n / k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact_mod_cast this
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hk0]
    linarith
  · rw [le_div_iff₀ hk0]
    linarith

private lemma T30_lower {n : ℕ} (hn : 30 ≤ n) :
    A_cheb * (n : ℝ) - 5 * Real.log (n : ℝ) - 5 ≤ T30 n := by
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have h1 := log_factorial_lower (m := n) (by omega)
  have h30 := log_factorial_lower (m := n / 30) (by omega)
  have h2 := log_factorial_upper (m := n / 2) (by omega)
  have h3 := log_factorial_upper (m := n / 3) (by omega)
  have h5 := log_factorial_upper (m := n / 5) (by omega)
  have hb30 := nat_div_bounds (n := n) (k := 30) (by decide)
  have hb2 := nat_div_bounds (n := n) (k := 2) (by decide)
  have hb3 := nat_div_bounds (n := n) (k := 3) (by decide)
  have hb5 := nat_div_bounds (n := n) (k := 5) (by decide)
  have hq30_ge1 : (1 : ℝ) ≤ ((n / 30 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 30)
  have hq2_ge1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hq3_ge1 : (1 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 3)
  have hq5_ge1 : (1 : ℝ) ≤ ((n / 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 5)
  have hg30 : gStir ((n : ℝ) / 30) - gStir ((n / 30 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    have hst := gStir_step_le hq30_ge1 hb30.2 (by linarith)
    have hlg : Real.log ((n : ℝ) / 30) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hg2 : gStir ((n / 2 : ℕ) : ℝ) ≤ gStir ((n : ℝ) / 2) := gStir_mono hq2_ge1 hb2.2
  have hg3 : gStir ((n / 3 : ℕ) : ℝ) ≤ gStir ((n : ℝ) / 3) := gStir_mono hq3_ge1 hb3.2
  have hg5 : gStir ((n / 5 : ℕ) : ℝ) ≤ gStir ((n : ℝ) / 5) := gStir_mono hq5_ge1 hb5.2
  have hl2 : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log ((n / 3 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl5 : Real.log ((n / 5 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hex := gStir_T30_exact (by linarith : (0 : ℝ) < (n : ℝ))
  unfold T30
  linarith

private lemma T30_upper {n : ℕ} (hn : 30 ≤ n) :
    T30 n ≤ A_cheb * (n : ℝ) + 5 * Real.log (n : ℝ) + 5 := by
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have h1 := log_factorial_upper (m := n) (by omega)
  have h30 := log_factorial_upper (m := n / 30) (by omega)
  have h2 := log_factorial_lower (m := n / 2) (by omega)
  have h3 := log_factorial_lower (m := n / 3) (by omega)
  have h5 := log_factorial_lower (m := n / 5) (by omega)
  have hb30 := nat_div_bounds (n := n) (k := 30) (by decide)
  have hb2 := nat_div_bounds (n := n) (k := 2) (by decide)
  have hb3 := nat_div_bounds (n := n) (k := 3) (by decide)
  have hb5 := nat_div_bounds (n := n) (k := 5) (by decide)
  have hq30_ge1 : (1 : ℝ) ≤ ((n / 30 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 30)
  have hq2_ge1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hq3_ge1 : (1 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 3)
  have hq5_ge1 : (1 : ℝ) ≤ ((n / 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 5)
  have hg30 : gStir ((n / 30 : ℕ) : ℝ) ≤ gStir ((n : ℝ) / 30) := gStir_mono hq30_ge1 hb30.2
  have hg2 : gStir ((n : ℝ) / 2) - gStir ((n / 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    have hst := gStir_step_le hq2_ge1 hb2.2 (by linarith)
    have hlg : Real.log ((n : ℝ) / 2) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hg3 : gStir ((n : ℝ) / 3) - gStir ((n / 3 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    have hst := gStir_step_le hq3_ge1 hb3.2 (by linarith)
    have hlg : Real.log ((n : ℝ) / 3) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hg5 : gStir ((n : ℝ) / 5) - gStir ((n / 5 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    have hst := gStir_step_le hq5_ge1 hb5.2 (by linarith)
    have hlg : Real.log ((n : ℝ) / 5) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hl30 : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hex := gStir_T30_exact (by linarith : (0 : ℝ) < (n : ℝ))
  unfold T30
  linarith

private lemma psi_lower_A {n : ℕ} (hn : 30 ≤ n) :
    A_cheb * (n : ℝ) - 5 * Real.log (n : ℝ) - 5 ≤ Chebyshev.psi (n : ℝ) :=
  (T30_lower hn).trans (T30_le_psi n)

private lemma sqrt_mul_log_le_of_large {K : ℝ} (hK : 1 ≤ K) {x : ℝ} (hx : K ^ 4 ≤ x) :
    Real.sqrt x * Real.log x ≤ (4 / K) * x ∧ Real.sqrt x ≤ (1 / K) * x ∧
      Real.log x ≤ (4 / K) * x := by
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hK4 : 1 ≤ K ^ 4 := by
    have : K ^ 4 = (K ^ 2) ^ 2 := by ring
    nlinarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  set s : ℝ := Real.sqrt x
  set u : ℝ := Real.sqrt s
  have hs0 : 0 ≤ s := Real.sqrt_nonneg x
  have hu0 : 0 ≤ u := Real.sqrt_nonneg s
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx0
  have hu2 : u ^ 2 = s := Real.sq_sqrt hs0
  have hu4 : u ^ 4 = x := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hu2]
      _ = x := hs2
  have huK : K ≤ u := by
    by_contra hlt
    have h1 : u ^ 2 < K ^ 2 := by nlinarith
    have h2 : (u ^ 2) ^ 2 < (K ^ 2) ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg K]
    have h3 : u ^ 4 < K ^ 4 := by linarith [show u ^ 4 = (u ^ 2) ^ 2 by ring, show K ^ 4 = (K ^ 2) ^ 2 by ring]
    linarith
  have hu_pos : 0 < u := by linarith
  have hlog : Real.log x ≤ 4 * u := by
    have hx_eq : Real.log x = 4 * Real.log u := by
      rw [← hu4, Real.log_pow]; push_cast; ring
    have hlu := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hK0 : 0 < K := by linarith
  have hu3_le : u ^ 3 * K ≤ x := by
    calc u ^ 3 * K ≤ u ^ 3 * u := mul_le_mul_of_nonneg_left huK (pow_nonneg hu0 3)
      _ = u ^ 4 := by ring
      _ = x := hu4
  have hs_le_u3 : s ≤ u ^ 3 := by
    have : 1 ≤ u := by linarith
    have : u ^ 2 ≤ u ^ 3 := by nlinarith [sq_nonneg u]
    linarith
  have hu_le_u3 : u ≤ u ^ 3 := by
    have : 1 ≤ u := by linarith
    nlinarith [sq_nonneg u]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : s * Real.log x ≤ 4 * u ^ 3 := by
      calc s * Real.log x ≤ s * (4 * u) := mul_le_mul_of_nonneg_left hlog hs0
        _ = 4 * u ^ 3 := by rw [← hu2]; ring
    have h2 : K * (s * Real.log x) ≤ 4 * x := by nlinarith
    have h3 : (4 / K) * x = (4 * x) / K := by ring
    rw [h3, le_div_iff₀ hK0]
    linarith
  · have h2 : K * s ≤ x := by nlinarith
    have h3 : (1 / K) * x = x / K := by ring
    rw [h3, le_div_iff₀ hK0]
    linarith
  · have h2 : K * Real.log x ≤ 4 * x := by nlinarith
    have h3 : (4 / K) * x = (4 * x) / K := by ring
    rw [h3, le_div_iff₀ hK0]
    linarith

private lemma exists_nat_ge (r : ℝ) : ∃ N : ℕ, r ≤ (N : ℝ) :=
  ⟨Nat.ceil r, Nat.le_ceil r⟩

private lemma psi_upper_13_11 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Chebyshev.psi (n : ℝ) ≤ (13 / 11 : ℝ) * A_cheb * (n : ℝ) + C * Real.sqrt (n : ℝ) := by
  have hA : 0 < A_cheb := A_cheb_pos
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_ge (max 1 (8400 / A_cheb + 2000 + 210 / A_cheb))
  set K : ℝ := (K_nat : ℝ)
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK_nat
  have hK_big : 8400 / A_cheb + 2000 + 210 / A_cheb ≤ K := (le_max_right _ _).trans hK_nat
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max 210 (K ^ 4))
  have hN0_210 : 210 ≤ N0 := by
    have : (210 : ℝ) ≤ (N0 : ℝ) := (le_max_left _ _).trans hN0
    exact_mod_cast this
  have hN0_K4 : K ^ 4 ≤ (N0 : ℝ) := (le_max_right _ _).trans hN0
  set C : ℝ := 6 * Real.sqrt (N0 : ℝ)
  refine ⟨C, by positivity, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N0
    · have hpsi_triv : Chebyshev.psi (n : ℝ) ≤ 6 * (n : ℝ) := by
        have h1 := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (by positivity)
        have hlog4 : Real.log 4 ≤ 2 := by
          have h2 : Real.log 2 < 1 := by
            have := Real.log_two_lt_d9
            linarith
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
            push_cast; ring
          linarith
        nlinarith
      have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N0 : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hn.le)
      have h6n : 6 * (n : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
        dsimp [C]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hA_nn : 0 ≤ (13 / 11 : ℝ) * A_cheb * (n : ℝ) := by positivity
      linarith
    · have hn_ge : N0 ≤ n := by omega
      have hn30 : 30 ≤ n := by omega
      have hn7_30 : 30 ≤ n / 7 := by omega
      have hband := psi_band_le_T30 n
      have hT := T30_upper hn30
      have hlow7 := psi_lower_A hn7_30
      have hih6 := ih (n / 6) (by omega)
      have hih10 := ih (n / 10) (by omega)
      have hdiv6 : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := (nat_div_bounds (n := n) (k := 6) (by decide)).2
      have hdiv10 : ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) / 10 := (nat_div_bounds (n := n) (k := 10) (by decide)).2
      have hdiv7 : (n : ℝ) / 7 - 1 ≤ ((n / 7 : ℕ) : ℝ) := (nat_div_bounds (n := n) (k := 7) (by decide)).1
      have hlog7 : Real.log ((n / 7 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        refine Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 7)) ?_
        exact_mod_cast Nat.div_le_self n 7
      have hsq6 : Real.sqrt ((n / 6 : ℕ) : ℝ) ≤ (41 / 100 : ℝ) * Real.sqrt (n : ℝ) := by
        have h1 : Real.sqrt ((n / 6 : ℕ) : ℝ) ^ 2 = ((n / 6 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg ((n / 6 : ℕ) : ℝ), Real.sqrt_nonneg (n : ℝ)]
      have hsq10 : Real.sqrt ((n / 10 : ℕ) : ℝ) ≤ (32 / 100 : ℝ) * Real.sqrt (n : ℝ) := by
        have h1 : Real.sqrt ((n / 10 : ℕ) : ℝ) ^ 2 = ((n / 10 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg ((n / 10 : ℕ) : ℝ), Real.sqrt_nonneg (n : ℝ)]
      have hsqrt_comb : C * Real.sqrt ((n / 6 : ℕ) : ℝ) + C * Real.sqrt ((n / 10 : ℕ) : ℝ) ≤
          C * Real.sqrt (n : ℝ) := by
        have hC0 : 0 ≤ C := by dsimp [C]; positivity
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hn_K4 : K ^ 4 ≤ (n : ℝ) := hN0_K4.trans (by exact_mod_cast hn_ge)
      have hlog_bd := (sqrt_mul_log_le_of_large hK1 hn_K4).2.2
      have h4K : (4 / K) * (n : ℝ) ≤ (1 / 2100 : ℝ) * (A_cheb * (n : ℝ)) := by
        have hK0 : 0 < K := by linarith
        have hinv : 4 / K ≤ (1 / 2100 : ℝ) * A_cheb := by
          rw [div_le_iff₀ hK0]
          have : 8400 / A_cheb ≤ K := by linarith [div_pos (by norm_num : (0 : ℝ) < 210) hA]
          have hmul := mul_le_mul_of_nonneg_left this hA.le
          have heq : A_cheb * (8400 / A_cheb) = 8400 := by field_simp [hA.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : (0 : ℝ) ≤ (n : ℝ))
        have heq : (1 / 2100 : ℝ) * A_cheb * (n : ℝ) = (1 / 2100 : ℝ) * (A_cheb * (n : ℝ)) := by ring
        linarith
      have h10_bd : (10 : ℝ) + A_cheb ≤ (1 / 210 : ℝ) * (A_cheb * (n : ℝ)) := by
        have hn_ge_K : K ≤ (n : ℝ) := by
          have hK2 : 1 ≤ K ^ 2 := by nlinarith
          have hK3 : 1 ≤ K ^ 3 := by nlinarith
          have : K ≤ K ^ 4 := by
            have : K ^ 4 = K * K ^ 3 := by ring
            nlinarith
          linarith
        have hA_mul : 210 * (10 + A_cheb) ≤ A_cheb * K := by
          have h1 : 2100 / A_cheb + 210 ≤ K := by
            have h2100 : 2100 / A_cheb ≤ 8400 / A_cheb := by
              have : 0 < 1 / A_cheb := by positivity
              nlinarith [show 2100 / A_cheb = 2100 * (1 / A_cheb) by ring,
                show 8400 / A_cheb = 8400 * (1 / A_cheb) by ring]
            linarith [div_pos (by norm_num : (0 : ℝ) < 210) hA]
          have hmul := mul_le_mul_of_nonneg_left h1 hA.le
          have heq : A_cheb * (2100 / A_cheb + 210) = 210 * (10 + A_cheb) := by
            field_simp [hA.ne']; ring
          linarith
        have : A_cheb * K ≤ A_cheb * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_K hA.le
        linarith
      have hlin_err : 10 * Real.log (n : ℝ) + 10 + A_cheb ≤ (1 / 105 : ℝ) * (A_cheb * (n : ℝ)) := by
        linarith
      have hA6 : (13 / 11 : ℝ) * A_cheb * ((n / 6 : ℕ) : ℝ) ≤ (13 / 66 : ℝ) * (A_cheb * (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv6 (by positivity : (0 : ℝ) ≤ (13 / 11 : ℝ) * A_cheb)
        have h2 : (13 / 11 : ℝ) * A_cheb * ((n : ℝ) / 6) = (13 / 66 : ℝ) * (A_cheb * (n : ℝ)) := by ring
        linarith
      have hA10 : (13 / 11 : ℝ) * A_cheb * ((n / 10 : ℕ) : ℝ) ≤ (13 / 110 : ℝ) * (A_cheb * (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv10 (by positivity : (0 : ℝ) ≤ (13 / 11 : ℝ) * A_cheb)
        have h2 : (13 / 11 : ℝ) * A_cheb * ((n : ℝ) / 10) = (13 / 110 : ℝ) * (A_cheb * (n : ℝ)) := by ring
        linarith
      have hA7 : (1 / 7 : ℝ) * (A_cheb * (n : ℝ)) - A_cheb ≤ A_cheb * ((n / 7 : ℕ) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv7 hA.le
        have h2 : A_cheb * ((n : ℝ) / 7 - 1) = (1 / 7 : ℝ) * (A_cheb * (n : ℝ)) - A_cheb := by ring
        linarith
      have hgoal_eq : (13 / 11 : ℝ) * A_cheb * (n : ℝ) = (13 / 11 : ℝ) * (A_cheb * (n : ℝ)) := by ring
      rw [hgoal_eq]
      linarith

private lemma theta_sub_theta_eq_log_prod {m n : ℕ} (hmn : m ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta (m : ℝ) =
      Real.log (((∏ p ∈ (Finset.Ioc m n).filter Nat.Prime, p : ℕ) : ℝ)) := by
  have ht : ∀ k : ℕ, Chebyshev.theta (k : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 k).filter Nat.Prime, Real.log (p : ℝ) := by
    intro k
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
  rw [ht n, ht m]
  have hsplit : (Finset.Ioc 0 n).filter Nat.Prime =
      (Finset.Ioc 0 m).filter Nat.Prime ∪ (Finset.Ioc m n).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint ((Finset.Ioc 0 m).filter Nat.Prime) ((Finset.Ioc m n).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

private lemma exists_large_analytic_bounds :
    ∃ B : ℕ, 40 ≤ B ∧ ∀ b : ℕ, B ≤ b →
      (∃ p : ℕ, p.Prime ∧ 3 * b / 4 < p ∧ p ≤ b) ∧
      Chebyshev.lcmUpto b <
        (∏ p ∈ (Finset.Ioc (b / 3) b).filter Nat.Prime, p) *
          (∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p) := by
  obtain ⟨C, hC0, hpsi_up⟩ := psi_upper_13_11
  have hA : 0 < A_cheb := A_cheb_pos
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_ge (max 1 ((1000 * (C + 10) + 1000) / A_cheb + 1000))
  set K : ℝ := (K_nat : ℝ)
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK_nat
  have hK_big : (1000 * (C + 10) + 1000) / A_cheb + 1000 ≤ K := (le_max_right _ _).trans hK_nat
  obtain ⟨B, hB⟩ := exists_nat_ge (max 40 (K ^ 4))
  have hB40 : 40 ≤ B := by
    have : (40 : ℝ) ≤ (B : ℝ) := (le_max_left _ _).trans hB
    exact_mod_cast this
  have hBK4 : K ^ 4 ≤ (B : ℝ) := (le_max_right _ _).trans hB
  refine ⟨B, hB40, fun b hb => ?_⟩
  have hb40 : 40 ≤ b := hB40.trans hb
  have hbR : (40 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb40
  have hb_K4 : K ^ 4 ≤ (b : ℝ) := hBK4.trans (by exact_mod_cast hb)
  have hbd := sqrt_mul_log_le_of_large hK1 hb_K4
  have hK0 : 0 < K := by linarith
  have hinv_A : (C + 10) / K ≤ (1 / 1000 : ℝ) * A_cheb := by
    rw [div_le_iff₀ hK0]
    have h1 : 1000 * (C + 10) / A_cheb ≤ K := by
      have : 0 ≤ 1000 / A_cheb := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hA.le
    have heq : A_cheb * (1000 * (C + 10) / A_cheb) = 1000 * (C + 10) := by field_simp [hA.ne']
    linarith
  have herr_small : (2 * C + 16) * Real.sqrt (b : ℝ) + 4 * Real.sqrt (b : ℝ) * Real.log (b : ℝ) +
      5 * Real.log (b : ℝ) + 5 < (1 / 66 : ℝ) * (A_cheb * (b : ℝ)) := by
    have h1 : Real.sqrt (b : ℝ) ≤ (1 / K) * (b : ℝ) := hbd.2.1
    have h2 : Real.sqrt (b : ℝ) * Real.log (b : ℝ) ≤ (4 / K) * (b : ℝ) := hbd.1
    have h3 : Real.log (b : ℝ) ≤ (4 / K) * (b : ℝ) := hbd.2.2
    have h5 : (5 : ℝ) ≤ (5 / K) * (b : ℝ) := by
      have hKb : K ≤ (b : ℝ) := by
        have hK2 : 1 ≤ K ^ 2 := by nlinarith
        have hK3 : 1 ≤ K ^ 3 := by nlinarith
        have : K ≤ K ^ 4 := by
          have : K ^ 4 = K * K ^ 3 := by ring
          nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hKb (by positivity : (0 : ℝ) ≤ 5 / K)
      have heq : (5 / K) * K = 5 := by field_simp [hK0.ne']
      linarith
    have hsum : (2 * C + 16) * Real.sqrt (b : ℝ) + 4 * Real.sqrt (b : ℝ) * Real.log (b : ℝ) +
        5 * Real.log (b : ℝ) + 5 ≤ ((2 * C + 57) / K) * (b : ℝ) := by
      have h2C : 0 ≤ 2 * C + 16 := by linarith
      have hc1 : (2 * C + 16) * Real.sqrt (b : ℝ) ≤ (2 * C + 16) * ((1 / K) * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 h2C
      have hcomb : (2 * C + 16) * ((1 / K) * (b : ℝ)) + 4 * ((4 / K) * (b : ℝ)) +
          5 * ((4 / K) * (b : ℝ)) + (5 / K) * (b : ℝ) = ((2 * C + 57) / K) * (b : ℝ) := by ring
      linarith
    have h6 : (2 * C + 57) / K ≤ 6 * ((C + 10) / K) := by
      have hnum : 2 * C + 57 ≤ 6 * (C + 10) := by linarith
      rw [show 6 * ((C + 10) / K) = (6 * (C + 10)) / K by ring, div_le_div_iff₀ hK0 hK0]
      exact mul_le_mul_of_nonneg_right hnum hK0.le
    have h7 : ((2 * C + 57) / K) * (b : ℝ) ≤ (6 / 1000 : ℝ) * (A_cheb * (b : ℝ)) := by
      have h8 : (2 * C + 57) / K ≤ (6 / 1000 : ℝ) * A_cheb := by linarith
      have hmul := mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℝ) ≤ (b : ℝ))
      have heq : (6 / 1000 : ℝ) * A_cheb * (b : ℝ) = (6 / 1000 : ℝ) * (A_cheb * (b : ℝ)) := by ring
      linarith
    have hAb : 0 < A_cheb * (b : ℝ) := mul_pos hA (by linarith)
    linarith
  have hpsi_b := psi_lower_A (n := b) (by omega)
  have hdiff_b := Chebyshev.psi_sub_theta_le (x := (b : ℝ)) (by linarith)
  constructor
  · have hup := hpsi_up (3 * b / 4)
    have hdiv34 : ((3 * b / 4 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (b : ℝ) := by
      have h1 : 4 * (3 * b / 4) ≤ 3 * b := Nat.mul_div_le (3 * b) 4
      have h2 : (4 : ℝ) * ((3 * b / 4 : ℕ) : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast h1
      linarith
    have hsq34 : Real.sqrt ((3 * b / 4 : ℕ) : ℝ) ≤ Real.sqrt (b : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 3 * b / 4 ≤ b))
    have hth34 : Chebyshev.theta ((3 * b / 4 : ℕ) : ℝ) ≤ Chebyshev.psi ((3 * b / 4 : ℕ) : ℝ) :=
      Chebyshev.theta_le_psi _
    have hpos_th : 0 < Chebyshev.theta (b : ℝ) - Chebyshev.theta ((3 * b / 4 : ℕ) : ℝ) := by
      have hA34 : (13 / 11 : ℝ) * A_cheb * ((3 * b / 4 : ℕ) : ℝ) ≤ (39 / 44 : ℝ) * (A_cheb * (b : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv34 (by positivity : (0 : ℝ) ≤ (13 / 11 : ℝ) * A_cheb)
        have h2 : (13 / 11 : ℝ) * A_cheb * ((3 / 4 : ℝ) * (b : ℝ)) = (39 / 44 : ℝ) * (A_cheb * (b : ℝ)) := by ring
        linarith
      have hC34 : C * Real.sqrt ((3 * b / 4 : ℕ) : ℝ) ≤ C * Real.sqrt (b : ℝ) :=
        mul_le_mul_of_nonneg_left hsq34 hC0
      have hAb : 0 < A_cheb * (b : ℝ) := mul_pos hA (by linarith)
      have hsqnn : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
      have hsqlognn : 0 ≤ Real.sqrt (b : ℝ) * Real.log (b : ℝ) := by
        have : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by linarith)
        positivity
      linarith
    rw [theta_sub_theta_eq_log_prod (by omega : 3 * b / 4 ≤ b)] at hpos_th
    by_contra hnone
    push_neg at hnone
    have hemp : (Finset.Ioc (3 * b / 4) b).filter Nat.Prime = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, hp⟩
      exact absurd h2 (not_le_of_gt (hnone p hp h1))
    rw [hemp, Finset.prod_empty] at hpos_th
    simp at hpos_th
  · have hup2 := hpsi_up (b / 2)
    have hup3 := hpsi_up (b / 3)
    have hdiv2 : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := (nat_div_bounds (n := b) (k := 2) (by decide)).2
    have hdiv3 : ((b / 3 : ℕ) : ℝ) ≤ (b : ℝ) / 3 := (nat_div_bounds (n := b) (k := 3) (by decide)).2
    have hsq2 : Real.sqrt ((b / 2 : ℕ) : ℝ) ≤ Real.sqrt (b : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self b 2)
    have hsq3 : Real.sqrt ((b / 3 : ℕ) : ℝ) ≤ Real.sqrt (b : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self b 3)
    have hth2 : Chebyshev.theta ((b / 2 : ℕ) : ℝ) ≤ Chebyshev.psi ((b / 2 : ℕ) : ℝ) :=
      Chebyshev.theta_le_psi _
    have hth3 : Chebyshev.theta ((b / 3 : ℕ) : ℝ) ≤ Chebyshev.psi ((b / 3 : ℕ) : ℝ) :=
      Chebyshev.theta_le_psi _
    have hlog_lt : Real.log (Chebyshev.lcmUpto b : ℝ) <
        Real.log (((∏ p ∈ (Finset.Ioc (b / 3) b).filter Nat.Prime, p) *
          (∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p) : ℕ) : ℝ) := by
      rw [← Chebyshev.psi_eq_log_lcmUpto b]
      have hUpos : 0 < ∏ p ∈ (Finset.Ioc (b / 3) b).filter Nat.Prime, p :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      have hPpos : 0 < ∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hUpos.ne') (by exact_mod_cast hPpos.ne'),
        ← theta_sub_theta_eq_log_prod (Nat.div_le_self b 3),
        ← theta_sub_theta_eq_log_prod (Nat.div_le_self b 2)]
      have hA2 : (13 / 11 : ℝ) * A_cheb * ((b / 2 : ℕ) : ℝ) ≤ (13 / 22 : ℝ) * (A_cheb * (b : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv2 (by positivity : (0 : ℝ) ≤ (13 / 11 : ℝ) * A_cheb)
        have h2 : (13 / 11 : ℝ) * A_cheb * ((b : ℝ) / 2) = (13 / 22 : ℝ) * (A_cheb * (b : ℝ)) := by ring
        linarith
      have hA3 : (13 / 11 : ℝ) * A_cheb * ((b / 3 : ℕ) : ℝ) ≤ (13 / 33 : ℝ) * (A_cheb * (b : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv3 (by positivity : (0 : ℝ) ≤ (13 / 11 : ℝ) * A_cheb)
        have h2 : (13 / 11 : ℝ) * A_cheb * ((b : ℝ) / 3) = (13 / 33 : ℝ) * (A_cheb * (b : ℝ)) := by ring
        linarith
      have hC2 : C * Real.sqrt ((b / 2 : ℕ) : ℝ) ≤ C * Real.sqrt (b : ℝ) :=
        mul_le_mul_of_nonneg_left hsq2 hC0
      have hC3 : C * Real.sqrt ((b / 3 : ℕ) : ℝ) ≤ C * Real.sqrt (b : ℝ) :=
        mul_le_mul_of_nonneg_left hsq3 hC0
      have hsqnn : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
      linarith
    have hLpos : (0 : ℝ) < (Chebyshev.lcmUpto b : ℝ) := by
      exact_mod_cast Chebyshev.lcmUpto_pos b
    have hUPpos : (0 : ℝ) < (((∏ p ∈ (Finset.Ioc (b / 3) b).filter Nat.Prime, p) *
        (∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p) : ℕ) : ℝ) := by
      have h1 : 0 < ∏ p ∈ (Finset.Ioc (b / 3) b).filter Nat.Prime, p :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      have h2 : 0 < ∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      exact_mod_cast Nat.mul_pos h1 h2
    have hltR : (Chebyshev.lcmUpto b : ℝ) <
        (((∏ p ∈ (Finset.Ioc (b / 3) b).filter Nat.Prime, p) *
          (∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p) : ℕ) : ℝ) :=
      (Real.log_lt_log_iff hLpos hUPpos).mp hlog_lt
    exact_mod_cast hltR

private lemma prime_dvd_prod_iff {p : ℕ} (hp : p.Prime) :
    ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨q, hqs, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩

private lemma prod_primes_dvd (d : ℕ) :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ d) → (∏ p ∈ s, p) ∣ d := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert p s hp ih =>
    intro hall
    have hpp : p.Prime := (hall p (Finset.mem_insert_self p s)).1
    have hpd : p ∣ d := (hall p (Finset.mem_insert_self p s)).2
    have hsd : (∏ q ∈ s, q) ∣ d := ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hp]
    rcases hsd with ⟨k, hk⟩
    have hp_not_s : ¬ p ∣ ∏ q ∈ s, q := by
      intro hd
      rcases prime_dvd_prod_iff hpp s hd with ⟨q, hqs, hpq⟩
      have hqp : q.Prime := (hall q (Finset.mem_insert_of_mem hqs)).1
      rcases hqp.eq_one_or_self_of_dvd p hpq with h1 | h2
      · exact hpp.ne_one h1
      · subst h2; exact hp hqs
    rw [hk] at hpd
    rcases hpp.dvd_mul.mp hpd with h1 | h2
    · exact False.elim (hp_not_s h1)
    · rcases h2 with ⟨m, hm⟩
      exact ⟨m, by rw [hk, hm]; ring⟩

private lemma dvd_sub_of_dvd {p a b : ℕ} (hle : b ≤ a) (ha : p ∣ a) (hb : p ∣ b) : p ∣ a - b := by
  rcases ha with ⟨q1, hq1⟩
  rcases hb with ⟨q2, hq2⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.zero_mul] at hq1 hq2; subst hq1; subst hq2; exact dvd_zero 0
  · have hq : q2 ≤ q1 := by nlinarith
    refine ⟨q1 - q2, ?_⟩
    have hsum : (q1 - q2) + q2 = q1 := by omega
    have hmul : p * (q1 - q2) + p * q2 = p * q1 := by rw [← Nat.mul_add, hsum]
    omega

private lemma dvd_finset_sum {α : Type*} {p : ℕ} {s : Finset α} {f : α → ℕ}
    (h : ∀ x ∈ s, p ∣ f x) : p ∣ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dvd_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma sum_pnat_Icc_eq (a b : ℕ+) :
    (∑ j ∈ Set.Icc a b, (j⁻¹ : ℚ)) = ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹) := by
  rw [Set.toFinset_Icc, ← PNat.map_subtype_embedding_Icc, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma not_sq_dvd_lcmUpto {b p : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hsq : b < p ^ 2) :
    ¬ p ^ 2 ∣ Chebyshev.lcmUpto b := by
  intro hd
  have hle := (hp.pow_dvd_iff_le_factorization (Chebyshev.lcmUpto_ne_zero b)).mp hd
  rw [Chebyshev.factorization_lcmUpto b hp] at hle
  have hpow : p ^ 2 ≤ p ^ Nat.log p b := Nat.pow_le_pow_right hp.pos hle
  have hlog : p ^ Nat.log p b ≤ b := Nat.pow_log_le_self p (by omega)
  omega

private lemma prime_dvd_div_of_not_dvd {L j p : ℕ} (hp : p.Prime)
    (hL : p ∣ L) (hjL : j ∣ L) (hnd : ¬ p ∣ j) : p ∣ L / j := by
  have heq : j * (L / j) = L := Nat.mul_div_cancel' hjL
  rw [← heq] at hL
  exact (hp.dvd_mul.mp hL).resolve_left hnd

private lemma modEq_pred_mul_of_dvd_add {P v A : ℕ} (hP : 1 ≤ P) (hdvd : P ∣ v + A) :
    Nat.ModEq P v ((P - 1) * A) := by
  rw [Nat.modEq_iff_dvd]
  rcases hdvd with ⟨k, hk⟩
  refine ⟨(A : ℤ) - (k : ℤ), ?_⟩
  have hPA : (P - 1) * A + A = P * A := by
    have : (P - 1) + 1 = P := by omega
    calc (P - 1) * A + A = ((P - 1) + 1) * A := by ring
      _ = P * A := by rw [this]
  have hPAz : (((P - 1) * A : ℕ) : ℤ) + (A : ℤ) = (P : ℤ) * (A : ℤ) := by exact_mod_cast hPA
  have hkz : (v : ℤ) + (A : ℤ) = (P : ℤ) * (k : ℤ) := by exact_mod_cast hk
  linarith

end OMA.Erdos288R3H1

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3.H1 := by
  classical
  obtain ⟨Bnat, hB40, hBprop⟩ := OMA.Erdos288R3H1.exists_large_analytic_bounds
  refine ⟨⟨Bnat, by omega⟩, fun a b d n hab heq => ?_⟩
  dsimp only
  set L : ℕ := (Finset.Icc 1 (b : ℕ)).lcm id
  set P : ℕ := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime, p
  set U : ℕ := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 3) (b : ℕ)).filter Nat.Prime, p
  set A : ℕ := ∑ j ∈ Finset.Icc 1 (b : ℕ), L / j
  have hL_def : L = Chebyshev.lcmUpto (b : ℕ) := rfl
  have hL_pos : 0 < L := Chebyshev.lcmUpto_pos (b : ℕ)
  have hj_dvd : ∀ j ∈ Finset.Icc 1 (b : ℕ), j ∣ L := fun j hj => Finset.dvd_lcm hj
  rw [OMA.Erdos288R3H1.sum_pnat_Icc_eq] at heq
  set S_ab : ℕ := ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), L / j
  have hS_rat : (L : ℚ) * ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹) = (S_ab : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := a.pos.trans (Finset.mem_Icc.mp hj).1
    have hjb : j ≤ (b : ℕ) := (Finset.mem_Icc.mp hj).2
    have hdv : j ∣ L := hj_dvd j (Finset.mem_Icc.mpr ⟨hj1, hjb⟩)
    have hmul : (j : ℚ) * ((L / j : ℕ) : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdv
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    field_simp [hj0]
    rw [mul_comm]
    exact hmul.symm
  have hclear_q : (S_ab : ℚ) * (d : ℚ) + (L : ℚ) = ((n : ℕ) : ℚ) * (L : ℚ) * (d : ℚ) := by
    have hmul := congrArg (fun x : ℚ => (L : ℚ) * x * (d : ℚ)) heq
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast d.pos.ne'
    have h1 : (L : ℚ) * ((∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹)) + ((d : ℚ)⁻¹)) * (d : ℚ) =
        (S_ab : ℚ) * (d : ℚ) + (L : ℚ) := by
      calc (L : ℚ) * ((∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹)) + ((d : ℚ)⁻¹)) * (d : ℚ)
          = ((L : ℚ) * ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹)) * (d : ℚ) +
              (L : ℚ) * ((d : ℚ)⁻¹ * (d : ℚ)) := by ring
        _ = (S_ab : ℚ) * (d : ℚ) + (L : ℚ) := by rw [hS_rat, inv_mul_cancel₀ hd0, mul_one]
    have h2 : (L : ℚ) * ((n : ℕ) : ℚ) * (d : ℚ) = ((n : ℕ) : ℚ) * (L : ℚ) * (d : ℚ) := by ring
    linarith
  have hclear_n : S_ab * (d : ℕ) + L = (n : ℕ) * L * (d : ℕ) := by exact_mod_cast hclear_q
  have hd_dvd_L : (d : ℕ) ∣ L := by
    have hle : S_ab * (d : ℕ) ≤ (n : ℕ) * L * (d : ℕ) := by omega
    have hle2 : S_ab ≤ (n : ℕ) * L := by
      have hdpos : 0 < (d : ℕ) := d.pos
      nlinarith
    refine ⟨(n : ℕ) * L - S_ab, ?_⟩
    have hmul : (d : ℕ) * ((n : ℕ) * L - S_ab) + S_ab * (d : ℕ) = (n : ℕ) * L * (d : ℕ) := by
      have : ((n : ℕ) * L - S_ab) + S_ab = (n : ℕ) * L := by omega
      calc (d : ℕ) * ((n : ℕ) * L - S_ab) + S_ab * (d : ℕ)
          = (((n : ℕ) * L - S_ab) + S_ab) * (d : ℕ) := by ring
        _ = (n : ℕ) * L * (d : ℕ) := by rw [this]
    omega
  set v : ℕ := L / (d : ℕ)
  have hL_eq : L = v * (d : ℕ) := (Nat.div_mul_cancel hd_dvd_L).symm
  have hv_pos : 0 < v := by
    by_contra hv0
    have : v = 0 := by omega
    rw [this, Nat.zero_mul] at hL_eq
    omega
  have hbal : S_ab + v = (n : ℕ) * L := by
    have hmul : (S_ab + v) * (d : ℕ) = ((n : ℕ) * L) * (d : ℕ) := by
      calc (S_ab + v) * (d : ℕ) = S_ab * (d : ℕ) + v * (d : ℕ) := by ring
        _ = S_ab * (d : ℕ) + L := by rw [← hL_eq]
        _ = (n : ℕ) * L * (d : ℕ) := hclear_n
    exact Nat.mul_right_cancel d.pos hmul
  refine ⟨v, hv_pos, hL_eq, fun hBb => ?_⟩
  have hb_ge : Bnat ≤ (b : ℕ) := hBb
  have hb40 : 40 ≤ (b : ℕ) := hB40.trans hb_ge
  obtain ⟨⟨p34, hp34_pr, hp34_lo, hp34_hi⟩, hL_lt_UP⟩ := hBprop (b : ℕ) hb_ge
  have ha_le_half : (a : ℕ) ≤ (b : ℕ) / 2 := by
    by_contra hgt_half
    have ha_gt : (b : ℕ) / 2 + 1 ≤ (a : ℕ) := by omega
    have hsum_pos : (0 : ℚ) < ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹) := by
      have ha_mem : (a : ℕ) ∈ Finset.Icc (a : ℕ) (b : ℕ) := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
      have hterm : (0 : ℚ) < ((a : ℕ) : ℚ)⁻¹ := by
        have : (0 : ℚ) < ((a : ℕ) : ℚ) := by exact_mod_cast a.pos
        positivity
      have hle : ((a : ℕ) : ℚ)⁻¹ ≤ ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹) := by
        rw [← Finset.sum_erase_add _ _ ha_mem]
        have hnn : (0 : ℚ) ≤ ∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase (a : ℕ), ((j : ℚ)⁻¹) :=
          Finset.sum_nonneg fun j _ => by positivity
        linarith
      linarith
    have hsum_lt : ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹) < 9 / 10 := by
      have hsub : Finset.Icc (a : ℕ) (b : ℕ) ⊆ Finset.Icc ((b : ℕ) / 2 + 1) (b : ℕ) := by
        intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have hsplit : Finset.Icc ((b : ℕ) / 2 + 1) (b : ℕ) =
          Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4) ∪ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4))
          (Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      have hle1 : ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹) ≤
          (∑ j ∈ Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4), ((j : ℚ)⁻¹)) +
          (∑ j ∈ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ), ((j : ℚ)⁻¹)) := by
        rw [← Finset.sum_union hdisj, ← hsplit]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hb_q : (40 : ℚ) ≤ ((b : ℕ) : ℚ) := by exact_mod_cast hb40
      have hpart1 : ∑ j ∈ Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4), ((j : ℚ)⁻¹) ≤
          (((b : ℕ) : ℚ) / 4 + 1) / (((b : ℕ) : ℚ) / 2) := by
        have hterm : ∀ j ∈ Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4),
            ((j : ℚ)⁻¹) ≤ ((((b : ℕ) : ℚ) / 2)⁻¹) := by
          intro j hj
          have hj_ge : ((b : ℕ) : ℚ) / 2 ≤ (j : ℚ) := by
            have h1 : (b : ℕ) / 2 + 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have h2 : (b : ℕ) ≤ 2 * j := by omega
            have h3 : ((b : ℕ) : ℚ) ≤ 2 * (j : ℚ) := by exact_mod_cast h2
            linarith
          rw [inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by linarith) hj_ge
        have hcard : ((Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4)).card : ℚ) ≤
            ((b : ℕ) : ℚ) / 4 + 1 := by
          rw [Nat.card_Icc]
          have h1 : 4 * (3 * (b : ℕ) / 4 + 1 - ((b : ℕ) / 2 + 1)) ≤ (b : ℕ) + 4 := by omega
          have h2 : (4 : ℚ) * ((3 * (b : ℕ) / 4 + 1 - ((b : ℕ) / 2 + 1) : ℕ) : ℚ) ≤ ((b : ℕ) : ℚ) + 4 := by
            exact_mod_cast h1
          linarith
        calc ∑ j ∈ Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4), ((j : ℚ)⁻¹)
            ≤ ∑ _j ∈ Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4), ((((b : ℕ) : ℚ) / 2)⁻¹) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.Icc ((b : ℕ) / 2 + 1) (3 * (b : ℕ) / 4)).card : ℚ) * ((((b : ℕ) : ℚ) / 2)⁻¹) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((b : ℕ) : ℚ) / 4 + 1) * ((((b : ℕ) : ℚ) / 2)⁻¹) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (((b : ℕ) : ℚ) / 4 + 1) / (((b : ℕ) : ℚ) / 2) := by rw [div_eq_mul_inv]
      have hpart2 : ∑ j ∈ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ), ((j : ℚ)⁻¹) ≤
          (((b : ℕ) : ℚ) / 4 + 1) / (3 * ((b : ℕ) : ℚ) / 4) := by
        have hterm : ∀ j ∈ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ),
            ((j : ℚ)⁻¹) ≤ ((3 * ((b : ℕ) : ℚ) / 4)⁻¹) := by
          intro j hj
          have hj_ge : 3 * ((b : ℕ) : ℚ) / 4 ≤ (j : ℚ) := by
            have h1 : 3 * (b : ℕ) / 4 < j := (Finset.mem_Ioc.mp hj).1
            have h2 : 3 * (b : ℕ) ≤ 4 * j := by omega
            have h3 : 3 * ((b : ℕ) : ℚ) ≤ 4 * (j : ℚ) := by exact_mod_cast h2
            linarith
          rw [inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by linarith) hj_ge
        have hcard : ((Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ)).card : ℚ) ≤
            ((b : ℕ) : ℚ) / 4 + 1 := by
          rw [Nat.card_Ioc]
          have h1 : 4 * ((b : ℕ) - 3 * (b : ℕ) / 4) ≤ (b : ℕ) + 4 := by omega
          have h2 : (4 : ℚ) * (((b : ℕ) - 3 * (b : ℕ) / 4 : ℕ) : ℚ) ≤ ((b : ℕ) : ℚ) + 4 := by
            exact_mod_cast h1
          linarith
        calc ∑ j ∈ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ), ((j : ℚ)⁻¹)
            ≤ ∑ _j ∈ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ), ((3 * ((b : ℕ) : ℚ) / 4)⁻¹) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ)).card : ℚ) * ((3 * ((b : ℕ) : ℚ) / 4)⁻¹) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((b : ℕ) : ℚ) / 4 + 1) * ((3 * ((b : ℕ) : ℚ) / 4)⁻¹) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (((b : ℕ) : ℚ) / 4 + 1) / (3 * ((b : ℕ) : ℚ) / 4) := by rw [div_eq_mul_inv]
      have hnum : (((b : ℕ) : ℚ) / 4 + 1) / (((b : ℕ) : ℚ) / 2) +
          (((b : ℕ) : ℚ) / 4 + 1) / (3 * ((b : ℕ) : ℚ) / 4) < 9 / 10 := by
        have hb0 : ((b : ℕ) : ℚ) ≠ 0 := by linarith
        have hsimp : (((b : ℕ) : ℚ) / 4 + 1) / (((b : ℕ) : ℚ) / 2) +
            (((b : ℕ) : ℚ) / 4 + 1) / (3 * ((b : ℕ) : ℚ) / 4) =
            (5 * ((b : ℕ) : ℚ) + 20) / (6 * ((b : ℕ) : ℚ)) := by
          field_simp [hb0]
          ring
        rw [hsimp, div_lt_iff₀ (by linarith)]
        linarith
      linarith
    have hd_inv_le : ((d : ℚ)⁻¹) ≤ 1 := by
      have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast d.pos
      rw [inv_eq_one_div]
      exact (div_le_one (by linarith)).mpr hd1
    have hnq : (n : ℚ) = ((n : ℕ) : ℚ) := rfl
    have hdq : ((d : ℚ)⁻¹) = (((d : ℕ) : ℚ)⁻¹) := rfl
    have hn_eq1 : (n : ℕ) = 1 := by
      have hn_lt : ((n : ℕ) : ℚ) < 2 := by rw [← hnq]; linarith
      have hn_lt2 : (n : ℕ) < 2 := by exact_mod_cast hn_lt
      have := n.pos
      omega
    have hnq1 : (n : ℚ) = 1 := by rw [hnq, hn_eq1]; norm_num
    have hd_ge2 : 2 ≤ (d : ℕ) := by
      by_contra hd1
      have hdeq : (d : ℕ) = 1 := by have := d.pos; omega
      have hdq1 : ((d : ℚ)⁻¹) = 1 := by rw [hdq, hdeq]; norm_num
      linarith
    have hd_le9 : (d : ℕ) ≤ 9 := by
      have hd_inv_gt : (1 / 10 : ℚ) < (((d : ℕ) : ℚ)⁻¹) := by
        rw [← hdq]; linarith
      have hd0 : (0 : ℚ) < ((d : ℕ) : ℚ) := by exact_mod_cast d.pos
      have h1 : ((d : ℕ) : ℚ) < 10 := by
        have := mul_lt_mul_of_pos_left hd_inv_gt hd0
        rw [mul_inv_cancel₀ hd0.ne'] at this
        linarith
      have h2 : (d : ℕ) < 10 := by exact_mod_cast h1
      omega
    have hsum_ge_half : (1 / 2 : ℚ) ≤ ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹) := by
      have hd_inv : (((d : ℕ) : ℚ)⁻¹) ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd_ge2)
      rw [← hdq] at hd_inv
      linarith
    have ha_le_34 : (a : ℕ) ≤ 3 * (b : ℕ) / 4 := by
      by_contra ha_gt34
      have hsub : Finset.Icc (a : ℕ) (b : ℕ) ⊆ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ) := by
        intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact Finset.mem_Ioc.mpr ⟨by omega, h2⟩
      have hb_q : (40 : ℚ) ≤ ((b : ℕ) : ℚ) := by exact_mod_cast hb40
      have hterm : ∀ j ∈ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ),
          ((j : ℚ)⁻¹) ≤ ((3 * ((b : ℕ) : ℚ) / 4)⁻¹) := by
        intro j hj
        have h1 : 3 * (b : ℕ) / 4 < j := (Finset.mem_Ioc.mp hj).1
        have h2 : 3 * (b : ℕ) ≤ 4 * j := by omega
        have h3 : 3 * ((b : ℕ) : ℚ) / 4 ≤ (j : ℚ) := by
          have : 3 * ((b : ℕ) : ℚ) ≤ 4 * (j : ℚ) := by exact_mod_cast h2
          linarith
        rw [inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) h3
      have hcard : ((Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ)).card : ℚ) ≤
          ((b : ℕ) : ℚ) / 4 + 1 := by
        rw [Nat.card_Ioc]
        have h1 : 4 * ((b : ℕ) - 3 * (b : ℕ) / 4) ≤ (b : ℕ) + 4 := by omega
        have h2 : (4 : ℚ) * (((b : ℕ) - 3 * (b : ℕ) / 4 : ℕ) : ℚ) ≤ ((b : ℕ) : ℚ) + 4 := by
          exact_mod_cast h1
        linarith
      have hlt_half : ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹) < 1 / 2 := by
        calc ∑ j ∈ Finset.Icc (a : ℕ) (b : ℕ), ((j : ℚ)⁻¹)
            ≤ ∑ j ∈ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ), ((j : ℚ)⁻¹) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ ∑ _j ∈ Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ), ((3 * ((b : ℕ) : ℚ) / 4)⁻¹) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.Ioc (3 * (b : ℕ) / 4) (b : ℕ)).card : ℚ) * ((3 * ((b : ℕ) : ℚ) / 4)⁻¹) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((b : ℕ) : ℚ) / 4 + 1) * ((3 * ((b : ℕ) : ℚ) / 4)⁻¹) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (((b : ℕ) : ℚ) / 4 + 1) / (3 * ((b : ℕ) : ℚ) / 4) := by rw [div_eq_mul_inv]
          _ < 1 / 2 := by
              rw [div_lt_iff₀ (by linarith)]
              linarith
      linarith
    have hp34_mem : p34 ∈ Finset.Icc (a : ℕ) (b : ℕ) := Finset.mem_Icc.mpr ⟨by omega, hp34_hi⟩
    have hp34_dvd_L : p34 ∣ L := hj_dvd p34 (Finset.mem_Icc.mpr ⟨by omega, hp34_hi⟩)
    have hp34_sq : (b : ℕ) < p34 ^ 2 := by nlinarith
    have hp34_nsq : ¬ p34 ^ 2 ∣ L := OMA.Erdos288R3H1.not_sq_dvd_lcmUpto hp34_pr (by omega) hp34_sq
    have hp34_ndvd_d : ¬ p34 ∣ (d : ℕ) := by
      intro hd
      have := Nat.le_of_dvd d.pos hd
      omega
    have hp34_dvd_v : p34 ∣ v := by
      rw [hL_eq] at hp34_dvd_L
      exact (hp34_pr.dvd_mul.mp hp34_dvd_L).resolve_right hp34_ndvd_d
    have hrest_dvd : p34 ∣ ∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase p34, L / j := by
      refine OMA.Erdos288R3H1.dvd_finset_sum fun j hj => ?_
      have hj_ne : j ≠ p34 := (Finset.mem_erase.mp hj).1
      have hj_Icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
      have hj_ndvd : ¬ p34 ∣ j := by
        rintro ⟨k, rfl⟩
        rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
        · omega
        · exact hj_ne (by ring)
        · have : 2 * p34 ≤ p34 * k := by nlinarith
          omega
      exact OMA.Erdos288R3H1.prime_dvd_div_of_not_dvd hp34_pr hp34_dvd_L
        (hj_dvd j (Finset.mem_Icc.mpr ⟨a.pos.trans hj_Icc.1, hj_Icc.2⟩)) hj_ndvd
    have hS_split : (∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase p34, L / j) + L / p34 = S_ab :=
      Finset.sum_erase_add _ _ hp34_mem
    have hp34_dvd_Lp : p34 ∣ L / p34 := by
      have htot : p34 ∣ (n : ℕ) * L := hp34_dvd_L.mul_left (n : ℕ)
      have hsub : p34 ∣ (∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase p34, L / j) + v :=
        dvd_add hrest_dvd hp34_dvd_v
      have heq' : L / p34 = (n : ℕ) * L - ((∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase p34, L / j) + v) := by
        omega
      rw [heq']
      exact OMA.Erdos288R3H1.dvd_sub_of_dvd (by omega) htot hsub
    have hsq_dvd : p34 ^ 2 ∣ L := by
      rcases hp34_dvd_Lp with ⟨q, hq⟩
      have heq' := Nat.mul_div_cancel' hp34_dvd_L
      rw [hq] at heq'
      exact ⟨q, by rw [← heq']; ring⟩
    exact hp34_nsq hsq_dvd
  have hU_dvd_d : U ∣ (d : ℕ) := by
    refine OMA.Erdos288R3H1.prod_primes_dvd (d : ℕ) _ fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hp_lo, hp_hi⟩
    refine ⟨hp_pr, ?_⟩
    by_contra hp_ndvd_d
    have hp_dvd_L : p ∣ L := hj_dvd p (Finset.mem_Icc.mpr ⟨by omega, hp_hi⟩)
    have hp_sq : (b : ℕ) < p ^ 2 := by nlinarith
    have hp_nsq : ¬ p ^ 2 ∣ L := OMA.Erdos288R3H1.not_sq_dvd_lcmUpto hp_pr (by omega) hp_sq
    have hp_dvd_v : p ∣ v := by
      rw [hL_eq] at hp_dvd_L
      exact (hp_pr.dvd_mul.mp hp_dvd_L).resolve_right hp_ndvd_d
    have htot : p ∣ (n : ℕ) * L := hp_dvd_L.mul_left (n : ℕ)
    have hp_ndvd_Lp : ¬ p ∣ L / p := by
      rintro ⟨q, hq⟩
      have heq' := Nat.mul_div_cancel' hp_dvd_L
      rw [hq] at heq'
      exact hp_nsq ⟨q, by rw [← heq']; ring⟩
    have hother_dvd : ∀ j ∈ Finset.Icc (a : ℕ) (b : ℕ), j ≠ p → j ≠ 2 * p → p ∣ L / j := by
      intro j hj hjp hj2p
      have hj_Icc := Finset.mem_Icc.mp hj
      have hj_ndvd : ¬ p ∣ j := by
        rintro ⟨k, rfl⟩
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
        · omega
        · exact hjp (by ring)
        · exact hj2p (by ring)
        · have : 3 * p ≤ p * k := by nlinarith
          omega
      exact OMA.Erdos288R3H1.prime_dvd_div_of_not_dvd hp_pr hp_dvd_L
        (hj_dvd j (Finset.mem_Icc.mpr ⟨a.pos.trans hj_Icc.1, hj_Icc.2⟩)) hj_ndvd
    by_cases hp_in : p ∈ Finset.Icc (a : ℕ) (b : ℕ)
    · by_cases h2p_in : 2 * p ∈ Finset.Icc (a : ℕ) (b : ℕ)
      · have h2p_ne : 2 * p ≠ p := by omega
        have h2p_in' : 2 * p ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase p :=
          Finset.mem_erase.mpr ⟨h2p_ne, h2p_in⟩
        have hS1 := Finset.sum_erase_add (Finset.Icc (a : ℕ) (b : ℕ)) (fun j => L / j) hp_in
        have hS2 := Finset.sum_erase_add ((Finset.Icc (a : ℕ) (b : ℕ)).erase p) (fun j => L / j) h2p_in'
        set Rsum := ∑ j ∈ ((Finset.Icc (a : ℕ) (b : ℕ)).erase p).erase (2 * p), L / j
        have hR_dvd : p ∣ Rsum := by
          refine OMA.Erdos288R3H1.dvd_finset_sum fun j hj => ?_
          have h1 := Finset.mem_erase.mp hj
          have h2 := Finset.mem_erase.mp h1.2
          exact hother_dvd j h2.2 h2.1 h1.1
        have hpair_dvd : p ∣ L / p + L / (2 * p) := by
          have heq' : L / p + L / (2 * p) = (n : ℕ) * L - (Rsum + v) := by omega
          rw [heq']
          exact OMA.Erdos288R3H1.dvd_sub_of_dvd (by omega) htot (dvd_add hR_dvd hp_dvd_v)
        have h2p_dvd_L : 2 * p ∣ L := hj_dvd (2 * p) (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp h2p_in).2⟩)
        have hLp_eq : L / p = 2 * (L / (2 * p)) := by
          have h1 := Nat.mul_div_cancel' h2p_dvd_L
          have h2 := Nat.mul_div_cancel' hp_dvd_L
          have h3 : p * (L / p) = p * (2 * (L / (2 * p))) := by linarith
          exact Nat.mul_left_cancel hp_pr.pos h3
        have h3_dvd : p ∣ 3 * (L / (2 * p)) := by
          rw [hLp_eq] at hpair_dvd
          simpa [show 2 * (L / (2 * p)) + L / (2 * p) = 3 * (L / (2 * p)) by ring] using hpair_dvd
        have hp_ndvd_3 : ¬ p ∣ 3 := by
          intro h3; have := Nat.le_of_dvd (by decide) h3; omega
        have hp_dvd_L2p : p ∣ L / (2 * p) := (hp_pr.dvd_mul.mp h3_dvd).resolve_left hp_ndvd_3
        rcases hp_dvd_L2p with ⟨q, hq⟩
        have h1 := Nat.mul_div_cancel' h2p_dvd_L
        rw [hq] at h1
        exact hp_nsq ⟨2 * q, by rw [← h1]; ring⟩
      · have hS1 := Finset.sum_erase_add (Finset.Icc (a : ℕ) (b : ℕ)) (fun j => L / j) hp_in
        have hR_dvd : p ∣ ∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase p, L / j := by
          refine OMA.Erdos288R3H1.dvd_finset_sum fun j hj => ?_
          have h1 := Finset.mem_erase.mp hj
          have hne2 : j ≠ 2 * p := fun h => h2p_in (h ▸ h1.2)
          exact hother_dvd j h1.2 h1.1 hne2
        have hLp_dvd : p ∣ L / p := by
          have heq' : L / p = (n : ℕ) * L - ((∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase p, L / j) + v) := by
            omega
          rw [heq']
          exact OMA.Erdos288R3H1.dvd_sub_of_dvd (by omega) htot (dvd_add hR_dvd hp_dvd_v)
        exact hp_ndvd_Lp hLp_dvd
    · have h2p_in : 2 * p ∈ Finset.Icc (a : ℕ) (b : ℕ) := by
        have hp_lt_a : p < (a : ℕ) := by
          by_contra hge; exact hp_in (Finset.mem_Icc.mpr ⟨by omega, hp_hi⟩)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hS1 := Finset.sum_erase_add (Finset.Icc (a : ℕ) (b : ℕ)) (fun j => L / j) h2p_in
      have hR_dvd : p ∣ ∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase (2 * p), L / j := by
        refine OMA.Erdos288R3H1.dvd_finset_sum fun j hj => ?_
        have h1 := Finset.mem_erase.mp hj
        have hne1 : j ≠ p := fun h => hp_in (h ▸ h1.2)
        exact hother_dvd j h1.2 hne1 h1.1
      have hL2p_dvd : p ∣ L / (2 * p) := by
        have heq' : L / (2 * p) =
            (n : ℕ) * L - ((∑ j ∈ (Finset.Icc (a : ℕ) (b : ℕ)).erase (2 * p), L / j) + v) := by
          omega
        rw [heq']
        exact OMA.Erdos288R3H1.dvd_sub_of_dvd (by omega) htot (dvd_add hR_dvd hp_dvd_v)
      have h2p_dvd_L : 2 * p ∣ L := hj_dvd (2 * p) (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp h2p_in).2⟩)
      rcases hL2p_dvd with ⟨q, hq⟩
      have h1 := Nat.mul_div_cancel' h2p_dvd_L
      rw [hq] at h1
      exact hp_nsq ⟨2 * q, by rw [← h1]; ring⟩
  have hUv_le_L : U * v ≤ L := by
    have hU_le_d : U ≤ (d : ℕ) := Nat.le_of_dvd d.pos hU_dvd_d
    calc U * v ≤ (d : ℕ) * v := Nat.mul_le_mul_right v hU_le_d
      _ = L := by rw [hL_eq, Nat.mul_comm]
  have hv_lt_P : v < P := by
    have hU_pos : 0 < U := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    have hmul : U * v < U * P := hUv_le_L.trans_lt hL_lt_UP
    by_contra hge
    have : U * P ≤ U * v := Nat.mul_le_mul_left U (by omega)
    omega
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hP_dvd_L : P ∣ L := by
    refine OMA.Erdos288R3H1.prod_primes_dvd L _ fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hp_lo, hp_hi⟩
    exact ⟨hp_pr, hj_dvd p (Finset.mem_Icc.mpr ⟨by omega, hp_hi⟩)⟩
  have hA_split : A = (∑ j ∈ Finset.Ico 1 (a : ℕ), L / j) + S_ab := by
    have hsp : Finset.Icc 1 (b : ℕ) = Finset.Ico 1 (a : ℕ) ∪ Finset.Icc (a : ℕ) (b : ℕ) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      have := a.pos; omega
    have hdj : Disjoint (Finset.Ico 1 (a : ℕ)) (Finset.Icc (a : ℕ) (b : ℕ)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    dsimp [A, S_ab]
    rw [hsp, Finset.sum_union hdj]
  have hP_dvd_low : P ∣ ∑ j ∈ Finset.Ico 1 (a : ℕ), L / j := by
    refine OMA.Erdos288R3H1.dvd_finset_sum fun j hj => ?_
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hja⟩
    refine OMA.Erdos288R3H1.prod_primes_dvd (L / j) _ fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hp_lo, hp_hi⟩
    refine ⟨hp_pr, ?_⟩
    have hp_ndvd_j : ¬ p ∣ j := by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    exact OMA.Erdos288R3H1.prime_dvd_div_of_not_dvd hp_pr
      (hj_dvd p (Finset.mem_Icc.mpr ⟨by omega, hp_hi⟩))
      (hj_dvd j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)) hp_ndvd_j
  have hP_dvd_vA : P ∣ v + A := by
    have heq' : v + A = (n : ℕ) * L + ∑ j ∈ Finset.Ico 1 (a : ℕ), L / j := by omega
    rw [heq']
    exact dvd_add (hP_dvd_L.mul_left (n : ℕ)) hP_dvd_low
  exact ⟨hv_lt_P, hUv_le_L, OMA.Erdos288R3H1.modEq_pred_mul_of_dvd_add hP_pos hP_dvd_vA⟩
