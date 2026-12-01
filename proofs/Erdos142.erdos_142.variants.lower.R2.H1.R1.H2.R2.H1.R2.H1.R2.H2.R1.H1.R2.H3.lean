import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1_H1_R2

namespace OMA.Erdos142_U3_Energy_Proof
open Finset
open scoped Classical

private noncomputable def eChar (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))

private lemma exp_nat_two_pi_I (q : ℕ) :
    Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Complex.exp_add, ih, one_mul]
    exact Complex.exp_two_pi_mul_I

private lemma eChar_zero (p : ℕ) : eChar p 0 = 1 := by
  simp [eChar]

private lemma eChar_norm (p : ℕ) (t : ZMod p) : ‖eChar p t‖ = 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (t.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [eChar, harg, Complex.norm_exp_ofReal_mul_I]

private lemma eChar_add (p : ℕ) [NeZero p] (a b : ZMod p) :
    eChar p (a + b) = eChar p a * eChar p b := by
  let q : ℕ := (a.val + b.val) / p
  have hnat : p * q + (a + b).val = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.div_add_mod (a.val + b.val) p
  have hC : (p : ℂ) * (q : ℂ) + (((a + b).val : ℕ) : ℂ) =
      ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hnat
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
      (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * (((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ)) / (p : ℂ) := by
          ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            ((p : ℂ) * (q : ℂ) + (((a + b).val : ℕ) : ℂ)) / (p : ℂ) := by
          rw [← hC]
      _ = 2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          field_simp [hp]
          ring
  rw [eChar, eChar, eChar, ← Complex.exp_add, harg, Complex.exp_add, exp_nat_two_pi_I, mul_one]

private lemma eChar_conj (p : ℕ) [NeZero p] (a : ZMod p) :
    starRingEnd ℂ (eChar p a) = eChar p (-a) := by
  have hmul1 : eChar p a * eChar p (-a) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have hmul2 : eChar p a * starRingEnd ℂ (eChar p a) = 1 := by
    rw [Complex.mul_conj', eChar_norm]
    norm_num
  have hne : eChar p a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul1
    exact zero_ne_one hmul1
  exact mul_left_cancel₀ hne (hmul2.trans hmul1.symm)

private lemma eChar_ne_one (p : ℕ) [NeZero p] {z : ZMod p} (hz : z ≠ 0) :
    eChar p z ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((z.val : ℕ) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (p : ℂ)) := by
    have hdiv : 2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℕ) : ℂ) =
        ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (p : ℂ) := by
      have := congrArg (· * (p : ℂ)) hn
      rwa [div_mul_cancel₀ _ hp] at this
    calc (2 * (Real.pi : ℂ) * Complex.I) * ((z.val : ℕ) : ℂ)
        = ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (p : ℂ) := hdiv
      _ = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (p : ℂ)) := by ring
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hC : ((z.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := mul_left_cancel₀ h2piI hmul
  have hZ : (z.val : ℤ) = n * (p : ℤ) := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    exact hC
  have hz_pos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hz ((ZMod.val_eq_zero z).mp h0))
  have hz_lt : z.val < p := ZMod.val_lt z
  have hz_posZ : (0 : ℤ) < (z.val : ℤ) := by exact_mod_cast hz_pos
  have hz_ltZ : (z.val : ℤ) < (p : ℤ) := by exact_mod_cast hz_lt
  by_cases hn0 : n ≤ 0
  · nlinarith
  · have hn1 : 1 ≤ n := by omega
    nlinarith

private lemma sum_eChar_mul (p : ℕ) [NeZero p] (z : ZMod p) :
    ∑ y : ZMod p, eChar p (y * z) = if z = 0 then (p : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [eChar_zero, ZMod.card]
  · rw [if_neg hz]
    let S : ℂ := ∑ y : ZMod p, eChar p (y * z)
    have hshift : eChar p z * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have h1 : ∑ y : ZMod p, eChar p z * eChar p (y * z) =
          ∑ y : ZMod p, eChar p ((y + 1) * z) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← eChar_add]
        congr 1
        ring
      rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun y => eChar p (y * z))
    have h0 : (eChar p z - 1) * S = 0 := by
      calc (eChar p z - 1) * S = eChar p z * S - S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (eChar_ne_one p hz))

private lemma norm_sq_fourier (p : ℕ) [NeZero p] (u : ZMod p → ℝ) (r : ZMod p) :
    ((‖∑ x : ZMod p, (u x : ℂ) * eChar p (x * r)‖ ^ 2 : ℝ) : ℂ) =
    ∑ x : ZMod p, ∑ y : ZMod p, ((u x * u y : ℝ) : ℂ) * eChar p ((x - y) * r) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, eChar_conj]
  calc (u x : ℂ) * eChar p (x * r) * ((u y : ℂ) * eChar p (-(y * r)))
      = ((u x : ℂ) * (u y : ℂ)) * (eChar p (x * r) * eChar p (-(y * r))) := by ring
    _ = ((u x * u y : ℝ) : ℂ) * eChar p ((x - y) * r) := by
        rw [Complex.ofReal_mul, ← eChar_add]
        congr 2
        ring

private lemma parseval (p : ℕ) [NeZero p] (u : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (u x : ℂ) * eChar p (x * r)‖ ^ 2 =
    (p : ℝ) * ∑ x : ZMod p, (u x) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [norm_sq_fourier]
  rw [Finset.sum_comm]
  have hswap :
      ∑ x : ZMod p, ∑ r : ZMod p, ∑ y : ZMod p,
        ((u x * u y : ℝ) : ℂ) * eChar p ((x - y) * r) =
      ∑ x : ZMod p, ∑ y : ZMod p,
        ((u x * u y : ℝ) : ℂ) * ∑ r : ZMod p, eChar p (r * (x - y)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    ring
  rw [hswap]
  simp_rw [sum_eChar_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∀ y : ZMod p,
      ((u x * u y : ℝ) : ℂ) * (if x - y = 0 then (p : ℂ) else 0) =
      if y = x then (p : ℂ) * ((u x ^ 2 : ℝ) : ℂ) else 0 := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      simp [sq, mul_comm]
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      simp [hyx, hne]
  simp_rw [hterm]
  simp

private lemma u2_fourier_fourth (p : ℕ) [NeZero p] (u : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (u x : ℂ) * eChar p (x * r)‖ ^ 4 =
    (p : ℝ) * ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      u x * u (x + h₂) * u (x + h₃) * u (x + h₂ + h₃) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [Complex.ofReal_sum]
  have hpow4 : ∀ r : ZMod p,
      ((‖∑ x : ZMod p, (u x : ℂ) * eChar p (x * r)‖ ^ 4 : ℝ) : ℂ) =
      ∑ x : ZMod p, ∑ y : ZMod p, ∑ w : ZMod p, ∑ z : ZMod p,
        ((u x * u y * u z * u w : ℝ) : ℂ) * eChar p (r * (x - y + z - w)) := by
    intro r
    have h4 : (‖∑ x : ZMod p, (u x : ℂ) * eChar p (x * r)‖ ^ 4 : ℝ) =
        (‖∑ x : ZMod p, (u x : ℂ) * eChar p (x * r)‖ ^ 2) *
        (‖∑ x : ZMod p, (u x : ℂ) * eChar p (x * r)‖ ^ 2) := by ring
    rw [h4, Complex.ofReal_mul, norm_sq_fourier, norm_sq_fourier, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc ((u x * u y : ℝ) : ℂ) * eChar p ((x - y) * r) *
          (((u z * u w : ℝ) : ℂ) * eChar p ((z - w) * r))
        = (((u x * u y : ℝ) : ℂ) * ((u z * u w : ℝ) : ℂ)) *
          (eChar p ((x - y) * r) * eChar p ((z - w) * r)) := by ring
      _ = ((u x * u y * u z * u w : ℝ) : ℂ) * eChar p (r * (x - y + z - w)) := by
          rw [← Complex.ofReal_mul, ← eChar_add]
          have hr1 : u x * u y * (u z * u w) = u x * u y * u z * u w := by ring
          have hr2 : (x - y) * r + (z - w) * r = r * (x - y + z - w) := by ring
          rw [hr1, hr2]
  simp_rw [hpow4]
  rw [Finset.sum_comm]
  have hstep1 :
      ∑ x : ZMod p, ∑ r : ZMod p, ∑ y : ZMod p, ∑ w : ZMod p, ∑ z : ZMod p,
        ((u x * u y * u z * u w : ℝ) : ℂ) * eChar p (r * (x - y + z - w)) =
      ∑ x : ZMod p, ∑ y : ZMod p, ∑ w : ZMod p, ∑ z : ZMod p,
        ((u x * u y * u z * u w : ℝ) : ℂ) * ∑ r : ZMod p, eChar p (r * (x - y + z - w)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
  rw [hstep1]
  simp_rw [sum_eChar_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcollapse :
      ∑ y : ZMod p, ∑ w : ZMod p, ∑ z : ZMod p,
        ((u x * u y * u z * u w : ℝ) : ℂ) * (if x - y + z - w = 0 then (p : ℂ) else 0) =
      (p : ℂ) * ∑ y : ZMod p, ∑ w : ZMod p,
        ((u x * u y * u w * u (y + w - x) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hterm : ∀ z : ZMod p,
        ((u x * u y * u z * u w : ℝ) : ℂ) * (if x - y + z - w = 0 then (p : ℂ) else 0) =
        if z = y + w - x then (p : ℂ) * ((u x * u y * u w * u (y + w - x) : ℝ) : ℂ) else 0 := by
      intro z
      have hiff : x - y + z - w = 0 ↔ z = y + w - x := by
        constructor <;> intro h
        · calc z = (x - y + z - w) + (y + w - x) := by ring
            _ = y + w - x := by rw [h, zero_add]
        · rw [h]; ring
      by_cases hz : z = y + w - x
      · rw [if_pos (hiff.mpr hz), if_pos hz, hz]
        have hord : u x * u y * u (y + w - x) * u w = u x * u y * u w * u (y + w - x) := by ring
        rw [hord, mul_comm]
      · have hne : x - y + z - w ≠ 0 := fun h => hz (hiff.mp h)
        rw [if_neg hne, if_neg hz, mul_zero]
    simp_rw [hterm]
    simp
  rw [hcollapse]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  refine Finset.sum_congr rfl fun h₃ _ => ?_
  have hidx : (x + h₂) + (x + h₃) - x = x + h₂ + h₃ := by ring
  dsimp only [Equiv.addLeft_apply]
  rw [hidx]

private lemma weighted_cs {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (sq_nonneg _)
  have h1 : ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, (a i * b i ^ 2) * a j) -
      2 * (∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j)) +
      (∑ i ∈ s, ∑ j ∈ s, a i * (a j * b j ^ 2)) := by
    have hterm : ∀ i j : ι, a i * a j * (b i - b j) ^ 2 =
        (a i * b i ^ 2) * a j - 2 * ((a i * b i) * (a j * b j)) + a i * (a j * b j ^ 2) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hm : ∑ i ∈ s, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j)) =
        2 * ∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    linarith
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (a i * b i ^ 2) * a j = (∑ i ∈ s, a i * b i ^ 2) * (∑ j ∈ s, a j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, a i * (a j * b j ^ 2) = (∑ i ∈ s, a i) * (∑ j ∈ s, a j * b j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h4 : ∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j) = (∑ i ∈ s, a i * b i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  linarith

private lemma ordinary_cs {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * v j ^ 2) -
      2 * (∑ i ∈ s, ∑ j ∈ s, (u i * v i) * (u j * v j)) +
      (∑ i ∈ s, ∑ j ∈ s, v i ^ 2 * u j ^ 2) := by
    have hterm : ∀ i j : ι, (u i * v j - u j * v i) ^ 2 =
        u i ^ 2 * v j ^ 2 - 2 * ((u i * v i) * (u j * v j)) + v i ^ 2 * u j ^ 2 := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hm : ∑ i ∈ s, ∑ j ∈ s, 2 * ((u i * v i) * (u j * v j)) =
        2 * ∑ i ∈ s, ∑ j ∈ s, (u i * v i) * (u j * v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    linarith
  have h2 : ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * v j ^ 2 = (∑ i ∈ s, u i ^ 2) * (∑ j ∈ s, v j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, v i ^ 2 * u j ^ 2 = (∑ i ∈ s, v i ^ 2) * (∑ j ∈ s, u j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h4 : ∑ i ∈ s, ∑ j ∈ s, (u i * v i) * (u j * v j) = (∑ i ∈ s, u i * v i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  linarith

private lemma energy_fourth_identity (p : ℕ) [NeZero p] (ξ : ZMod p → ZMod p) :
    ∑ q : ZMod p × ZMod p, ‖∑ h : ZMod p, eChar p (h * q.2 - q.1 * ξ h)‖ ^ 4 =
    (p : ℝ) ^ 2 *
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hsq : ∀ (d r : ZMod p),
      ((‖∑ h : ZMod p, eChar p (h * r - d * ξ h)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, eChar p ((h₁ - h₃) * r + d * (ξ h₃ - ξ h₁)) := by
    intro d r
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₃ _ => ?_
    rw [eChar_conj, ← eChar_add]
    congr 1
    ring
  have h4 : ∀ (d r : ZMod p),
      ((‖∑ h : ZMod p, eChar p (h * r - d * ξ h)‖ ^ 4 : ℝ) : ℂ) =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        eChar p (r * (h₁ + h₂ - h₃ - h₄)) *
        eChar p (d * (ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂)) := by
    intro d r
    have hpow : (‖∑ h : ZMod p, eChar p (h * r - d * ξ h)‖ ^ 4 : ℝ) =
        (‖∑ h : ZMod p, eChar p (h * r - d * ξ h)‖ ^ 2) *
        (‖∑ h : ZMod p, eChar p (h * r - d * ξ h)‖ ^ 2) := by ring
    rw [hpow, Complex.ofReal_mul, hsq, hsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    calc (∑ h₃ : ZMod p, eChar p ((h₁ - h₃) * r + d * (ξ h₃ - ξ h₁))) *
          (∑ h₂ : ZMod p, ∑ h₄ : ZMod p, eChar p ((h₂ - h₄) * r + d * (ξ h₄ - ξ h₂)))
        = ∑ h₃ : ZMod p, ∑ h₂ : ZMod p, ∑ h₄ : ZMod p,
            eChar p (r * (h₁ + h₂ - h₃ - h₄)) *
            eChar p (d * (ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun h₃ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₄ _ => ?_
          rw [← eChar_add, ← eChar_add]
          congr 1
          ring
      _ = ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
            eChar p (r * (h₁ + h₂ - h₃ - h₄)) *
            eChar p (d * (ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂)) := Finset.sum_comm
  rw [Fintype.sum_prod_type]
  simp_rw [h4]
  have hmove_r : ∀ d : ZMod p,
      ∑ r : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        eChar p (r * (h₁ + h₂ - h₃ - h₄)) * eChar p (d * (ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂)) =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        (∑ r : ZMod p, eChar p (r * (h₁ + h₂ - h₃ - h₄))) *
        eChar p (d * (ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂)) := by
    intro d
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₄ _ => ?_
    rw [Finset.sum_mul]
  simp_rw [hmove_r, sum_eChar_mul]
  have hmove_d :
      ∑ d : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        (if h₁ + h₂ - h₃ - h₄ = 0 then (p : ℂ) else 0) *
        eChar p (d * (ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂)) =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        (if h₁ + h₂ - h₃ - h₄ = 0 then (p : ℂ) else 0) *
        ∑ d : ZMod p, eChar p (d * (ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₄ _ => ?_
    rw [Finset.mul_sum]
  rw [hmove_d]
  simp_rw [sum_eChar_mul]
  have hcard_eq :
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℂ) =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        if h₁ + h₂ = h₃ + h₄ ∧ ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄ then (1 : ℂ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ => ?_
    split_ifs <;> simp
  rw [hcard_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₃ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₄ _ => ?_
  have hiff1 : h₁ + h₂ - h₃ - h₄ = 0 ↔ h₁ + h₂ = h₃ + h₄ := by
    constructor <;> intro h
    · calc h₁ + h₂ = (h₁ + h₂ - h₃ - h₄) + (h₃ + h₄) := by ring
        _ = h₃ + h₄ := by rw [h, zero_add]
    · calc h₁ + h₂ - h₃ - h₄ = (h₁ + h₂) - (h₃ + h₄) := by ring
        _ = 0 := sub_eq_zero.mpr h
  have hiff2 : ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂ = 0 ↔ ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄ := by
    constructor <;> intro h
    · calc ξ h₁ + ξ h₂ = (ξ h₃ + ξ h₄) - (ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂) := by ring
        _ = ξ h₃ + ξ h₄ := by rw [h, sub_zero]
    · calc ξ h₃ + ξ h₄ - ξ h₁ - ξ h₂ = (ξ h₃ + ξ h₄) - (ξ h₁ + ξ h₂) := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
  by_cases hc1 : h₁ + h₂ = h₃ + h₄ <;> by_cases hc2 : ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄
  · rw [if_pos (hiff1.mpr hc1), if_pos (hiff2.mpr hc2), if_pos ⟨hc1, hc2⟩, mul_one, sq]
  · rw [if_pos (hiff1.mpr hc1), if_neg (fun h => hc2 (hiff2.mp h)),
      if_neg (fun h => hc2 h.2), mul_zero, mul_zero]
  · rw [if_neg (fun h => hc1 (hiff1.mp h)), if_neg (fun h => hc1 h.1), zero_mul, mul_zero]
  · rw [if_neg (fun h => hc1 (hiff1.mp h)), if_neg (fun h => hc1 h.1), zero_mul, mul_zero]

private lemma p_mul_S_identity (p : ℕ) [NeZero p] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    (((p : ℝ) * ∑ h : ZMod p,
      ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
    ∑ q : ZMod p × ZMod p,
      ((‖∑ x : ZMod p, ((f x * f (x + q.1) : ℝ) : ℂ) * eChar p (x * q.2)‖ ^ 2 : ℝ) : ℂ) *
      (∑ h : ZMod p, eChar p (h * q.2 - q.1 * ξ h)) := by
  rw [Fintype.sum_prod_type]
  have hrhs_d : ∀ d : ZMod p,
      ∑ r : ZMod p,
        ((‖∑ x : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * eChar p (x * r)‖ ^ 2 : ℝ) : ℂ) *
        (∑ h : ZMod p, eChar p (h * r - d * ξ h)) =
      (p : ℂ) * ∑ x : ZMod p, ∑ h : ZMod p,
        ((f x * f (x + d) * (f (x + h) * f (x + h + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) := by
    intro d
    simp_rw [norm_sq_fourier p (fun x => f x * f (x + d))]
    have hexp : ∀ r : ZMod p,
        (∑ x : ZMod p, ∑ y : ZMod p,
          ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p ((x - y) * r)) *
        (∑ h : ZMod p, eChar p (h * r - d * ξ h)) =
        ∑ x : ZMod p, ∑ h : ZMod p, ∑ y : ZMod p,
          ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) *
          eChar p (r * (x - y + h)) := by
      intro r
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (∑ y : ZMod p, ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p ((x - y) * r)) *
            (∑ h : ZMod p, eChar p (h * r - d * ξ h))
          = ∑ y : ZMod p, ∑ h : ZMod p,
              ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) *
              eChar p (r * (x - y + h)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            calc ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p ((x - y) * r) *
                  eChar p (h * r - d * ξ h)
                = ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) *
                  (eChar p ((x - y) * r) * eChar p (h * r - d * ξ h)) := by ring
              _ = ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) *
                  (eChar p (-(d * ξ h)) * eChar p (r * (x - y + h))) := by
                  rw [← eChar_add, ← eChar_add]
                  congr 2
                  ring
              _ = ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) *
                  eChar p (r * (x - y + h)) := by ring
        _ = ∑ h : ZMod p, ∑ y : ZMod p,
              ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) *
              eChar p (r * (x - y + h)) := Finset.sum_comm
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hmove :
        ∑ x : ZMod p, ∑ r : ZMod p, ∑ h : ZMod p, ∑ y : ZMod p,
          ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) *
          eChar p (r * (x - y + h)) =
        ∑ x : ZMod p, ∑ h : ZMod p, ∑ y : ZMod p,
          ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) *
          ∑ r : ZMod p, eChar p (r * (x - y + h)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    rw [hmove]
    simp_rw [sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hterm : ∀ y : ZMod p,
        ((f x * f (x + d) * (f y * f (y + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) *
        (if x - y + h = 0 then (p : ℂ) else 0) =
        if y = x + h then
          (p : ℂ) * (((f x * f (x + d) * (f (x + h) * f (x + h + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)))
        else 0 := by
      intro y
      have hiff : x - y + h = 0 ↔ y = x + h := by
        constructor <;> intro hy
        · calc y = (x + h) - (x - y + h) := by ring
            _ = x + h := by rw [hy, sub_zero]
        · rw [hy]; ring
      by_cases hy : y = x + h
      · rw [if_pos (hiff.mpr hy), if_pos hy, hy, mul_comm]
      · rw [if_neg (fun h0 => hy (hiff.mp h0)), if_neg hy, mul_zero]
    simp_rw [hterm]
    simp
  simp_rw [hrhs_d, ← Finset.mul_sum]
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  have hlhs_exp :
      ∑ h : ZMod p,
        ((‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
        ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar p ((x - y) * ξ h) :=
    Finset.sum_congr rfl fun h _ => norm_sq_fourier p (fun x => f x * f (x + h)) (ξ h)
  rw [hlhs_exp]
  calc ∑ h : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
        ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar p ((x - y) * ξ h)
      = ∑ h : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
          ((f x * f (x + d) * (f (x + h) * f (x + h + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp (Equiv.addLeft x)]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [Equiv.addLeft_apply]
        have h1 : x + d + h = x + h + d := by ring
        have h2 : (x - (x + d)) * ξ h = -(d * ξ h) := by ring
        rw [h1, h2]
        congr 2
        ring
    _ = ∑ x : ZMod p, ∑ h : ZMod p, ∑ d : ZMod p,
          ((f x * f (x + d) * (f (x + h) * f (x + h + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) :=
        Finset.sum_comm
    _ = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h : ZMod p,
          ((f x * f (x + d) * (f (x + h) * f (x + h + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ d : ZMod p, ∑ x : ZMod p, ∑ h : ZMod p,
          ((f x * f (x + d) * (f (x + h) * f (x + h + d)) : ℝ) : ℂ) * eChar p (-(d * ξ h)) :=
        Finset.sum_comm

private theorem main_H3 :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1_H1_R2.H3 := by
  intro p _ f hf
  have hp_pos_nat : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hf_sq : ∀ x : ZMod p, f x ^ 2 ≤ 1 := by
    intro x
    have h1 : |f x| ^ 2 ≤ 1 ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (abs_nonneg _) (hf x)
    simpa [sq_abs] using h1
  let G (h r : ZMod p) : ℂ := ∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * r)
  have hex_max : ∀ h : ZMod p, ∃ r₀ : ZMod p, ∀ r : ZMod p, ‖G h r‖ ^ 2 ≤ ‖G h r₀‖ ^ 2 := by
    intro h
    obtain ⟨r₀, _, hr₀⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (ZMod p)) (fun r => ‖G h r‖ ^ 2)
        ⟨0, Finset.mem_univ _⟩
    exact ⟨r₀, fun r => hr₀ r (Finset.mem_univ r)⟩
  let ξ : ZMod p → ZMod p := fun h => (hex_max h).choose
  have hξ_max : ∀ h r : ZMod p, ‖G h r‖ ^ 2 ≤ ‖G h (ξ h)‖ ^ 2 :=
    fun h => (hex_max h).choose_spec
  refine ⟨ξ, ?_, ?_⟩
  · -- Part 1: U^3 sum ≤ p * ∑ h, ‖G h (ξ h)‖ ^ 2
    have hreord :
        (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) =
        ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁)) *
          (f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₂ + h₃) * f (x + h₂ + h₃ + h₁)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => ?_
      have e1 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
      have e2 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      have e3 : x + h₂ + h₃ + h₁ = x + h₁ + h₂ + h₃ := by ring
      rw [e1, e2, e3]
      ring
    rw [hreord, Finset.mul_sum]
    refine Finset.sum_le_sum fun h₁ _ => ?_
    let u : ZMod p → ℝ := fun x => f x * f (x + h₁)
    have hu_sq : ∀ x : ZMod p, u x ^ 2 ≤ 1 := by
      intro x
      dsimp only [u]
      rw [mul_pow]
      have h1 : f x ^ 2 ≤ 1 := hf_sq x
      have h2 : f (x + h₁) ^ 2 ≤ 1 := hf_sq (x + h₁)
      nlinarith [sq_nonneg (f x), sq_nonneg (f (x + h₁))]
    have hu_sum : ∑ x : ZMod p, u x ^ 2 ≤ (p : ℝ) := by
      calc ∑ x : ZMod p, u x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => hu_sq x
        _ = (p : ℝ) := by simp [ZMod.card]
    have h4 : (p : ℝ) * ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        u x * u (x + h₂) * u (x + h₃) * u (x + h₂ + h₃) ≤
        (p : ℝ) * ((p : ℝ) * ‖G h₁ (ξ h₁)‖ ^ 2) := by
      calc (p : ℝ) * ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            u x * u (x + h₂) * u (x + h₃) * u (x + h₂ + h₃)
          = ∑ r : ZMod p, ‖G h₁ r‖ ^ 4 := (u2_fourier_fourth p u).symm
        _ = ∑ r : ZMod p, ‖G h₁ r‖ ^ 2 * ‖G h₁ r‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ∑ r : ZMod p, ‖G h₁ (ξ h₁)‖ ^ 2 * ‖G h₁ r‖ ^ 2 :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_right (hξ_max h₁ r) (sq_nonneg _)
        _ = ‖G h₁ (ξ h₁)‖ ^ 2 * ∑ r : ZMod p, ‖G h₁ r‖ ^ 2 := (Finset.mul_sum ..).symm
        _ = ‖G h₁ (ξ h₁)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, u x ^ 2) := by
            have hpars : ∑ r : ZMod p, ‖G h₁ r‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, u x ^ 2 :=
              parseval p u
            rw [hpars]
        _ ≤ ‖G h₁ (ξ h₁)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu_sum (le_of_lt hp_pos)) (sq_nonneg _)
        _ = (p : ℝ) * ((p : ℝ) * ‖G h₁ (ξ h₁)‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left h4 hp_pos
  · -- Part 2: (∑ h, ‖G h (ξ h)‖ ^ 2) ^ 4 ≤ p ^ 9 * E_add(ξ)
    let S : ℝ := ∑ h : ZMod p, ‖G h (ξ h)‖ ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun h _ => sq_nonneg _
    let A (q : ZMod p × ZMod p) : ℝ := ‖G q.1 q.2‖ ^ 2
    let B (q : ZMod p × ZMod p) : ℝ := ‖∑ h : ZMod p, eChar p (h * q.2 - q.1 * ξ h)‖
    have hA_nonneg : ∀ q : ZMod p × ZMod p, 0 ≤ A q := fun q => sq_nonneg _
    have hB_nonneg : ∀ q : ZMod p × ZMod p, 0 ≤ B q := fun q => norm_nonneg _
    have hAB : (p : ℝ) * S ≤ ∑ q : ZMod p × ZMod p, A q * B q := by
      have hid := p_mul_S_identity p f ξ
      have hnorm_lhs : ‖(((p : ℝ) * S : ℝ) : ℂ)‖ = (p : ℝ) * S := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (le_of_lt hp_pos) hS_nonneg)]
      calc (p : ℝ) * S
          = ‖(((p : ℝ) * S : ℝ) : ℂ)‖ := hnorm_lhs.symm
        _ = ‖∑ q : ZMod p × ZMod p,
              ((‖G q.1 q.2‖ ^ 2 : ℝ) : ℂ) * (∑ h : ZMod p, eChar p (h * q.2 - q.1 * ξ h))‖ := by
            dsimp only [S, G]
            rw [hid]
        _ ≤ ∑ q : ZMod p × ZMod p,
              ‖((‖G q.1 q.2‖ ^ 2 : ℝ) : ℂ) * (∑ h : ZMod p, eChar p (h * q.2 - q.1 * ξ h))‖ :=
            norm_sum_le _ _
        _ = ∑ q : ZMod p × ZMod p, A q * B q := by
            refine Finset.sum_congr rfl fun q _ => ?_
            dsimp only [A, B]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsumA : ∑ q : ZMod p × ZMod p, A q ≤ (p : ℝ) ^ 3 := by
      rw [Fintype.sum_prod_type]
      have hd_le : ∀ d : ZMod p, ∑ r : ZMod p, ‖G d r‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
        intro d
        have hpars : ∑ r : ZMod p, ‖G d r‖ ^ 2 =
            (p : ℝ) * ∑ x : ZMod p, (f x * f (x + d)) ^ 2 :=
          parseval p (fun x => f x * f (x + d))
        rw [hpars]
        have hinner : ∑ x : ZMod p, (f x * f (x + d)) ^ 2 ≤ (p : ℝ) := by
          calc ∑ x : ZMod p, (f x * f (x + d)) ^ 2
              ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
                rw [mul_pow]
                have h1 := hf_sq x
                have h2 := hf_sq (x + d)
                nlinarith [sq_nonneg (f x), sq_nonneg (f (x + d))]
            _ = (p : ℝ) := by simp [ZMod.card]
        calc (p : ℝ) * ∑ x : ZMod p, (f x * f (x + d)) ^ 2
            ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hinner (le_of_lt hp_pos)
          _ = (p : ℝ) ^ 2 := (sq (p : ℝ)).symm
      calc ∑ d : ZMod p, ∑ r : ZMod p, ‖G d r‖ ^ 2
          ≤ ∑ _d : ZMod p, (p : ℝ) ^ 2 := Finset.sum_le_sum fun d _ => hd_le d
        _ = (p : ℝ) ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            ring
    have hA_le : ∀ q : ZMod p × ZMod p, A q ≤ (p : ℝ) ^ 2 := by
      intro q
      have hG_le : ‖G q.1 q.2‖ ≤ (p : ℝ) := by
        calc ‖G q.1 q.2‖
            ≤ ∑ x : ZMod p, ‖((f x * f (x + q.1) : ℝ) : ℂ) * eChar p (x * q.2)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [norm_mul, eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have h1 : |f x| ≤ 1 := hf x
              have h2 : |f (x + q.1)| ≤ 1 := hf (x + q.1)
              nlinarith [abs_nonneg (f x), abs_nonneg (f (x + q.1))]
          _ = (p : ℝ) := by simp [ZMod.card]
      dsimp only [A]
      rw [sq, sq]
      exact mul_self_le_mul_self (norm_nonneg _) hG_le
    have hsumA2 : ∑ q : ZMod p × ZMod p, A q ^ 2 ≤ (p : ℝ) ^ 5 := by
      calc ∑ q : ZMod p × ZMod p, A q ^ 2
          = ∑ q : ZMod p × ZMod p, A q * A q := Finset.sum_congr rfl fun q _ => sq (A q)
        _ ≤ ∑ q : ZMod p × ZMod p, (p : ℝ) ^ 2 * A q :=
            Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hA_le q) (hA_nonneg q)
        _ = (p : ℝ) ^ 2 * ∑ q : ZMod p × ZMod p, A q := (Finset.mul_sum ..).symm
        _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hsumA (sq_nonneg _)
        _ = (p : ℝ) ^ 5 := by ring
    let E : ℝ := ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)
    have hE_nonneg : 0 ≤ E := Nat.cast_nonneg _
    have hsumB4 : ∑ q : ZMod p × ZMod p, B q ^ 4 = (p : ℝ) ^ 2 * E :=
      energy_fourth_identity p ξ
    have hCS1 : (∑ q : ZMod p × ZMod p, A q * B q) ^ 2 ≤
        (∑ q : ZMod p × ZMod p, A q) * (∑ q : ZMod p × ZMod p, A q * B q ^ 2) :=
      weighted_cs Finset.univ A B (fun q _ => hA_nonneg q)
    have hCS2 : (∑ q : ZMod p × ZMod p, A q * B q ^ 2) ^ 2 ≤
        (∑ q : ZMod p × ZMod p, A q ^ 2) * (∑ q : ZMod p × ZMod p, B q ^ 4) := by
      have h := ordinary_cs Finset.univ A (fun q => B q ^ 2)
      have h4 : ∑ q : ZMod p × ZMod p, (B q ^ 2) ^ 2 = ∑ q : ZMod p × ZMod p, B q ^ 4 :=
        Finset.sum_congr rfl fun q _ => by ring
      rwa [h4] at h
    have hpS_nonneg : 0 ≤ (p : ℝ) * S := mul_nonneg (le_of_lt hp_pos) hS_nonneg
    have hsq1 : ((p : ℝ) * S) ^ 2 ≤
        (∑ q : ZMod p × ZMod p, A q) * (∑ q : ZMod p × ZMod p, A q * B q ^ 2) := by
      have hle : ((p : ℝ) * S) ^ 2 ≤ (∑ q : ZMod p × ZMod p, A q * B q) ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self hpS_nonneg hAB
      exact hle.trans hCS1
    have hsumA_nonneg : 0 ≤ ∑ q : ZMod p × ZMod p, A q :=
      Finset.sum_nonneg fun q _ => hA_nonneg q
    have hsumAB2_nonneg : 0 ≤ ∑ q : ZMod p × ZMod p, A q * B q ^ 2 :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hA_nonneg q) (sq_nonneg _)
    have hpow4_1 : ((p : ℝ) * S) ^ 4 ≤
        (∑ q : ZMod p × ZMod p, A q) ^ 2 * (∑ q : ZMod p × ZMod p, A q * B q ^ 2) ^ 2 := by
      have h1 : (((p : ℝ) * S) ^ 2) ^ 2 ≤
          ((∑ q : ZMod p × ZMod p, A q) * (∑ q : ZMod p × ZMod p, A q * B q ^ 2)) ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self (sq_nonneg _) hsq1
      calc ((p : ℝ) * S) ^ 4 = (((p : ℝ) * S) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ q : ZMod p × ZMod p, A q) * (∑ q : ZMod p × ZMod p, A q * B q ^ 2)) ^ 2 := h1
        _ = (∑ q : ZMod p × ZMod p, A q) ^ 2 * (∑ q : ZMod p × ZMod p, A q * B q ^ 2) ^ 2 :=
            mul_pow _ _ 2
    have hsumA_sq : (∑ q : ZMod p × ZMod p, A q) ^ 2 ≤ ((p : ℝ) ^ 3) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hsumA_nonneg hsumA
    have hpow4_2 : ((p : ℝ) * S) ^ 4 ≤ (p : ℝ) ^ 13 * E := by
      calc ((p : ℝ) * S) ^ 4
          ≤ (∑ q : ZMod p × ZMod p, A q) ^ 2 *
              (∑ q : ZMod p × ZMod p, A q * B q ^ 2) ^ 2 := hpow4_1
        _ ≤ (∑ q : ZMod p × ZMod p, A q) ^ 2 *
              ((∑ q : ZMod p × ZMod p, A q ^ 2) * (∑ q : ZMod p × ZMod p, B q ^ 4)) :=
            mul_le_mul_of_nonneg_left hCS2 (sq_nonneg _)
        _ ≤ ((p : ℝ) ^ 3) ^ 2 * ((p : ℝ) ^ 5 * ((p : ℝ) ^ 2 * E)) := by
            rw [hsumB4]
            refine mul_le_mul hsumA_sq
              (mul_le_mul_of_nonneg_right hsumA2 (mul_nonneg (sq_nonneg _) hE_nonneg))
              (mul_nonneg (Finset.sum_nonneg fun q _ => sq_nonneg _)
                (mul_nonneg (sq_nonneg _) hE_nonneg))
              (sq_nonneg _)
        _ = (p : ℝ) ^ 13 * E := by ring
    have hfinal : (p : ℝ) ^ 4 * S ^ 4 ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 9 * E) := by
      have hl : (p : ℝ) ^ 4 * S ^ 4 = ((p : ℝ) * S) ^ 4 := by ring
      have hr : (p : ℝ) ^ 4 * ((p : ℝ) ^ 9 * E) = (p : ℝ) ^ 13 * E := by ring
      linarith
    exact le_of_mul_le_mul_left hfinal (pow_pos hp_pos 4)

end OMA.Erdos142_U3_Energy_Proof

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1_H1_R2.H3 :=
  OMA.Erdos142_U3_Energy_Proof.main_H3
