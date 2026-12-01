import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2_H2_R2
import Mathlib

namespace Erdos142U3VonNeumann

private lemma cs_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i j : ι, (a i * b j - a j * b i) ^ 2 =
        (a i ^ 2 * b j ^ 2 + b i ^ 2 * a j ^ 2) - 2 * ((a i * b i) * (a j * b j)) := by
      intro i j
      ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private lemma sum_sq_expand {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, a i * a j := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private lemma sq_le_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : t ^ 2 ≤ 1 := by
  have h1 : -1 ≤ t ∧ t ≤ 1 := abs_le.mp ht
  nlinarith

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

private lemma sum_const_zmod {p : ℕ} [NeZero p] (c : ℝ) :
    (∑ _x : ZMod p, c) = (p : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

private lemma sum_add_right {p : ℕ} [NeZero p] (c : ZMod p) (F : ZMod p → ℝ) :
    (∑ x : ZMod p, F (x + c)) = ∑ x : ZMod p, F x := by
  refine Finset.sum_bij (fun x _ => x + c) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    exact add_right_cancel h
  · intro b _
    exact ⟨b - c, Finset.mem_univ _, sub_add_cancel b c⟩

private lemma sum_sub_right {p : ℕ} [NeZero p] (c : ZMod p) (F : ZMod p → ℝ) :
    (∑ x : ZMod p, F (x - c)) = ∑ x : ZMod p, F x := by
  have h : (fun x : ZMod p => F (x - c)) = fun x : ZMod p => F (x + (-c)) := by
    funext x
    rw [sub_eq_add_neg]
  rw [h]
  exact sum_add_right (-c) F

private lemma sum_mul_left {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (F : ZMod p → ℝ) :
    (∑ x : ZMod p, F (c * x)) = ∑ x : ZMod p, F x := by
  refine Finset.sum_bij (fun x _ => c * x) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    exact mul_left_cancel₀ hc h
  · intro b _
    refine ⟨c⁻¹ * b, Finset.mem_univ _, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private lemma three_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp (by simpa using h)
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd
  omega

private def Λ {p : ℕ} [NeZero p] (u0 u1 u2 u3 : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ d : ZMod p, u0 x * u1 (x + d) * u2 (x + 2 * d) * u3 (x + 3 * d)

private def U3 {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ h3 : ZMod p,
    f x * f (x + h1) * f (x + h2) * f (x + h1 + h2) *
    f (x + h3) * f (x + h1 + h3) * f (x + h2 + h3) * f (x + h1 + h2 + h3)

private lemma step1 {p : ℕ} [NeZero p] (u0 u1 u2 f : ZMod p → ℝ)
    (hu0 : ∀ x : ZMod p, |u0 x| ≤ 1) :
    let I1 : ℝ :=
      ∑ s1 : ZMod p, ∑ y : ZMod p, (u1 y * u1 (y + s1)) *
        ∑ d : ZMod p, (u2 (y + d) * u2 (y + d + 2 * s1)) *
          (f (y + 2 * d) * f (y + 2 * d + 3 * s1))
    0 ≤ I1 ∧ (Λ u0 u1 u2 f) ^ 2 ≤ (p : ℝ) * I1 := by
  intro I1
  let J1 : ℝ := ∑ x : ZMod p, (∑ d : ZMod p, u1 (x + d) * u2 (x + 2 * d) * f (x + 3 * d)) ^ 2
  have hJ1_nonneg : 0 ≤ J1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ1_eq : J1 = I1 := by
    calc
      J1 = ∑ x : ZMod p, ∑ d : ZMod p, ∑ d' : ZMod p,
            (u1 (x + d) * u2 (x + 2 * d) * f (x + 3 * d)) *
            (u1 (x + d') * u2 (x + 2 * d') * f (x + 3 * d')) := by
        refine Finset.sum_congr rfl fun x _ => sum_sq_expand Finset.univ _
      _ = ∑ x : ZMod p, ∑ d : ZMod p, ∑ s1 : ZMod p,
            (u1 (x + d) * u2 (x + 2 * d) * f (x + 3 * d)) *
            (u1 (x + (s1 + d)) * u2 (x + 2 * (s1 + d)) * f (x + 3 * (s1 + d))) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
        exact (sum_add_right d _).symm
      _ = ∑ d : ZMod p, ∑ x : ZMod p, ∑ s1 : ZMod p,
            (u1 (x + d) * u2 (x + 2 * d) * f (x + 3 * d)) *
            (u1 (x + (s1 + d)) * u2 (x + 2 * (s1 + d)) * f (x + 3 * (s1 + d))) :=
        Finset.sum_comm
      _ = ∑ d : ZMod p, ∑ y : ZMod p, ∑ s1 : ZMod p,
            (u1 y * u2 (y + d) * f (y + 2 * d)) *
            (u1 (y + s1) * u2 (y + d + 2 * s1) * f (y + 2 * d + 3 * s1)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        conv_lhs => rw [← sum_sub_right d]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s1 _ => ?_
        have e1 : y - d + d = y := by ring
        have e2 : y - d + 2 * d = y + d := by ring
        have e3 : y - d + 3 * d = y + 2 * d := by ring
        have e4 : y - d + (s1 + d) = y + s1 := by ring
        have e5 : y - d + 2 * (s1 + d) = y + d + 2 * s1 := by ring
        have e6 : y - d + 3 * (s1 + d) = y + 2 * d + 3 * s1 := by ring
        rw [e1, e2, e3, e4, e5, e6]
      _ = ∑ y : ZMod p, ∑ d : ZMod p, ∑ s1 : ZMod p,
            (u1 y * u2 (y + d) * f (y + 2 * d)) *
            (u1 (y + s1) * u2 (y + d + 2 * s1) * f (y + 2 * d + 3 * s1)) :=
        Finset.sum_comm
      _ = ∑ y : ZMod p, ∑ s1 : ZMod p, ∑ d : ZMod p,
            (u1 y * u2 (y + d) * f (y + 2 * d)) *
            (u1 (y + s1) * u2 (y + d + 2 * s1) * f (y + 2 * d + 3 * s1)) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ s1 : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
            (u1 y * u2 (y + d) * f (y + 2 * d)) *
            (u1 (y + s1) * u2 (y + d + 2 * s1) * f (y + 2 * d + 3 * s1)) :=
        Finset.sum_comm
      _ = I1 := by
        refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
  have hΛ_eq : Λ u0 u1 u2 f =
      ∑ x : ZMod p, u0 x * ∑ d : ZMod p, u1 (x + d) * u2 (x + 2 * d) * f (x + 3 * d) := by
    unfold Λ
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hcs := cs_sq (Finset.univ : Finset (ZMod p)) u0
    (fun x => ∑ d : ZMod p, u1 (x + d) * u2 (x + 2 * d) * f (x + 3 * d))
  have hsum_u0 : ∑ x : ZMod p, u0 x ^ 2 ≤ (p : ℝ) := by
    calc
      ∑ x : ZMod p, u0 x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => sq_le_one_of_abs_le_one (hu0 x)
      _ = (p : ℝ) := by rw [sum_const_zmod, mul_one]
  refine ⟨hJ1_eq ▸ hJ1_nonneg, ?_⟩
  rw [hΛ_eq, ← hJ1_eq]
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum_u0 hJ1_nonneg)

private lemma step2 {p : ℕ} [NeZero p] (u1 u2 f : ZMod p → ℝ)
    (hu1 : ∀ x : ZMod p, |u1 x| ≤ 1) :
    let I1 : ℝ :=
      ∑ s1 : ZMod p, ∑ y : ZMod p, (u1 y * u1 (y + s1)) *
        ∑ d : ZMod p, (u2 (y + d) * u2 (y + d + 2 * s1)) *
          (f (y + 2 * d) * f (y + 2 * d + 3 * s1))
    let I2 : ℝ :=
      ∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ z : ZMod p,
        (u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
          ∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
            f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)
    0 ≤ I2 ∧ I1 ^ 2 ≤ (p : ℝ) ^ 2 * I2 := by
  intro I1 I2
  let J2 : ℝ :=
    ∑ s1 : ZMod p, ∑ y : ZMod p,
      (∑ d : ZMod p, (u2 (y + d) * u2 (y + d + 2 * s1)) *
        (f (y + 2 * d) * f (y + 2 * d + 3 * s1))) ^ 2
  have hJ2_nonneg : 0 ≤ J2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ2_eq : J2 = I2 := by
    refine Finset.sum_congr rfl fun s1 _ => ?_
    calc
      ∑ y : ZMod p,
          (∑ d : ZMod p, (u2 (y + d) * u2 (y + d + 2 * s1)) *
            (f (y + 2 * d) * f (y + 2 * d + 3 * s1))) ^ 2
          = ∑ y : ZMod p, ∑ d : ZMod p, ∑ d' : ZMod p,
              ((u2 (y + d) * u2 (y + d + 2 * s1)) * (f (y + 2 * d) * f (y + 2 * d + 3 * s1))) *
              ((u2 (y + d') * u2 (y + d' + 2 * s1)) *
                (f (y + 2 * d') * f (y + 2 * d' + 3 * s1))) := by
        refine Finset.sum_congr rfl fun y _ => sum_sq_expand Finset.univ _
      _ = ∑ y : ZMod p, ∑ d : ZMod p, ∑ s2 : ZMod p,
            ((u2 (y + d) * u2 (y + d + 2 * s1)) * (f (y + 2 * d) * f (y + 2 * d + 3 * s1))) *
            ((u2 (y + (s2 + d)) * u2 (y + (s2 + d) + 2 * s1)) *
              (f (y + 2 * (s2 + d)) * f (y + 2 * (s2 + d) + 3 * s1))) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
        exact (sum_add_right d _).symm
      _ = ∑ d : ZMod p, ∑ y : ZMod p, ∑ s2 : ZMod p,
            ((u2 (y + d) * u2 (y + d + 2 * s1)) * (f (y + 2 * d) * f (y + 2 * d + 3 * s1))) *
            ((u2 (y + (s2 + d)) * u2 (y + (s2 + d) + 2 * s1)) *
              (f (y + 2 * (s2 + d)) * f (y + 2 * (s2 + d) + 3 * s1))) :=
        Finset.sum_comm
      _ = ∑ d : ZMod p, ∑ z : ZMod p, ∑ s2 : ZMod p,
            ((u2 z * u2 (z + 2 * s1)) * (f (z + d) * f (z + d + 3 * s1))) *
            ((u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
              (f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2))) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        conv_lhs => rw [← sum_sub_right d]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s2 _ => ?_
        have e1 : z - d + d = z := by ring
        have e2 : z - d + d + 2 * s1 = z + 2 * s1 := by ring
        have e3 : z - d + 2 * d = z + d := by ring
        have e4 : z - d + 2 * d + 3 * s1 = z + d + 3 * s1 := by ring
        have e5 : z - d + (s2 + d) = z + s2 := by ring
        have e6 : z - d + (s2 + d) + 2 * s1 = z + 2 * s1 + s2 := by ring
        have e7 : z - d + 2 * (s2 + d) = z + d + 2 * s2 := by ring
        have e8 : z - d + 2 * (s2 + d) + 3 * s1 = z + d + 3 * s1 + 2 * s2 := by ring
        rw [e1, e2, e3, e4, e5, e6, e7, e8]
      _ = ∑ z : ZMod p, ∑ d : ZMod p, ∑ s2 : ZMod p,
            ((u2 z * u2 (z + 2 * s1)) * (f (z + d) * f (z + d + 3 * s1))) *
            ((u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
              (f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2))) :=
        Finset.sum_comm
      _ = ∑ z : ZMod p, ∑ s2 : ZMod p, ∑ d : ZMod p,
            ((u2 z * u2 (z + 2 * s1)) * (f (z + d) * f (z + d + 3 * s1))) *
            ((u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
              (f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2))) := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ s2 : ZMod p, ∑ z : ZMod p, ∑ d : ZMod p,
            ((u2 z * u2 (z + 2 * s1)) * (f (z + d) * f (z + d + 3 * s1))) *
            ((u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
              (f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2))) :=
        Finset.sum_comm
      _ = ∑ s2 : ZMod p, ∑ z : ZMod p,
            (u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
              ∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
                f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2) := by
        refine Finset.sum_congr rfl fun s2 _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
  let P : Finset (ZMod p × ZMod p) := Finset.univ ×ˢ Finset.univ
  have hcs := cs_sq P
    (fun q : ZMod p × ZMod p => u1 q.2 * u1 (q.2 + q.1))
    (fun q : ZMod p × ZMod p =>
      ∑ d : ZMod p, (u2 (q.2 + d) * u2 (q.2 + d + 2 * q.1)) *
        (f (q.2 + 2 * d) * f (q.2 + 2 * d + 3 * q.1)))
  have hI1_prod : ∑ q ∈ P, (u1 q.2 * u1 (q.2 + q.1)) *
      (∑ d : ZMod p, (u2 (q.2 + d) * u2 (q.2 + d + 2 * q.1)) *
        (f (q.2 + 2 * d) * f (q.2 + 2 * d + 3 * q.1))) = I1 := by
    dsimp only [P, I1]
    rw [Finset.sum_product]
  have hJ2_prod : ∑ q ∈ P,
      (∑ d : ZMod p, (u2 (q.2 + d) * u2 (q.2 + d + 2 * q.1)) *
        (f (q.2 + 2 * d) * f (q.2 + 2 * d + 3 * q.1))) ^ 2 = J2 := by
    dsimp only [P, J2]
    rw [Finset.sum_product]
  have hsum_u1 : ∑ q ∈ P, (u1 q.2 * u1 (q.2 + q.1)) ^ 2 ≤ (p : ℝ) ^ 2 := by
    dsimp only [P]
    rw [Finset.sum_product]
    calc
      ∑ s1 : ZMod p, ∑ y : ZMod p, (u1 y * u1 (y + s1)) ^ 2
          ≤ ∑ _s1 : ZMod p, ∑ _y : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum fun y _ => ?_
        rw [mul_pow]
        have h1 : u1 y ^ 2 ≤ 1 := sq_le_one_of_abs_le_one (hu1 y)
        have h2 : u1 (y + s1) ^ 2 ≤ 1 := sq_le_one_of_abs_le_one (hu1 (y + s1))
        nlinarith [sq_nonneg (u1 y), sq_nonneg (u1 (y + s1))]
      _ = (p : ℝ) ^ 2 := by
        simp_rw [sum_const_zmod]
        ring
  rw [hI1_prod, hJ2_prod] at hcs
  refine ⟨hJ2_eq ▸ hJ2_nonneg, ?_⟩
  rw [← hJ2_eq]
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum_u1 hJ2_nonneg)

private lemma step3 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (u2 f : ZMod p → ℝ)
    (hu2 : ∀ x : ZMod p, |u2 x| ≤ 1) :
    let I2 : ℝ :=
      ∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ z : ZMod p,
        (u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
          ∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
            f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)
    0 ≤ U3 f ∧ I2 ^ 2 ≤ (p : ℝ) ^ 4 * U3 f := by
  intro I2
  let J3 : ℝ :=
    ∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ z : ZMod p,
      (∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
        f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)) ^ 2
  have hJ3_nonneg : 0 ≤ J3 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp5
  have hJ3_eq : J3 = (p : ℝ) * U3 f := by
    have hinner : ∀ s1 s2 : ZMod p,
        (∑ z : ZMod p,
          (∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
            f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)) ^ 2) =
        (p : ℝ) * ∑ x : ZMod p, ∑ h3 : ZMod p,
          f x * f (x + 3 * s1) * f (x + 2 * s2) * f (x + 3 * s1 + 2 * s2) *
          f (x + h3) * f (x + 3 * s1 + h3) * f (x + 2 * s2 + h3) *
            f (x + 3 * s1 + 2 * s2 + h3) := by
      intro s1 s2
      calc
        ∑ z : ZMod p,
            (∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
              f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)) ^ 2
            = ∑ z : ZMod p, ∑ d : ZMod p, ∑ d' : ZMod p,
                (f (z + d) * f (z + d + 3 * s1) *
                  f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)) *
                (f (z + d') * f (z + d' + 3 * s1) *
                  f (z + d' + 2 * s2) * f (z + d' + 3 * s1 + 2 * s2)) := by
          refine Finset.sum_congr rfl fun z _ => sum_sq_expand Finset.univ _
        _ = ∑ z : ZMod p, ∑ d : ZMod p, ∑ h3 : ZMod p,
              (f (z + d) * f (z + d + 3 * s1) *
                f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)) *
              (f (z + (h3 + d)) * f (z + (h3 + d) + 3 * s1) *
                f (z + (h3 + d) + 2 * s2) * f (z + (h3 + d) + 3 * s1 + 2 * s2)) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun d _ => ?_
          exact (sum_add_right d _).symm
        _ = ∑ d : ZMod p, ∑ z : ZMod p, ∑ h3 : ZMod p,
              (f (z + d) * f (z + d + 3 * s1) *
                f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)) *
              (f (z + (h3 + d)) * f (z + (h3 + d) + 3 * s1) *
                f (z + (h3 + d) + 2 * s2) * f (z + (h3 + d) + 3 * s1 + 2 * s2)) :=
          Finset.sum_comm
        _ = ∑ _d : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
              f x * f (x + 3 * s1) * f (x + 2 * s2) * f (x + 3 * s1 + 2 * s2) *
              f (x + h3) * f (x + 3 * s1 + h3) * f (x + 2 * s2 + h3) *
                f (x + 3 * s1 + 2 * s2 + h3) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          conv_lhs => rw [← sum_sub_right d]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h3 _ => ?_
          have e1 : x - d + d = x := by ring
          have e2 : x - d + d + 3 * s1 = x + 3 * s1 := by ring
          have e3 : x - d + d + 2 * s2 = x + 2 * s2 := by ring
          have e4 : x - d + d + 3 * s1 + 2 * s2 = x + 3 * s1 + 2 * s2 := by ring
          have e5 : x - d + (h3 + d) = x + h3 := by ring
          have e6 : x - d + (h3 + d) + 3 * s1 = x + 3 * s1 + h3 := by ring
          have e7 : x - d + (h3 + d) + 2 * s2 = x + 2 * s2 + h3 := by ring
          have e8 : x - d + (h3 + d) + 3 * s1 + 2 * s2 = x + 3 * s1 + 2 * s2 + h3 := by ring
          rw [e1, e2, e3, e4, e5, e6, e7, e8]
          ring
        _ = (p : ℝ) * ∑ x : ZMod p, ∑ h3 : ZMod p,
              f x * f (x + 3 * s1) * f (x + 2 * s2) * f (x + 3 * s1 + 2 * s2) *
              f (x + h3) * f (x + 3 * s1 + h3) * f (x + 2 * s2 + h3) *
                f (x + 3 * s1 + 2 * s2 + h3) :=
          sum_const_zmod _
    calc
      J3 = ∑ s1 : ZMod p, ∑ s2 : ZMod p,
            (p : ℝ) * ∑ x : ZMod p, ∑ h3 : ZMod p,
              f x * f (x + 3 * s1) * f (x + 2 * s2) * f (x + 3 * s1 + 2 * s2) *
              f (x + h3) * f (x + 3 * s1 + h3) * f (x + 2 * s2 + h3) *
                f (x + 3 * s1 + 2 * s2 + h3) :=
        Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => hinner s1 s2
      _ = (p : ℝ) * ∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
            f x * f (x + 3 * s1) * f (x + 2 * s2) * f (x + 3 * s1 + 2 * s2) *
            f (x + h3) * f (x + 3 * s1 + h3) * f (x + 2 * s2 + h3) *
              f (x + 3 * s1 + 2 * s2 + h3) := by
        simp_rw [← Finset.mul_sum]
      _ = (p : ℝ) * ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
            f x * f (x + h1) * f (x + h2) * f (x + h1 + h2) *
            f (x + h3) * f (x + h1 + h3) * f (x + h2 + h3) * f (x + h1 + h2 + h3) := by
        congr 1
        rw [sum_mul_left h3ne (fun h1 => ∑ s2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
          f x * f (x + h1) * f (x + 2 * s2) * f (x + h1 + 2 * s2) *
          f (x + h3) * f (x + h1 + h3) * f (x + 2 * s2 + h3) * f (x + h1 + 2 * s2 + h3))]
        refine Finset.sum_congr rfl fun h1 _ => ?_
        exact sum_mul_left h2ne (fun h2 => ∑ x : ZMod p, ∑ h3 : ZMod p,
          f x * f (x + h1) * f (x + h2) * f (x + h1 + h2) *
          f (x + h3) * f (x + h1 + h3) * f (x + h2 + h3) * f (x + h1 + h2 + h3))
      _ = (p : ℝ) * U3 f := by
        congr 1
        calc
          ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
              f x * f (x + h1) * f (x + h2) * f (x + h1 + h2) *
              f (x + h3) * f (x + h1 + h3) * f (x + h2 + h3) * f (x + h1 + h2 + h3)
              = ∑ h1 : ZMod p, ∑ x : ZMod p, ∑ h2 : ZMod p, ∑ h3 : ZMod p,
                  f x * f (x + h1) * f (x + h2) * f (x + h1 + h2) *
                  f (x + h3) * f (x + h1 + h3) * f (x + h2 + h3) * f (x + h1 + h2 + h3) :=
            Finset.sum_congr rfl fun h1 _ => Finset.sum_comm
          _ = U3 f := Finset.sum_comm
  let Q : Finset ((ZMod p × ZMod p) × ZMod p) := (Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ
  have hcs := cs_sq Q
    (fun q : (ZMod p × ZMod p) × ZMod p =>
      u2 q.2 * u2 (q.2 + 2 * q.1.1) * u2 (q.2 + q.1.2) * u2 (q.2 + 2 * q.1.1 + q.1.2))
    (fun q : (ZMod p × ZMod p) × ZMod p =>
      ∑ d : ZMod p, f (q.2 + d) * f (q.2 + d + 3 * q.1.1) *
        f (q.2 + d + 2 * q.1.2) * f (q.2 + d + 3 * q.1.1 + 2 * q.1.2))
  have hI2_prod : ∑ q ∈ Q,
      (u2 q.2 * u2 (q.2 + 2 * q.1.1) * u2 (q.2 + q.1.2) * u2 (q.2 + 2 * q.1.1 + q.1.2)) *
      (∑ d : ZMod p, f (q.2 + d) * f (q.2 + d + 3 * q.1.1) *
        f (q.2 + d + 2 * q.1.2) * f (q.2 + d + 3 * q.1.1 + 2 * q.1.2)) = I2 := by
    dsimp only [Q, I2]
    rw [Finset.sum_product, Finset.sum_product]
  have hJ3_prod : ∑ q ∈ Q,
      (∑ d : ZMod p, f (q.2 + d) * f (q.2 + d + 3 * q.1.1) *
        f (q.2 + d + 2 * q.1.2) * f (q.2 + d + 3 * q.1.1 + 2 * q.1.2)) ^ 2 = J3 := by
    dsimp only [Q, J3]
    rw [Finset.sum_product, Finset.sum_product]
  have hsum_u2 : ∑ q ∈ Q,
      (u2 q.2 * u2 (q.2 + 2 * q.1.1) * u2 (q.2 + q.1.2) * u2 (q.2 + 2 * q.1.1 + q.1.2)) ^ 2 ≤
      (p : ℝ) ^ 3 := by
    dsimp only [Q]
    rw [Finset.sum_product, Finset.sum_product]
    calc
      ∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ z : ZMod p,
          (u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)) ^ 2
          ≤ ∑ _s1 : ZMod p, ∑ _s2 : ZMod p, ∑ _z : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum fun s2 _ =>
          Finset.sum_le_sum fun z _ => ?_
        have ha : |u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_mul]
          have h1 := hu2 z
          have h2 := hu2 (z + 2 * s1)
          have h3 := hu2 (z + s2)
          have h4 := hu2 (z + 2 * s1 + s2)
          have hb1 : |u2 z| * |u2 (z + 2 * s1)| ≤ 1 := by
            nlinarith [abs_nonneg (u2 z), abs_nonneg (u2 (z + 2 * s1))]
          have hb2 : |u2 z| * |u2 (z + 2 * s1)| * |u2 (z + s2)| ≤ 1 := by
            nlinarith [mul_nonneg (abs_nonneg (u2 z)) (abs_nonneg (u2 (z + 2 * s1))),
              abs_nonneg (u2 (z + s2))]
          nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (u2 z)) (abs_nonneg (u2 (z + 2 * s1))))
            (abs_nonneg (u2 (z + s2))), abs_nonneg (u2 (z + 2 * s1 + s2))]
        exact sq_le_one_of_abs_le_one ha
      _ = (p : ℝ) ^ 3 := by
        simp_rw [sum_const_zmod]
        ring
  rw [hI2_prod, hJ3_prod] at hcs
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU3_nonneg : 0 ≤ U3 f := by
    rw [hJ3_eq] at hJ3_nonneg
    nlinarith
  refine ⟨hU3_nonneg, ?_⟩
  calc
    I2 ^ 2 ≤ (p : ℝ) ^ 3 * J3 := hcs.trans (mul_le_mul_of_nonneg_right hsum_u2 hJ3_nonneg)
    _ = (p : ℝ) ^ 4 * U3 f := by rw [hJ3_eq]; ring

private lemma von_neumann_u3 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (u0 u1 u2 f : ZMod p → ℝ)
    (hu0 : ∀ x : ZMod p, |u0 x| ≤ 1)
    (hu1 : ∀ x : ZMod p, |u1 x| ≤ 1)
    (hu2 : ∀ x : ZMod p, |u2 x| ≤ 1) :
    (Λ u0 u1 u2 f) ^ 8 ≤ (p : ℝ) ^ 12 * U3 f := by
  obtain ⟨hI1_nonneg, h1⟩ := step1 u0 u1 u2 f hu0
  obtain ⟨hI2_nonneg, h2⟩ := step2 u1 u2 f hu1
  obtain ⟨hU3_nonneg, h3⟩ := step3 hp5 u2 f hu2
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have h4 : (Λ u0 u1 u2 f) ^ 4 ≤ (p : ℝ) ^ 4 *
      (∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ z : ZMod p,
        (u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
          ∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
            f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)) := by
    have h1sq : ((Λ u0 u1 u2 f) ^ 2) ^ 2 ≤ ((p : ℝ) *
        (∑ s1 : ZMod p, ∑ y : ZMod p, (u1 y * u1 (y + s1)) *
          ∑ d : ZMod p, (u2 (y + d) * u2 (y + d + 2 * s1)) *
            (f (y + 2 * d) * f (y + 2 * d + 3 * s1)))) ^ 2 :=
      sq_le_sq_of_nonneg (sq_nonneg _) h1
    rw [show (Λ u0 u1 u2 f) ^ 4 = ((Λ u0 u1 u2 f) ^ 2) ^ 2 by ring]
    calc
      ((Λ u0 u1 u2 f) ^ 2) ^ 2
          ≤ (p : ℝ) ^ 2 *
              (∑ s1 : ZMod p, ∑ y : ZMod p, (u1 y * u1 (y + s1)) *
                ∑ d : ZMod p, (u2 (y + d) * u2 (y + d + 2 * s1)) *
                  (f (y + 2 * d) * f (y + 2 * d + 3 * s1))) ^ 2 := by
        simpa [mul_pow] using h1sq
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 *
            (∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ z : ZMod p,
              (u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
                ∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
                  f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2))) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have h4sq : ((Λ u0 u1 u2 f) ^ 4) ^ 2 ≤ ((p : ℝ) ^ 4 *
      (∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ z : ZMod p,
        (u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
          ∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
            f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2))) ^ 2 :=
    sq_le_sq_of_nonneg (by positivity) h4
  rw [show (Λ u0 u1 u2 f) ^ 8 = ((Λ u0 u1 u2 f) ^ 4) ^ 2 by ring]
  calc
    ((Λ u0 u1 u2 f) ^ 4) ^ 2
        ≤ (p : ℝ) ^ 8 *
            (∑ s1 : ZMod p, ∑ s2 : ZMod p, ∑ z : ZMod p,
              (u2 z * u2 (z + 2 * s1) * u2 (z + s2) * u2 (z + 2 * s1 + s2)) *
                ∑ d : ZMod p, f (z + d) * f (z + d + 3 * s1) *
                  f (z + d + 2 * s2) * f (z + d + 3 * s1 + 2 * s2)) ^ 2 := by
      have hr : ((p : ℝ) ^ 4) ^ 2 = (p : ℝ) ^ 8 := by ring
      simpa [mul_pow, hr] using h4sq
    _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * U3 f) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (p : ℝ) ^ 12 * U3 f := by ring

private lemma add_pow_eight_le (a b B : ℝ) (ha : a ^ 8 ≤ B) (hb : b ^ 8 ≤ B) :
    (a + b) ^ 8 ≤ (3 : ℝ) ^ 8 * B := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h4 : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    have h2sq : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
      sq_le_sq_of_nonneg (sq_nonneg _) h2
    rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h8 : (a + b) ^ 8 ≤ 128 * (a ^ 8 + b ^ 8) := by
    have h4sq : ((a + b) ^ 4) ^ 2 ≤ (8 * (a ^ 4 + b ^ 4)) ^ 2 :=
      sq_le_sq_of_nonneg (by positivity) h4
    rw [show (a + b) ^ 8 = ((a + b) ^ 4) ^ 2 by ring]
    nlinarith [sq_nonneg (a ^ 4 - b ^ 4)]
  have hB : 0 ≤ B := le_trans (by positivity : (0 : ℝ) ≤ a ^ 8) ha
  nlinarith

private theorem main_H2 :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2_H2_R2.H2 := by
  intro p hp hp5 E hfree
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let g : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let f : ZMod p → ℝ := fun x => g x - α
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hE_le : E.card ≤ p := by
    have h1 : E.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ E
    simpa [ZMod.card] using h1
  have hα_nonneg : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα_le_one : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hp_pos]
    exact_mod_cast hE_le
  have hα_abs : ∀ _x : ZMod p, |α| ≤ 1 := fun _ => by rw [abs_of_nonneg hα_nonneg]; exact hα_le_one
  have hg_abs : ∀ x : ZMod p, |g x| ≤ 1 := by
    intro x
    dsimp only [g]
    split_ifs <;> norm_num
  have hsum_g : ∑ x : ZMod p, g x = (E.card : ℝ) := by
    dsimp only [g]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hsum_f : ∑ x : ZMod p, f x = 0 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, hsum_g, sum_const_zmod]
    dsimp only [α]
    rw [mul_div_cancel₀ _ hp_ne, sub_self]
  have hΛ_g : Λ g g g g = (E.card : ℝ) := by
    unfold Λ
    have hinner : ∀ x : ZMod p,
        (∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d)) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [add_zero, mul_zero]
        dsimp only [g]
        split_ifs <;> norm_num
      · intro d _ hd0
        by_contra hne
        apply hfree
        refine ⟨x, d, hd0, ?_⟩
        have h0 : g x ≠ 0 := fun h => hne (by simp [h])
        have h1 : g (x + d) ≠ 0 := fun h => hne (by simp [h])
        have h2 : g (x + 2 * d) ≠ 0 := fun h => hne (by simp [h])
        have h3 : g (x + 3 * d) ≠ 0 := fun h => hne (by simp [h])
        have hm0 : x ∈ E := by by_contra hm; exact h0 (if_neg hm)
        have hm1 : x + d ∈ E := by by_contra hm; exact h1 (if_neg hm)
        have hm2 : x + 2 * d ∈ E := by by_contra hm; exact h2 (if_neg hm)
        have hm3 : x + 3 * d ∈ E := by by_contra hm; exact h3 (if_neg hm)
        intro i hi
        interval_cases i
        · simpa using hm0
        · simpa using hm1
        · simpa using hm2
        · simpa using hm3
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    exact hsum_g
  have hΛ_α : Λ (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) = α ^ 4 * (p : ℝ) ^ 2 := by
    unfold Λ
    simp_rw [sum_const_zmod]
    ring
  have hterm0 : Λ f (fun _ => α) (fun _ => α) (fun _ => α) = 0 := by
    unfold Λ
    have h1 : ∀ x : ZMod p, (∑ _d : ZMod p, f x * α * α * α) = f x * ((p : ℝ) * (α * α * α)) := by
      intro x
      rw [sum_const_zmod]
      ring
    simp_rw [h1, ← Finset.sum_mul, hsum_f, zero_mul]
  have hterm1 : Λ g f (fun _ => α) (fun _ => α) = 0 := by
    unfold Λ
    have h1 : ∀ x : ZMod p, (∑ d : ZMod p, g x * f (x + d) * α * α) = 0 := by
      intro x
      calc
        ∑ d : ZMod p, g x * f (x + d) * α * α
            = ∑ d : ZMod p, (g x * α * α) * f (d + x) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [add_comm d x]
          ring
        _ = (g x * α * α) * ∑ d : ZMod p, f (d + x) := (Finset.mul_sum _ _ _).symm
        _ = (g x * α * α) * ∑ y : ZMod p, f y := by rw [sum_add_right x f]
        _ = 0 := by rw [hsum_f, mul_zero]
    simp [h1]
  have hterm2 : Λ g g f (fun _ => α) = Λ (fun _ => α) g g f := by
    unfold Λ
    rw [Finset.sum_comm]
    calc
      ∑ d : ZMod p, ∑ x : ZMod p, g x * g (x + d) * f (x + 2 * d) * α
          = ∑ d : ZMod p, ∑ x : ZMod p,
              α * g (x + d) * g (x + 2 * d) * f (x + 3 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        conv_lhs => rw [← sum_add_right d]
        refine Finset.sum_congr rfl fun x _ => ?_
        have e1 : x + d + d = x + 2 * d := by ring
        have e2 : x + d + 2 * d = x + 3 * d := by ring
        rw [e1, e2]
        ring
      _ = ∑ x : ZMod p, ∑ d : ZMod p,
            α * g (x + d) * g (x + 2 * d) * f (x + 3 * d) := Finset.sum_comm
  have htele : (E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2 =
      Λ (fun _ => α) g g f + Λ g g g f := by
    have hdiff : Λ g g g g - Λ (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) =
        Λ f (fun _ => α) (fun _ => α) (fun _ => α) +
        Λ g f (fun _ => α) (fun _ => α) +
        Λ g g f (fun _ => α) +
        Λ g g g f := by
      unfold Λ
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [f]
      ring
    rw [hΛ_g, hΛ_α, hterm0, hterm1, hterm2] at hdiff
    linarith
  have hb2 : (Λ (fun _ => α) g g f) ^ 8 ≤ (p : ℝ) ^ 12 * U3 f :=
    von_neumann_u3 hp5 (fun _ => α) g g f hα_abs hg_abs hg_abs
  have hb3 : (Λ g g g f) ^ 8 ≤ (p : ℝ) ^ 12 * U3 f :=
    von_neumann_u3 hp5 g g g f hg_abs hg_abs hg_abs
  have hfinal := add_pow_eight_le (Λ (fun _ => α) g g f) (Λ g g g f) ((p : ℝ) ^ 12 * U3 f) hb2 hb3
  rw [← htele, ← mul_assoc] at hfinal
  exact hfinal

end Erdos142U3VonNeumann

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2_H2_R2.H2 :=
  Erdos142U3VonNeumann.main_H2
