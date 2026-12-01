import OMAReductions.R_OeisA262813_conjecture_2_R2
import Mathlib

namespace OeisA262813R2H1

abbrev O := Zsqrtd (-2)

private lemma O_norm_eq (z : O) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma O_norm_nonneg (z : O) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by norm_num : (-2 : ℤ) ≤ 0) z

private lemma O_norm_eq_zero_iff (z : O) : z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero_iff (by norm_num : (-2 : ℤ) < 0) z

private lemma O_norm_pos {z : O} (hz : z ≠ 0) : 0 < z.norm := by
  have h0 := O_norm_nonneg z
  have hne : z.norm ≠ 0 := mt (O_norm_eq_zero_iff z).mp hz
  omega

private lemma O_norm_pow (z : O) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma O_mul_eq_zero_iff {a b : O} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  rw [← O_norm_eq_zero_iff, ← O_norm_eq_zero_iff, ← O_norm_eq_zero_iff, Zsqrtd.norm_mul,
    mul_eq_zero]

private lemma O_mul_left_cancel {a b c : O} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  rcases O_mul_eq_zero_iff.mp h0 with rfl | hbc
  · exact absurd rfl ha
  · exact sub_eq_zero.mp hbc

private lemma O_norm_eq_one_iff (z : O) : z.norm = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    rw [O_norm_eq] at h
    have him : z.im = 0 := by
      by_contra hne
      have h1 : 1 ≤ z.im ^ 2 := by
        rcases (by omega : z.im ≤ -1 ∨ 1 ≤ z.im) with hle | hge <;> nlinarith
      nlinarith [sq_nonneg z.re]
    have hsq : z.re ^ 2 = 1 := by
      rw [him] at h
      linarith [show (2 : ℤ) * 0 ^ 2 = 0 by norm_num]
    have hfac : (z.re - 1) * (z.re + 1) = 0 := by
      rw [show (z.re - 1) * (z.re + 1) = z.re ^ 2 - 1 by ring, hsq]
      norm_num
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      have hr : z.re = 1 := by omega
      ext <;> simp [hr, him]
    · right
      have hr : z.re = -1 := by omega
      ext <;> simp [hr, him]
  · rintro (rfl | rfl) <;> simp [O_norm_eq]

private lemma int_near_div (a N : ℤ) (hN : 0 < N) :
    ∃ q : ℤ, 4 * (a - N * q) ^ 2 ≤ N ^ 2 := by
  refine ⟨(2 * a + N) / (2 * N), ?_⟩
  set q : ℤ := (2 * a + N) / (2 * N)
  set r : ℤ := (2 * a + N) % (2 * N)
  have h2N : (0 : ℤ) < 2 * N := by omega
  have hdiv : 2 * N * q + r = 2 * a + N := Int.mul_ediv_add_emod (2 * a + N) (2 * N)
  have hr0 : 0 ≤ r := Int.emod_nonneg (2 * a + N) (by omega)
  have hr1 : r < 2 * N := Int.emod_lt_of_pos (2 * a + N) h2N
  have hsub : 2 * (a - N * q) = r - N := by linear_combination -hdiv
  have h1 : -N ≤ r - N := by omega
  have h2 : r - N ≤ N := by omega
  have hsq : (r - N) ^ 2 ≤ N ^ 2 := by nlinarith
  have h4 : 4 * (a - N * q) ^ 2 = (2 * (a - N * q)) ^ 2 := by ring
  rw [h4, hsub]
  exact hsq

private lemma O_exists_rem_norm_lt (x y : O) (hy : y ≠ 0) :
    ∃ q r : O, x = y * q + r ∧ r.norm < y.norm := by
  have hN : 0 < y.norm := O_norm_pos hy
  set w : O := x * star y
  obtain ⟨q1, hq1⟩ := int_near_div w.re y.norm hN
  obtain ⟨q2, hq2⟩ := int_near_div w.im y.norm hN
  let q : O := ⟨q1, q2⟩
  let r : O := x - y * q
  refine ⟨q, r, by dsimp only [r]; ring, ?_⟩
  have hrw : r * star y = ⟨w.re - y.norm * q1, w.im - y.norm * q2⟩ := by
    have hys : y * star y = (y.norm : O) := (Zsqrtd.norm_eq_mul_conj y).symm
    have heq : r * star y = w - (y.norm : O) * q := by
      dsimp only [r, w]
      calc
        (x - y * q) * star y = x * star y - (y * star y) * q := by ring
        _ = x * star y - (y.norm : O) * q := by rw [hys]
    rw [heq]
    ext <;> simp [q]
  have hnorm_prod :
      r.norm * y.norm = (w.re - y.norm * q1) ^ 2 + 2 * (w.im - y.norm * q2) ^ 2 := by
    calc
      r.norm * y.norm = r.norm * (star y).norm := by rw [Zsqrtd.norm_conj]
      _ = (r * star y).norm := (Zsqrtd.norm_mul r (star y)).symm
      _ = (w.re - y.norm * q1) ^ 2 + 2 * (w.im - y.norm * q2) ^ 2 := by
        rw [hrw, O_norm_eq]
  have hN2 : 0 < y.norm * y.norm := mul_pos hN hN
  have hlt : r.norm * y.norm < y.norm * y.norm := by
    nlinarith [show y.norm ^ 2 = y.norm * y.norm by ring]
  by_contra hge
  push_neg at hge
  nlinarith

private lemma O_bezout_aux : ∀ n : ℕ, ∀ a b : O, b.norm.natAbs = n →
    ∃ d u v : O, d ∣ a ∧ d ∣ b ∧ d = u * a + v * b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hbn
    by_cases hb : b = 0
    · subst hb
      exact ⟨a, 1, 0, dvd_refl a, dvd_zero a, by ring⟩
    · obtain ⟨q, r, hqr, hlt⟩ := O_exists_rem_norm_lt a b hb
      have hr_lt : r.norm.natAbs < n := by
        have hr0 := O_norm_nonneg r
        have hb0 := O_norm_nonneg b
        have hlt' : (r.norm.natAbs : ℤ) < (b.norm.natAbs : ℤ) := by
          rw [Int.natAbs_of_nonneg hr0, Int.natAbs_of_nonneg hb0]
          exact hlt
        omega
      obtain ⟨d, u, v, hdb, hdr, hduv⟩ := ih r.norm.natAbs hr_lt b r rfl
      refine ⟨d, v, u - v * q, ?_, hdb, ?_⟩
      · rw [hqr]
        exact dvd_add (dvd_mul_of_dvd_left hdb q) hdr
      · have hr_eq : r = a - b * q := by rw [hqr]; ring
        rw [hduv, hr_eq]
        ring

private lemma O_bezout (a b : O) :
    ∃ d u v : O, d ∣ a ∧ d ∣ b ∧ d = u * a + v * b :=
  O_bezout_aux b.norm.natAbs a b rfl

private lemma O_euclid {p : ℕ} (hp : p.Prime) {π a b : O}
    (hπ : π.norm = (p : ℤ)) (hdvd : π ∣ a * b) : π ∣ a ∨ π ∣ b := by
  by_cases hpa : π ∣ a
  · exact Or.inl hpa
  · right
    obtain ⟨d, u, v, hdπ, hda, hduv⟩ := O_bezout π a
    obtain ⟨e, he⟩ := hdπ
    have hnorm : (p : ℤ) = d.norm * e.norm := by
      have := congrArg Zsqrtd.norm he
      rw [hπ, Zsqrtd.norm_mul] at this
      exact this
    have hd0 := O_norm_nonneg d
    have he0 := O_norm_nonneg e
    have hnat : p = d.norm.natAbs * e.norm.natAbs := by
      have h1 : ((d.norm.natAbs * e.norm.natAbs : ℕ) : ℤ) = (p : ℤ) := by
        push_cast
        rw [Int.natAbs_of_nonneg hd0, Int.natAbs_of_nonneg he0]
        exact hnorm.symm
      exact_mod_cast h1.symm
    have hdiv : d.norm.natAbs ∣ p := ⟨e.norm.natAbs, hnat⟩
    rcases (Nat.dvd_prime hp).mp hdiv with hd1 | hdp
    · have hd_norm1 : d.norm = 1 := by
        rw [← Int.natAbs_of_nonneg hd0, hd1]
        rfl
      obtain ⟨c, hc⟩ := hdvd
      rcases (O_norm_eq_one_iff d).mp hd_norm1 with hd_eq | hd_eq
      · rw [hd_eq] at hduv
        refine ⟨u * b + v * c, ?_⟩
        calc
          b = (1 : O) * b := (one_mul b).symm
          _ = (u * π + v * a) * b := by rw [hduv]
          _ = u * b * π + v * (a * b) := by ring
          _ = u * b * π + v * (π * c) := by rw [hc]
          _ = π * (u * b + v * c) := by ring
      · rw [hd_eq] at hduv
        refine ⟨-(u * b + v * c), ?_⟩
        calc
          b = -((-1 : O) * b) := by ring
          _ = -((u * π + v * a) * b) := by rw [hduv]
          _ = -(u * b * π + v * (a * b)) := by ring
          _ = -(u * b * π + v * (π * c)) := by rw [hc]
          _ = π * -(u * b + v * c) := by ring
    · exfalso
      have he1 : e.norm.natAbs = 1 := by
        rw [hdp] at hnat
        exact Nat.eq_of_mul_eq_mul_left hp.pos (hnat.symm.trans (mul_one p).symm)
      have he_norm1 : e.norm = 1 := by
        rw [← Int.natAbs_of_nonneg he0, he1]
        rfl
      have hπd : π ∣ d := by
        rcases (O_norm_eq_one_iff e).mp he_norm1 with rfl | rfl
        · exact ⟨1, by rw [he]; ring⟩
        · exact ⟨-1, by rw [he]; ring⟩
      exact hpa (dvd_trans hπd hda)

private lemma O_not_dvd_pow {p : ℕ} (hp : p.Prime) {π x : O}
    (hπ : π.norm = (p : ℤ)) (hnd : ¬ π ∣ x) : ∀ t : ℕ, ¬ π ∣ x ^ t := by
  intro t
  induction t with
  | zero =>
    simp only [pow_zero]
    rintro ⟨w, hw⟩
    have h1 : (1 : ℤ) = (p : ℤ) * w.norm := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_one, Zsqrtd.norm_mul, hπ] at this
      exact this
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hw0 := O_norm_nonneg w
    rcases (by omega : w.norm = 0 ∨ 1 ≤ w.norm) with h | h <;> nlinarith
  | succ t ih =>
    rw [pow_succ]
    intro h
    rcases O_euclid hp hπ h with h1 | h2
    · exact ih h1
    · exact hnd h2

private lemma O_dvd_of_inert_dvd_norm {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) {z : O} (hd : (p : ℤ) ∣ z.norm) :
    (p : O) ∣ z := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have hmod : (z.re : ZMod p) ^ 2 + 2 * (z.im : ZMod p) ^ 2 = 0 := by
    have hz0 : (z.norm : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z.norm p).mpr hd
    rw [O_norm_eq] at hz0
    push_cast at hz0
    exact hz0
  have him0 : (z.im : ZMod p) = 0 := by
    by_contra him
    apply hnsq
    refine ⟨(z.re : ZMod p) * (z.im : ZMod p)⁻¹, ?_⟩
    have hmul : (z.re : ZMod p) ^ 2 = -2 * (z.im : ZMod p) ^ 2 := by
      linear_combination hmod
    have hinv : (z.im : ZMod p) * (z.im : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ him
    calc
      (-2 : ZMod p) = (-2 * (z.im : ZMod p) ^ 2) * ((z.im : ZMod p)⁻¹) ^ 2 := by
        rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
      _ = (z.re : ZMod p) ^ 2 * ((z.im : ZMod p)⁻¹) ^ 2 := by rw [← hmul]
      _ = ((z.re : ZMod p) * (z.im : ZMod p)⁻¹) *
            ((z.re : ZMod p) * (z.im : ZMod p)⁻¹) := by ring
  have hre0 : (z.re : ZMod p) = 0 := by
    rw [him0] at hmod
    have hsq0 : (z.re : ZMod p) ^ 2 = 0 := by linear_combination hmod
    exact pow_eq_zero hsq0
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hre0
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp him0
  refine ⟨⟨a, b⟩, ?_⟩
  ext <;> simp [ha, hb]

private lemma O_exists_norm_eq_prime {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) : ∃ π : O, π.norm = (p : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hp8
  let r : ℤ := (c.val : ℤ)
  have hrc : (r : ZMod p) = c := by
    show ((c.val : ℤ) : ZMod p) = c
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd_z : (p : ℤ) ∣ r ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hrc, sq, ← hc]
    ring
  obtain ⟨k, hk⟩ := hdvd_z
  have hprod : (⟨r, 1⟩ : O) * ⟨r, -1⟩ = (p : O) * (k : O) := by
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]
      dsimp only
      linarith [hk, show r * r + (-2) * 1 * -1 = r ^ 2 + 2 by ring]
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast]
      dsimp only
      ring
  obtain ⟨π, u, v, hπp, hπr, hπuv⟩ := O_bezout (p : O) ⟨r, 1⟩
  obtain ⟨e, he⟩ := hπp
  have hnorm_pe : (p : ℤ) * (p : ℤ) = π.norm * e.norm := by
    have := congrArg Zsqrtd.norm he
    rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul] at this
    exact this
  have hπ0 := O_norm_nonneg π
  have he0 := O_norm_nonneg e
  have hnat : π.norm.natAbs * e.norm.natAbs = p * p := by
    have h1 : ((π.norm.natAbs * e.norm.natAbs : ℕ) : ℤ) = ((p * p : ℕ) : ℤ) := by
      push_cast
      rw [Int.natAbs_of_nonneg hπ0, Int.natAbs_of_nonneg he0]
      exact hnorm_pe.symm
    exact_mod_cast h1
  have hdiv_pp : π.norm.natAbs ∣ p ^ 2 := ⟨e.norm.natAbs, by rw [sq]; exact hnat.symm⟩
  have hcases : π.norm.natAbs = 1 ∨ π.norm.natAbs = p ∨ π.norm.natAbs = p * p := by
    obtain ⟨i, hi, hpi⟩ := (Nat.dvd_prime_pow hp).mp hdiv_pp
    interval_cases i
    · left; simpa using hpi
    · right; left; simpa using hpi
    · right; right; simpa [sq] using hpi
  rcases hcases with h1 | hp_eq | hpp
  · exfalso
    have hπ1 : π.norm = 1 := by
      rw [← Int.natAbs_of_nonneg hπ0, h1]
      rfl
    have hpdvd_neg : (p : O) ∣ ⟨r, -1⟩ := by
      rcases (O_norm_eq_one_iff π).mp hπ1 with hπ_eq | hπ_eq
      · rw [hπ_eq] at hπuv
        refine ⟨u * ⟨r, -1⟩ + v * (k : O), ?_⟩
        calc
          (⟨r, -1⟩ : O) = (1 : O) * ⟨r, -1⟩ := (one_mul _).symm
          _ = (u * (p : O) + v * ⟨r, 1⟩) * ⟨r, -1⟩ := by rw [hπuv]
          _ = u * (p : O) * ⟨r, -1⟩ + v * (⟨r, 1⟩ * ⟨r, -1⟩) := by ring
          _ = u * (p : O) * ⟨r, -1⟩ + v * ((p : O) * (k : O)) := by rw [hprod]
          _ = (p : O) * (u * ⟨r, -1⟩ + v * (k : O)) := by ring
      · rw [hπ_eq] at hπuv
        refine ⟨-(u * ⟨r, -1⟩ + v * (k : O)), ?_⟩
        calc
          (⟨r, -1⟩ : O) = -((-1 : O) * ⟨r, -1⟩) := by ring
          _ = -((u * (p : O) + v * ⟨r, 1⟩) * ⟨r, -1⟩) := by rw [hπuv]
          _ = -(u * (p : O) * ⟨r, -1⟩ + v * (⟨r, 1⟩ * ⟨r, -1⟩)) := by ring
          _ = -(u * (p : O) * ⟨r, -1⟩ + v * ((p : O) * (k : O))) := by rw [hprod]
          _ = (p : O) * -(u * ⟨r, -1⟩ + v * (k : O)) := by ring
    obtain ⟨w, hw⟩ := hpdvd_neg
    have him := congrArg Zsqrtd.im hw
    simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero] at him
    dsimp only at him
    have hp_ge : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    rcases (by omega : w.im ≤ -1 ∨ w.im = 0 ∨ 1 ≤ w.im) with h | h | h <;> nlinarith
  · exact ⟨π, by rw [← Int.natAbs_of_nonneg hπ0, hp_eq]⟩
  · exfalso
    have henat : e.norm.natAbs = 1 := by
      rw [hpp] at hnat
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) (hnat.trans (mul_one _).symm)
    have he1 : e.norm = 1 := by
      rw [← Int.natAbs_of_nonneg he0, henat]
      rfl
    have hpdvd_pos : (p : O) ∣ ⟨r, 1⟩ := by
      have h1 : (p : O) ∣ π := by
        rcases (O_norm_eq_one_iff e).mp he1 with rfl | rfl
        · exact ⟨1, by rw [he]; ring⟩
        · exact ⟨-1, by rw [he]; ring⟩
      exact dvd_trans h1 hπr
    obtain ⟨w, hw⟩ := hpdvd_pos
    have him := congrArg Zsqrtd.im hw
    simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero] at him
    dsimp only at him
    have hp_ge : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    rcases (by omega : w.im ≤ -1 ∨ w.im = 0 ∨ 1 ≤ w.im) with h | h | h <;> nlinarith

private lemma O_not_dvd_star {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {π : O}
    (hπ : π.norm = (p : ℤ)) : ¬ π ∣ star π := by
  rintro ⟨u, hu⟩
  have hun : u.norm = 1 := by
    have h1 : (p : ℤ) = (p : ℤ) * u.norm := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul, hπ] at this
      exact this
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    exact mul_left_cancel₀ (ne_of_gt hp_pos) (h1.symm.trans (mul_one _).symm)
  rcases (O_norm_eq_one_iff u).mp hun with rfl | rfl
  · have him : -π.im = π.im := by
      have := congrArg Zsqrtd.im hu
      simpa using this
    have him0 : π.im = 0 := by omega
    have hsq : (p : ℤ) = π.re ^ 2 := by rw [← hπ, O_norm_eq, him0]; ring
    have hnat : p = π.re.natAbs * π.re.natAbs := by
      have h1 : ((π.re.natAbs * π.re.natAbs : ℕ) : ℤ) = (p : ℤ) := by
        rw [← Int.natAbs_mul, Int.natAbs_of_nonneg (mul_self_nonneg π.re)]
        linarith [show π.re ^ 2 = π.re * π.re by ring]
      exact_mod_cast h1.symm
    rcases (Nat.dvd_prime hp).mp ⟨π.re.natAbs, hnat⟩ with h | h
    · rw [h] at hnat
      exact hp.ne_one hnat
    · rw [h] at hnat
      have hp2' := hp.two_le
      nlinarith
  · have hre : π.re = -π.re := by
      have := congrArg Zsqrtd.re hu
      simpa using this
    have hre0 : π.re = 0 := by omega
    have h2 : (p : ℤ) = 2 * π.im ^ 2 := by rw [← hπ, O_norm_eq, hre0]; ring
    have h2nat : 2 ∣ p := Int.ofNat_dvd.mp ⟨π.im ^ 2, h2⟩
    rcases (Nat.dvd_prime hp).mp h2nat with h | h
    · omega
    · exact hp2 h.symm

private lemma O_dvd_or_star_dvd {p : ℕ} (hp : p.Prime) {π z : O}
    (hπ : π.norm = (p : ℤ)) (hd : (p : ℤ) ∣ z.norm) : π ∣ z ∨ star π ∣ z := by
  obtain ⟨k, hk⟩ := hd
  have hmul : z * star z = π * (star π * (k : O)) := by
    have h1 : (z.norm : O) = z * star z := Zsqrtd.norm_eq_mul_conj z
    have h2 : ((p : ℤ) : O) = π * star π := by rw [← hπ, Zsqrtd.norm_eq_mul_conj]
    calc
      z * star z = (z.norm : O) := h1.symm
      _ = (((p : ℤ) * k : ℤ) : O) := by rw [hk]
      _ = ((p : ℤ) : O) * (k : O) := by push_cast; rfl
      _ = (π * star π) * (k : O) := by rw [h2]
      _ = π * (star π * (k : O)) := by ring
  rcases O_euclid hp hπ ⟨star π * (k : O), hmul⟩ with h1 | h2
  · exact Or.inl h1
  · right
    obtain ⟨w, hw⟩ := h2
    refine ⟨star w, ?_⟩
    calc
      z = star (star z) := (star_star z).symm
      _ = star (π * w) := by rw [hw]
      _ = star w * star π := star_mul π w
      _ = star π * star w := mul_comm _ _

private lemma int_bounds_of_sq_le {a b : ℤ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b) :
    -b ≤ a ∧ a ≤ b := by
  constructor
  · rcases (by omega : a ≤ -1 ∨ 0 ≤ a) with h1 | h2 <;> nlinarith
  · rcases (by omega : a ≤ 0 ∨ 1 ≤ a) with h1 | h2 <;> nlinarith

private def sols (n : ℕ) : Finset O :=
  (((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : O))).filter (fun z => z.norm = (n : ℤ))

private lemma mem_sols {n : ℕ} {z : O} : z ∈ sols n ↔ z.norm = (n : ℤ) := by
  simp only [sols, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  rw [O_norm_eq] at h
  have hre : -(n : ℤ) ≤ z.re ∧ z.re ≤ (n : ℤ) :=
    int_bounds_of_sq_le hn0 (by nlinarith [sq_nonneg z.im])
  have him : -(n : ℤ) ≤ z.im ∧ z.im ≤ (n : ℤ) :=
    int_bounds_of_sq_le hn0 (by nlinarith [sq_nonneg z.re])
  exact ⟨(z.re, z.im), ⟨hre, him⟩, rfl⟩

private lemma sols_one_card : (sols 1).card = 2 := by
  have h : sols 1 = {1, -1} := by
    ext z
    simp only [mem_sols, Nat.cast_one, Finset.mem_insert, Finset.mem_singleton]
    exact O_norm_eq_one_iff z
  rw [h, Finset.card_pair]
  intro heq
  have := congrArg Zsqrtd.re heq
  simp at this

private lemma sols_inert_step {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5 ∨ p % 8 = 7)
    (k m : ℕ) : (sols (p ^ (k + 2) * m)).card = (sols (p ^ k * m)).card := by
  symm
  refine Finset.card_bij (fun w _ => (p : O) * w) ?_ ?_ ?_
  · intro w hw
    rw [mem_sols] at hw ⊢
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hw]
    push_cast
    ring
  · intro w1 _ w2 _ heq
    have hp0 : (p : O) ≠ 0 := by
      intro h
      have := congrArg Zsqrtd.re h
      simp at this
      exact hp.ne_zero this
    exact O_mul_left_cancel hp0 heq
  · intro z hz
    rw [mem_sols] at hz
    have hd : (p : ℤ) ∣ z.norm := by
      rw [hz]
      refine ⟨((p ^ (k + 1) * m : ℕ) : ℤ), ?_⟩
      push_cast
      ring
    obtain ⟨w, hw⟩ := O_dvd_of_inert_dvd_norm hp hp8 hd
    refine ⟨w, ?_, hw.symm⟩
    rw [mem_sols]
    have hnorm : ((p ^ (k + 2) * m : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) * w.norm := by
      rw [← hz, hw, Zsqrtd.norm_mul, Zsqrtd.norm_natCast]
    have hmul : (p : ℤ) * (p : ℤ) * w.norm = (p : ℤ) * (p : ℤ) * ((p ^ k * m : ℕ) : ℤ) := by
      calc
        (p : ℤ) * (p : ℤ) * w.norm = ((p ^ (k + 2) * m : ℕ) : ℤ) := hnorm.symm
        _ = (p : ℤ) * (p : ℤ) * ((p ^ k * m : ℕ) : ℤ) := by push_cast; ring
    have hp2_pos : (0 : ℤ) < (p : ℤ) * (p : ℤ) := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      nlinarith
    exact mul_left_cancel₀ (ne_of_gt hp2_pos) hmul

private lemma sols_inert_one {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5 ∨ p % 8 = 7)
    {m : ℕ} (hnd : ¬ p ∣ m) : (sols (p * m)).card = 0 := by
  by_contra hne
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [mem_sols] at hz
  have hd : (p : ℤ) ∣ z.norm := ⟨(m : ℤ), by rw [hz]; push_cast; rfl⟩
  obtain ⟨w, hw⟩ := O_dvd_of_inert_dvd_norm hp hp8 hd
  have h1 : (p : ℤ) * (m : ℤ) = (p : ℤ) * ((p : ℤ) * w.norm) := by
    have := congrArg Zsqrtd.norm hw
    rw [hz, Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at this
    push_cast at this
    linarith
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hm_eq : (m : ℤ) = (p : ℤ) * w.norm := mul_left_cancel₀ (ne_of_gt hp_pos) h1
  exact hnd (Int.ofNat_dvd.mp ⟨w.norm, hm_eq⟩)

private lemma sols_inert_pow {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5 ∨ p % 8 = 7)
    {m : ℕ} (hnd : ¬ p ∣ m) :
    ∀ k : ℕ, ((sols (p ^ k * m)).card : ℤ) =
      (if Even k then 1 else 0) * ((sols m).card : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k'
    · simp
    · have h0 : (sols (p * m)).card = 0 := sols_inert_one hp hp8 hnd
      have hne : ¬ Even (1 : ℕ) := by decide
      simp [h0, hne]
    · have hstep := sols_inert_step hp hp8 k' m
      have hev : Even (k' + 2) ↔ Even k' := by
        simp only [Nat.even_iff]
        omega
      rw [hstep, ih k' (by omega)]
      simp [hev]

private lemma sols_split_surj {p : ℕ} (hp : p.Prime) {π : O} (hπ : π.norm = (p : ℤ))
    (m : ℕ) : ∀ k : ℕ, ∀ z : O, z.norm = ((p ^ k * m : ℕ) : ℤ) →
      ∃ j : ℕ, j ≤ k ∧ ∃ w : O, w.norm = (m : ℤ) ∧
        π ^ j * (star π) ^ (k - j) * w = z := by
  intro k
  induction k with
  | zero =>
    intro z hz
    exact ⟨0, le_rfl, z, by simpa using hz, by simp⟩
  | succ k ih =>
    intro z hz
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hd : (p : ℤ) ∣ z.norm := by
      rw [hz]
      refine ⟨((p ^ k * m : ℕ) : ℤ), ?_⟩
      push_cast
      ring
    rcases O_dvd_or_star_dvd hp hπ hd with ⟨z', hz'⟩ | ⟨z', hz'⟩
    · have hz'_norm : z'.norm = ((p ^ k * m : ℕ) : ℤ) := by
        have h1 : (p : ℤ) * z'.norm = (p : ℤ) * ((p ^ k * m : ℕ) : ℤ) := by
          have := congrArg Zsqrtd.norm hz'
          rw [hz, Zsqrtd.norm_mul, hπ] at this
          calc
            (p : ℤ) * z'.norm = ((p ^ (k + 1) * m : ℕ) : ℤ) := this.symm
            _ = (p : ℤ) * ((p ^ k * m : ℕ) : ℤ) := by push_cast; ring
        exact mul_left_cancel₀ (ne_of_gt hp_pos) h1
      obtain ⟨j, hj, w, hw, hrep⟩ := ih z' hz'_norm
      refine ⟨j + 1, by omega, w, hw, ?_⟩
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub, pow_succ, hz', ← hrep]
      ring
    · have hz'_norm : z'.norm = ((p ^ k * m : ℕ) : ℤ) := by
        have h1 : (p : ℤ) * z'.norm = (p : ℤ) * ((p ^ k * m : ℕ) : ℤ) := by
          have := congrArg Zsqrtd.norm hz'
          rw [hz, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπ] at this
          calc
            (p : ℤ) * z'.norm = ((p ^ (k + 1) * m : ℕ) : ℤ) := this.symm
            _ = (p : ℤ) * ((p ^ k * m : ℕ) : ℤ) := by push_cast; ring
        exact mul_left_cancel₀ (ne_of_gt hp_pos) h1
      obtain ⟨j, hj, w, hw, hrep⟩ := ih z' hz'_norm
      refine ⟨j, by omega, w, hw, ?_⟩
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ, hz', ← hrep]
      ring

private lemma sols_split_inj_lt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {π : O}
    (hπ : π.norm = (p : ℤ)) {m : ℕ} (hnd : ¬ p ∣ m) {k j1 j2 : ℕ}
    (hj12 : j1 < j2) (hj2 : j2 ≤ k) {w1 w2 : O} (hw1 : w1.norm = (m : ℤ))
    (heq : π ^ j1 * (star π) ^ (k - j1) * w1 = π ^ j2 * (star π) ^ (k - j2) * w2) :
    False := by
  let d : ℕ := j2 - j1
  have hd_pos : 1 ≤ d := by omega
  have hj2_eq : j2 = j1 + d := by omega
  have hk_eq : k - j1 = (k - j2) + d := by omega
  have hfac :
      (π ^ j1 * (star π) ^ (k - j2)) * ((star π) ^ d * w1) =
        (π ^ j1 * (star π) ^ (k - j2)) * (π ^ d * w2) := by
    calc
      (π ^ j1 * (star π) ^ (k - j2)) * ((star π) ^ d * w1)
          = π ^ j1 * ((star π) ^ (k - j2) * (star π) ^ d) * w1 := by ring
      _ = π ^ j1 * (star π) ^ ((k - j2) + d) * w1 := by rw [← pow_add]
      _ = π ^ j1 * (star π) ^ (k - j1) * w1 := by rw [← hk_eq]
      _ = π ^ j2 * (star π) ^ (k - j2) * w2 := heq
      _ = π ^ (j1 + d) * (star π) ^ (k - j2) * w2 := by rw [hj2_eq]
      _ = (π ^ j1 * π ^ d) * (star π) ^ (k - j2) * w2 := by rw [pow_add]
      _ = (π ^ j1 * (star π) ^ (k - j2)) * (π ^ d * w2) := by ring
  have hne0 : π ^ j1 * (star π) ^ (k - j2) ≠ 0 := by
    intro h0
    have hn0 : (π ^ j1 * (star π) ^ (k - j2)).norm = 0 := by rw [h0, Zsqrtd.norm_zero]
    rw [Zsqrtd.norm_mul, O_norm_pow, O_norm_pow, Zsqrtd.norm_conj, hπ] at hn0
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hpos : (0 : ℤ) < (p : ℤ) ^ j1 * (p : ℤ) ^ (k - j2) :=
      mul_pos (pow_pos hp_pos j1) (pow_pos hp_pos (k - j2))
    omega
  have hcancel : (star π) ^ d * w1 = π ^ d * w2 := O_mul_left_cancel hne0 hfac
  have hdvd : π ∣ (star π) ^ d * w1 := by
    rw [hcancel, show d = (d - 1) + 1 by omega, pow_succ]
    exact ⟨π ^ (d - 1) * w2, by ring⟩
  rcases O_euclid hp hπ hdvd with hpow | hw
  · exact O_not_dvd_pow hp hπ (O_not_dvd_star hp hp2 hπ) d hpow
  · obtain ⟨q, hq⟩ := hw
    have hm_dvd : (p : ℤ) ∣ (m : ℤ) := by
      refine ⟨q.norm, ?_⟩
      have := congrArg Zsqrtd.norm hq
      rw [hw1, Zsqrtd.norm_mul, hπ] at this
      exact this
    exact hnd (Int.ofNat_dvd.mp hm_dvd)

private lemma sols_split_pow {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 3)
    {m : ℕ} (hnd : ¬ p ∣ m) (k : ℕ) :
    (sols (p ^ k * m)).card = (k + 1) * (sols m).card := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨π, hπ⟩ := O_exists_norm_eq_prime hp hp8
  have hcard_prod : ((Finset.range (k + 1)) ×ˢ (sols m)).card = (k + 1) * (sols m).card := by
    rw [Finset.card_product, Finset.card_range]
  rw [← hcard_prod]
  symm
  refine Finset.card_bij (fun (jw : ℕ × O) _ => π ^ jw.1 * (star π) ^ (k - jw.1) * jw.2)
    ?_ ?_ ?_
  · rintro ⟨j, w⟩ hjw
    simp only [Finset.mem_product, Finset.mem_range, mem_sols] at hjw ⊢
    obtain ⟨hj, hw⟩ := hjw
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, O_norm_pow, O_norm_pow, Zsqrtd.norm_conj, hπ, hw]
    rw [← pow_add, show j + (k - j) = k by omega]
    push_cast
    rfl
  · rintro ⟨j1, w1⟩ h1 ⟨j2, w2⟩ h2 heq
    simp only [Finset.mem_product, Finset.mem_range, mem_sols] at h1 h2
    obtain ⟨hj1, hw1⟩ := h1
    obtain ⟨hj2, hw2⟩ := h2
    have hj_eq : j1 = j2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact sols_split_inj_lt hp hp2 hπ hnd hlt (by omega) hw1 heq
      · exact sols_split_inj_lt hp hp2 hπ hnd hgt (by omega) hw2 heq.symm
    subst hj_eq
    have hne0 : π ^ j1 * (star π) ^ (k - j1) ≠ 0 := by
      intro h0
      have hn0 : (π ^ j1 * (star π) ^ (k - j1)).norm = 0 := by rw [h0, Zsqrtd.norm_zero]
      rw [Zsqrtd.norm_mul, O_norm_pow, O_norm_pow, Zsqrtd.norm_conj, hπ] at hn0
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hpos : (0 : ℤ) < (p : ℤ) ^ j1 * (p : ℤ) ^ (k - j1) :=
        mul_pos (pow_pos hp_pos j1) (pow_pos hp_pos (k - j1))
      omega
    have hw_eq : w1 = w2 := O_mul_left_cancel hne0 heq
    rw [hw_eq]
  · intro z hz
    rw [mem_sols] at hz
    obtain ⟨j, hj, w, hw, hrep⟩ := sols_split_surj hp hπ m k z hz
    refine ⟨(j, w), ?_, hrep⟩
    simp only [Finset.mem_product, Finset.mem_range, mem_sols]
    exact ⟨by omega, hw⟩

private def S (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ZMod.χ₈' (d : ZMod 8)

private lemma S_one : S 1 = 1 := by
  simp [S, ZMod.χ₈'_nat_eq_if_mod_eight]

private lemma S_mul {a b : ℕ} (hc : a.Coprime b) : S (a * b) = S a * S b := by
  simp only [S]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro p1 hp1 p2 hp2 heq
    exact hc.mul_injOn_divisors (Finset.mem_coe.mpr hp1) (Finset.mem_coe.mpr hp2) heq
  · intro d hd
    obtain ⟨hdvd, hab0⟩ := Nat.mem_divisors.mp hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    let d1 : ℕ := Nat.gcd d a
    let d2 : ℕ := d / d1
    have hd1_dvd_d : d1 ∣ d := Nat.gcd_dvd_left d a
    have hd1_dvd_a : d1 ∣ a := Nat.gcd_dvd_right d a
    have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
    have hd_eq : d1 * d2 = d := Nat.mul_div_cancel' hd1_dvd_d
    have hd2_dvd_b : d2 ∣ b := by
      let a' : ℕ := a / d1
      have ha_eq : d1 * a' = a := Nat.mul_div_cancel' hd1_dvd_a
      have hd2_dvd_ab : d2 ∣ a' * b := by
        have h1 : d1 * d2 ∣ d1 * (a' * b) := by
          rw [hd_eq, ← mul_assoc, ha_eq]
          exact hdvd
        exact (mul_dvd_mul_iff_left hd1_pos.ne').mp h1
      have hcop : d2.Coprime a' := by
        rw [Nat.Coprime]
        let g : ℕ := Nat.gcd d2 a'
        have hgd : g * d1 ∣ d := by
          rw [← hd_eq, mul_comm d1 d2]
          exact mul_dvd_mul_right (Nat.gcd_dvd_left d2 a') d1
        have hga : g * d1 ∣ a := by
          rw [← ha_eq, mul_comm d1 a']
          exact mul_dvd_mul_right (Nat.gcd_dvd_right d2 a') d1
        have hgd1 : g * d1 ∣ d1 := Nat.dvd_gcd hgd hga
        have hg1 : g ∣ 1 := by
          have : g * d1 ∣ 1 * d1 := by simpa using hgd1
          exact (mul_dvd_mul_iff_right hd1_pos.ne').mp this
        exact Nat.dvd_one.mp hg1
      exact hcop.dvd_of_dvd_mul_left hd2_dvd_ab
    refine ⟨(d1, d2), ?_, hd_eq⟩
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨hd1_dvd_a, ha0⟩, ⟨hd2_dvd_b, hb0⟩⟩
  · rintro ⟨d1, d2⟩ _
    simp only [Nat.cast_mul, map_mul]

private lemma S_prime_pow_split {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) (k : ℕ) : S (p ^ k) = (k : ℤ) + 1 := by
  simp only [S]
  rw [Nat.sum_divisors_prime_pow hp]
  have hχ : ZMod.χ₈' (p : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    have hodd : p % 2 ≠ 0 := by omega
    simp [hodd, hp8]
  have hterm : ∀ j : ℕ, ZMod.χ₈' ((p ^ j : ℕ) : ZMod 8) = 1 := by
    intro j
    rw [Nat.cast_pow, map_pow, hχ, one_pow]
  simp [hterm]

private lemma S_prime_pow_inert {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) (k : ℕ) :
    S (p ^ k) = if Even k then 1 else 0 := by
  simp only [S]
  rw [Nat.sum_divisors_prime_pow hp]
  have hχ : ZMod.χ₈' (p : ZMod 8) = -1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    have hodd : p % 2 ≠ 0 := by omega
    have hnot : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
    simp [hodd, hnot]
  have hterm : ∀ j : ℕ, ZMod.χ₈' ((p ^ j : ℕ) : ZMod 8) = (-1 : ℤ) ^ j := by
    intro j
    rw [Nat.cast_pow, map_pow, hχ]
  simp_rw [hterm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have hnot : ¬ Even (k + 1) := by simp only [Nat.even_iff] at hk ⊢; omega
      have hpow : (-1 : ℤ) ^ (k + 1) = -1 := by
        obtain ⟨t, ht⟩ := hk
        rw [ht, show t + t + 1 = 2 * t + 1 by omega, pow_add, pow_mul,
          show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
        norm_num
      simp [hk, hnot, hpow]
    · have hev : Even (k + 1) := by simp only [Nat.even_iff] at hk ⊢; omega
      have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by
        obtain ⟨t, ht⟩ := hev
        rw [ht, show t + t = 2 * t by omega, pow_mul,
          show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
      simp [hk, hev, hpow]

private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → ∃ k m : ℕ, n = p ^ k * m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0
    by_cases hd : p ∣ n
    · obtain ⟨q, hq⟩ := hd
      have hq0 : q ≠ 0 := by
        intro h
        subst h
        simp at hq
        exact hn0 hq
      have hqlt : q < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨k, m, hqm, hnd⟩ := ih q hqlt hq0
      refine ⟨k + 1, m, ?_, hnd⟩
      rw [hq, hqm, pow_succ']
      ring
    · exact ⟨0, n, by simp, hd⟩

private lemma sols_card_eq_two_mul_S :
    ∀ n : ℕ, n % 2 = 1 → ((sols n).card : ℤ) = 2 * S n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hodd
    by_cases hn1 : n = 1
    · subst hn1
      rw [sols_one_card, S_one]
      norm_num
    · have hn0 : n ≠ 0 := by omega
      let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : p % 2 = 1 := by
        by_contra h
        have h2p : 2 ∣ p := by omega
        have h2n : 2 ∣ n := dvd_trans h2p hpdvd
        omega
      obtain ⟨k, m, hkm, hnd⟩ := exists_prime_pow_mul_not_dvd hp n hn0
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, pow_zero, one_mul] at hkm
        rw [hkm] at hpdvd
        exact hnd hpdvd
      have hm0 : m ≠ 0 := by
        intro h
        rw [h, mul_zero] at hkm
        exact hn0 hkm
      have hm1 : 1 ≤ m := by omega
      have hpk2 : 2 ≤ p ^ k := by
        calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
      have hm_lt : m < n := by nlinarith
      have hm_odd : m % 2 = 1 := by
        by_contra h
        have h2m : 2 ∣ m := by omega
        have h2n : 2 ∣ n := by rw [hkm]; exact dvd_mul_of_dvd_right h2m (p ^ k)
        omega
      have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
      have hS_split : S n = S (p ^ k) * S m := by rw [hkm, S_mul hcop]
      have ihm : ((sols m).card : ℤ) = 2 * S m := ih m hm_lt hm_odd
      rcases (by omega : (p % 8 = 1 ∨ p % 8 = 3) ∨ (p % 8 = 5 ∨ p % 8 = 7)) with hp_sp | hp_in
      · rw [hS_split, S_prime_pow_split hp hp_sp k, hkm, sols_split_pow hp hp_sp hnd k,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, ihm]
        ring
      · rw [hS_split, S_prime_pow_inert hp hp_in k, hkm, sols_inert_pow hp hp_in hnd k, ihm]
        ring

private lemma two_mul_triangular (z : ℕ) : 2 * Nat.triangular z = z * (z + 1) := by
  unfold Nat.triangular
  have hev : 2 ∣ z * (z + 1) := by
    rcases (by omega : z = 2 * (z / 2) ∨ z = 2 * (z / 2) + 1) with h | h
    · refine ⟨(z / 2) * (2 * (z / 2) + 1), ?_⟩
      rw [h]
      ring
    · refine ⟨(2 * (z / 2) + 1) * (z / 2 + 1), ?_⟩
      rw [h]
      ring
  exact Nat.mul_div_cancel' hev

private def solsPos (N : ℕ) : Finset O :=
  (sols N).filter (fun z => 0 < z.re)

private lemma sols_card_eq_two_mul_solsPos (m : ℕ) :
    (sols (8 * m + 1)).card = 2 * (solsPos (8 * m + 1)).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := sols (8 * m + 1)) (fun z : O => 0 < z.re)
  have hneg : ((sols (8 * m + 1)).filter (fun z : O => ¬ 0 < z.re)).card =
      (solsPos (8 * m + 1)).card := by
    symm
    refine Finset.card_bij (fun z _ => -z) ?_ ?_ ?_
    · intro z hz
      simp only [solsPos, Finset.mem_filter, mem_sols] at hz ⊢
      exact ⟨by rw [Zsqrtd.norm_neg]; exact hz.1, by simp; omega⟩
    · intro z1 _ z2 _ heq
      exact neg_injective heq
    · intro w hw
      simp only [Finset.mem_filter, mem_sols] at hw
      have hre_ne : w.re ≠ 0 := by
        intro h0
        have hn := hw.1
        rw [O_norm_eq, h0] at hn
        push_cast at hn
        simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hn
        omega
      refine ⟨-w, ?_, neg_neg w⟩
      simp only [solsPos, Finset.mem_filter, mem_sols]
      exact ⟨by rw [Zsqrtd.norm_neg]; exact hw.1, by simp; omega⟩
  dsimp only [solsPos] at hneg ⊢
  omega

private def pairsAll (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    (fun p => p.1 ^ 2 + Nat.triangular p.2 = m)

private def pairsPos (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.Ico 1 (m + 1))).filter
    (fun p => p.1 ^ 2 + Nat.triangular p.2 = m)

private lemma pairsPos_card_eq_sum (m : ℕ) :
    (pairsPos m).card =
      ∑ y ∈ Finset.range (m + 1), ∑ z ∈ Finset.Ico 1 (m + 1),
        if y ^ 2 + Nat.triangular z = m then 1 else 0 := by
  rw [pairsPos, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private lemma pairsAll_card_eq (m : ℕ) :
    (pairsAll m).card = (pairsPos m).card + (if IsSquare m then 1 else 0) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := pairsAll m) (fun p : ℕ × ℕ => p.2 = 0)
  have hpos : (pairsAll m).filter (fun p : ℕ × ℕ => ¬ p.2 = 0) = pairsPos m := by
    ext ⟨y, z⟩
    simp only [pairsAll, pairsPos, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨hy, hz⟩, heq⟩, hz0⟩
      exact ⟨⟨hy, by omega, hz⟩, heq⟩
    · rintro ⟨⟨hy, hz1, hz2⟩, heq⟩
      exact ⟨⟨⟨hy, hz2⟩, heq⟩, by omega⟩
  have hzero : ((pairsAll m).filter (fun p : ℕ × ℕ => p.2 = 0)).card =
      if IsSquare m then 1 else 0 := by
    by_cases hsq : IsSquare m
    · rw [if_pos hsq]
      obtain ⟨r, hr⟩ := hsq
      have hset : (pairsAll m).filter (fun p : ℕ × ℕ => p.2 = 0) = {(r, 0)} := by
        ext ⟨y, z⟩
        simp only [pairsAll, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, heq⟩, hz0⟩
          subst hz0
          rw [Nat.triangular_zero, add_zero, hr, sq] at heq
          have hyr : y = r := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          exact ⟨hyr, rfl⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨⟨?_, by omega⟩, ?_⟩, rfl⟩
          · have hrle : r ≤ r * r := Nat.le_mul_self r
            omega
          · rw [Nat.triangular_zero, add_zero, sq, hr]
      rw [hset, Finset.card_singleton]
    · rw [if_neg hsq]
      by_contra hne
      obtain ⟨⟨y, z⟩, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      simp only [pairsAll, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
      have hz0 : z = 0 := hmem.2
      have heq := hmem.1.2
      rw [hz0, Nat.triangular_zero, add_zero, sq] at heq
      exact hsq ⟨y, heq.symm⟩
  rw [hpos, hzero] at hpart
  omega

private lemma norm_from_yz (y z : ℕ) :
    ((⟨2 * (z : ℤ) + 1, 2 * (y : ℤ)⟩ : O)).norm =
      8 * ((y : ℤ) ^ 2 + (Nat.triangular z : ℤ)) + 1 := by
  rw [O_norm_eq]
  have ht : (2 : ℤ) * (Nat.triangular z : ℤ) = (z : ℤ) * ((z : ℤ) + 1) := by
    exact_mod_cast two_mul_triangular z
  dsimp only
  linarith [show (2 * (z : ℤ) + 1) ^ 2 + 2 * (2 * (y : ℤ)) ^ 2 =
    8 * (y : ℤ) ^ 2 + 4 * ((z : ℤ) * ((z : ℤ) + 1)) + 1 by ring]

private lemma extract_yz_of_solsPos {m : ℕ} {w : O} (hw : w ∈ solsPos (8 * m + 1))
    (him_nonneg : 0 ≤ w.im) :
    ∃ y z : ℕ, w = ⟨2 * (z : ℤ) + 1, 2 * (y : ℤ)⟩ ∧ y ^ 2 + Nat.triangular z = m ∧
      y < m + 1 ∧ z < m + 1 := by
  simp only [solsPos, Finset.mem_filter, mem_sols] at hw
  have hnorm : w.re ^ 2 + 2 * w.im ^ 2 = 8 * (m : ℤ) + 1 := by
    have := hw.1
    rw [O_norm_eq] at this
    push_cast at this
    exact this
  have hre_odd : w.re % 2 = 1 := by
    by_contra h
    have hev : w.re = 2 * (w.re / 2) := by omega
    have hmod : (w.re ^ 2 + 2 * w.im ^ 2) % 2 = 0 := by
      rw [hev]
      have hfac : (2 * (w.re / 2)) ^ 2 + 2 * w.im ^ 2 =
          2 * (2 * (w.re / 2) ^ 2 + w.im ^ 2) := by ring
      rw [hfac]
      omega
    omega
  let z : ℕ := (w.re / 2).toNat
  have hz_cast : (z : ℤ) = w.re / 2 := Int.toNat_of_nonneg (by omega)
  have hre_eq : w.re = 2 * (z : ℤ) + 1 := by omega
  have ht : (2 : ℤ) * (Nat.triangular z : ℤ) = (z : ℤ) * ((z : ℤ) + 1) := by
    exact_mod_cast two_mul_triangular z
  have him_sq : w.im ^ 2 = 4 * ((m : ℤ) - (Nat.triangular z : ℤ)) := by
    rw [hre_eq] at hnorm
    linarith [show (2 * (z : ℤ) + 1) ^ 2 = 4 * ((z : ℤ) * ((z : ℤ) + 1)) + 1 by ring]
  have him_even : w.im % 2 = 0 := by
    by_contra h
    have hodd : w.im = 2 * (w.im / 2) + 1 := by omega
    have hmod : w.im ^ 2 % 2 = 1 := by
      rw [hodd]
      have hfac : (2 * (w.im / 2) + 1) ^ 2 =
          2 * (2 * (w.im / 2) ^ 2 + 2 * (w.im / 2)) + 1 := by ring
      rw [hfac]
      omega
    omega
  let y : ℕ := (w.im / 2).toNat
  have hy_cast : (y : ℤ) = w.im / 2 := Int.toNat_of_nonneg (by omega)
  have him_eq : w.im = 2 * (y : ℤ) := by omega
  have hw_eq : w = ⟨2 * (z : ℤ) + 1, 2 * (y : ℤ)⟩ := by
    ext
    · exact hre_eq
    · exact him_eq
  have hyz_int : (y : ℤ) ^ 2 + (Nat.triangular z : ℤ) = (m : ℤ) := by
    have h8 : 8 * ((y : ℤ) ^ 2 + (Nat.triangular z : ℤ)) + 1 = 8 * (m : ℤ) + 1 := by
      rw [← norm_from_yz y z, ← hw_eq, hw.1]
      push_cast
      rfl
    omega
  have hyz : y ^ 2 + Nat.triangular z = m := by exact_mod_cast hyz_int
  have hy_le : y ≤ y ^ 2 := Nat.le_self_pow (by decide) y
  have hz_le : z ≤ Nat.triangular z := OMA.R_OeisA262813_conjecture_2_R2.le_triangular_index z
  exact ⟨y, z, hw_eq, hyz, by omega, by omega⟩

private lemma solsPos_bridge (m : ℕ) :
    (solsPos (8 * m + 1)).card + (if IsSquare (8 * m + 1) then 1 else 0) =
      2 * (pairsAll m).card := by
  let S0 : Finset O := (solsPos (8 * m + 1)).filter (fun w => w.im = 0)
  let Snz : Finset O := (solsPos (8 * m + 1)).filter (fun w => ¬ w.im = 0)
  let Spos : Finset O := Snz.filter (fun w => 0 < w.im)
  let Sneg : Finset O := Snz.filter (fun w => ¬ 0 < w.im)
  let A0 : Finset (ℕ × ℕ) := (pairsAll m).filter (fun p => p.1 = 0)
  let A1 : Finset (ℕ × ℕ) := (pairsAll m).filter (fun p => ¬ p.1 = 0)
  have hS_part : S0.card + Snz.card = (solsPos (8 * m + 1)).card :=
    Finset.card_filter_add_card_filter_not (s := solsPos (8 * m + 1)) (fun w : O => w.im = 0)
  have hSnz_part : Spos.card + Sneg.card = Snz.card :=
    Finset.card_filter_add_card_filter_not (s := Snz) (fun w : O => 0 < w.im)
  have hA_part : A0.card + A1.card = (pairsAll m).card :=
    Finset.card_filter_add_card_filter_not (s := pairsAll m) (fun p : ℕ × ℕ => p.1 = 0)
  have hSneg_eq : Sneg.card = Spos.card := by
    symm
    refine Finset.card_bij (fun w _ => star w) ?_ ?_ ?_
    · intro w hw
      simp only [Spos, Sneg, Snz, solsPos, Finset.mem_filter, mem_sols] at hw ⊢
      exact ⟨⟨⟨by rw [Zsqrtd.norm_conj]; exact hw.1.1.1, by simp [hw.1.1.2]⟩,
        by simp; omega⟩, by simp; omega⟩
    · intro w1 _ w2 _ heq
      have h := congrArg star heq
      simpa using h
    · intro w hw
      simp only [Spos, Sneg, Snz, solsPos, Finset.mem_filter, mem_sols] at hw
      refine ⟨star w, ?_, star_star w⟩
      simp only [Spos, Snz, solsPos, Finset.mem_filter, mem_sols]
      exact ⟨⟨⟨by rw [Zsqrtd.norm_conj]; exact hw.1.1.1, by simp [hw.1.1.2]⟩,
        by simp; omega⟩, by simp; omega⟩
  have hSpos_eq : Spos.card = A1.card := by
    symm
    refine Finset.card_bij
      (fun (p : ℕ × ℕ) _ => (⟨2 * (p.2 : ℤ) + 1, 2 * (p.1 : ℤ)⟩ : O)) ?_ ?_ ?_
    · rintro ⟨y, z⟩ hp
      simp only [A1, pairsAll, Spos, Snz, solsPos, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, mem_sols] at hp ⊢
      refine ⟨⟨⟨?_, by omega⟩, by omega⟩, by omega⟩
      rw [norm_from_yz y z]
      have hyz : (y : ℤ) ^ 2 + (Nat.triangular z : ℤ) = (m : ℤ) := by exact_mod_cast hp.1.2
      rw [hyz]
      push_cast
      rfl
    · rintro ⟨y1, z1⟩ _ ⟨y2, z2⟩ _ heq
      have hre := congrArg Zsqrtd.re heq
      have him := congrArg Zsqrtd.im heq
      dsimp only at hre him
      exact Prod.ext (by omega) (by omega)
    · intro w hw
      simp only [Spos, Snz, Finset.mem_filter] at hw
      obtain ⟨y, z, hw_eq, hyz, hylt, hzlt⟩ := extract_yz_of_solsPos hw.1.1 (by omega)
      have hy_ne : y ≠ 0 := by
        intro hy0
        have him := congrArg Zsqrtd.im hw_eq
        rw [hy0] at him
        dsimp only at him
        omega
      refine ⟨(y, z), ?_, hw_eq.symm⟩
      simp only [A1, pairsAll, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hylt, hzlt⟩, hyz⟩, hy_ne⟩
  have hS0_eq_A0 : S0.card = A0.card := by
    symm
    refine Finset.card_bij
      (fun (p : ℕ × ℕ) _ => (⟨2 * (p.2 : ℤ) + 1, 0⟩ : O)) ?_ ?_ ?_
    · rintro ⟨y, z⟩ hp
      simp only [A0, pairsAll, S0, solsPos, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, mem_sols] at hp ⊢
      refine ⟨⟨?_, by omega⟩, rfl⟩
      have h0 : (⟨2 * (z : ℤ) + 1, 0⟩ : O).norm = 8 * (Nat.triangular z : ℤ) + 1 := by
        simpa using norm_from_yz 0 z
      rw [h0]
      have hz_eq : Nat.triangular z = m := by
        have := hp.1.2
        rw [hp.2] at this
        simpa using this
      rw [hz_eq]
      push_cast
      rfl
    · rintro ⟨y1, z1⟩ h1 ⟨y2, z2⟩ h2 heq
      simp only [A0, Finset.mem_filter] at h1 h2
      have hre := congrArg Zsqrtd.re heq
      dsimp only at hre
      exact Prod.ext (by omega) (by omega)
    · intro w hw
      simp only [S0, Finset.mem_filter] at hw
      obtain ⟨y, z, hw_eq, hyz, hylt, hzlt⟩ := extract_yz_of_solsPos hw.1 (by omega)
      have hy0 : y = 0 := by
        have him := congrArg Zsqrtd.im hw_eq
        dsimp only at him
        omega
      refine ⟨(0, z), ?_, ?_⟩
      · simp only [A0, pairsAll, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, hzlt⟩, by rw [← hy0]; exact hyz⟩, rfl⟩
      · rw [hw_eq, hy0]
        simp
  have hS0_eq_sq : S0.card = if IsSquare (8 * m + 1) then 1 else 0 := by
    by_cases hsq : IsSquare (8 * m + 1)
    · rw [if_pos hsq]
      obtain ⟨r, hr⟩ := hsq
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0] at hr
        omega
      have hset : S0 = {⟨(r : ℤ), 0⟩} := by
        ext w
        simp only [S0, solsPos, Finset.mem_filter, mem_sols, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hnorm, hre_pos⟩, him0⟩
          rw [O_norm_eq, him0] at hnorm
          have hsq_eq : w.re * w.re = (r : ℤ) * (r : ℤ) := by
            have hr' : ((8 * m + 1 : ℕ) : ℤ) = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
            linarith [show w.re ^ 2 + 2 * 0 ^ 2 = w.re * w.re by ring]
          have hre_eq : w.re = (r : ℤ) := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          ext
          · exact hre_eq
          · exact him0
        · rintro rfl
          refine ⟨⟨?_, by dsimp only; omega⟩, rfl⟩
          rw [O_norm_eq]
          dsimp only
          have hr' : ((8 * m + 1 : ℕ) : ℤ) = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
          linarith [show (r : ℤ) ^ 2 + 2 * 0 ^ 2 = (r : ℤ) * (r : ℤ) by ring]
      rw [hset, Finset.card_singleton]
    · rw [if_neg hsq]
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      simp only [S0, solsPos, Finset.mem_filter, mem_sols] at hw
      obtain ⟨⟨hnorm, hre_pos⟩, him0⟩ := hw
      rw [O_norm_eq, him0] at hnorm
      let r : ℕ := w.re.toNat
      have hr_cast : (r : ℤ) = w.re := Int.toNat_of_nonneg (by omega)
      have hr_eq : ((8 * m + 1 : ℕ) : ℤ) = ((r * r : ℕ) : ℤ) := by
        push_cast
        rw [hr_cast]
        linarith [show w.re ^ 2 + 2 * 0 ^ 2 = w.re * w.re by ring]
      exact hsq ⟨r, by exact_mod_cast hr_eq⟩
  omega

private theorem main_H1 : OMA.R_OeisA262813_conjecture_2_R2.H1 := by
  intro m
  have hS : ((sols (8 * m + 1)).card : ℤ) = 2 * S (8 * m + 1) :=
    sols_card_eq_two_mul_S (8 * m + 1) (by omega)
  have hpos_card : ((solsPos (8 * m + 1)).card : ℤ) = S (8 * m + 1) := by
    have h2 : ((sols (8 * m + 1)).card : ℤ) = 2 * ((solsPos (8 * m + 1)).card : ℤ) := by
      exact_mod_cast sols_card_eq_two_mul_solsPos m
    omega
  have hbridge : ((solsPos (8 * m + 1)).card : ℤ) +
      ((if IsSquare (8 * m + 1) then (1 : ℕ) else 0 : ℕ) : ℤ) =
      2 * ((pairsAll m).card : ℤ) := by
    exact_mod_cast solsPos_bridge m
  have hall : ((pairsAll m).card : ℤ) =
      ((pairsPos m).card : ℤ) + ((if IsSquare m then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    exact_mod_cast pairsAll_card_eq m
  rw [← pairsPos_card_eq_sum m]
  change (2 : ℤ) * ((pairsPos m).card : ℤ) = S (8 * m + 1) + _ - 2 * _
  by_cases hsq1 : IsSquare (8 * m + 1) <;> by_cases hsq2 : IsSquare m
  · simp only [if_pos hsq1, if_pos hsq2, Nat.cast_one] at hbridge hall ⊢
    omega
  · simp only [if_pos hsq1, if_neg hsq2, Nat.cast_one, Nat.cast_zero] at hbridge hall ⊢
    omega
  · simp only [if_neg hsq1, if_pos hsq2, Nat.cast_one, Nat.cast_zero] at hbridge hall ⊢
    omega
  · simp only [if_neg hsq1, if_neg hsq2, Nat.cast_zero] at hbridge hall ⊢
    omega

end OeisA262813R2H1

theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R2.H1 :=
  OeisA262813R2H1.main_H1
