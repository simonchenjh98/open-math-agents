import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1

namespace OMA.Buchi_M5_R1_H2_R1_H2

private def isQRMask (m mask v : Nat) : Bool :=
  (mask / 2 ^ (v % m)) % 2 == 1

private lemma isQRMask_sq {m mask : Nat} (hm : 0 < m)
    (hcheck : ∀ r : Fin m, isQRMask m mask (r.val * r.val) = true) (y : Nat) :
    isQRMask m mask (y * y) = true := by
  have hmod : (y * y) % m = ((y % m) * (y % m)) % m := Nat.mul_mod y y m
  unfold isQRMask at hcheck ⊢
  rw [hmod]
  exact hcheck ⟨y % m, Nat.mod_lt y hm⟩

private def notSqMod (v : Nat) : Bool :=
  !isQRMask 64 144680414395695635 v ||
  !isQRMask 9 147 v ||
  !isQRMask 5 19 v ||
  !isQRMask 7 23 v ||
  !isQRMask 11 571 v ||
  !isQRMask 13 5659 v ||
  !isQRMask 17 107287 v ||
  !isQRMask 19 199411 v ||
  !isQRMask 23 340831 v

private lemma notSqMod_sound {v : Nat} (h : notSqMod v = true) : ∀ y : Nat, y * y ≠ v := by
  intro y hy
  subst hy
  have h64 : isQRMask 64 144680414395695635 (y * y) = true :=
    isQRMask_sq (by omega) (by decide +kernel) y
  have h9 : isQRMask 9 147 (y * y) = true := isQRMask_sq (by omega) (by decide) y
  have h5 : isQRMask 5 19 (y * y) = true := isQRMask_sq (by omega) (by decide) y
  have h7 : isQRMask 7 23 (y * y) = true := isQRMask_sq (by omega) (by decide) y
  have h11 : isQRMask 11 571 (y * y) = true := isQRMask_sq (by omega) (by decide) y
  have h13 : isQRMask 13 5659 (y * y) = true := isQRMask_sq (by omega) (by decide) y
  have h17 : isQRMask 17 107287 (y * y) = true := isQRMask_sq (by omega) (by decide) y
  have h19 : isQRMask 19 199411 (y * y) = true := isQRMask_sq (by omega) (by decide) y
  have h23 : isQRMask 23 340831 (y * y) = true := isQRMask_sq (by omega) (by decide) y
  unfold notSqMod at h
  simp only [h64, h9, h5, h7, h11, h13, h17, h19, h23,
    Bool.not_true, Bool.or_false, Bool.false_or] at h
  exact Bool.noConfusion h

private def checkGap (v : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then
      decide (lo * lo < v) && decide (v < hi * hi)
    else
      let mid := (lo + hi) / 2
      if mid * mid < v then checkGap v fuel mid hi
      else if v < mid * mid then checkGap v fuel lo mid
      else false

private lemma checkGap_sound (v : Nat) :
    ∀ (fuel lo hi : Nat), checkGap v fuel lo hi = true → ∀ y : Nat, y * y ≠ v
  | 0, _, _, h => by simp [checkGap] at h
  | fuel + 1, lo, hi, h => by
    unfold checkGap at h
    by_cases hle : hi ≤ lo + 1
    · simp only [hle, ↓reduceIte, Bool.and_eq_true, decide_eq_true_iff] at h
      intro y hy
      rcases Nat.le_or_gt y lo with hylo | hgt
      · have hsq : y * y ≤ lo * lo := Nat.mul_le_mul hylo hylo
        omega
      · have hhi : hi ≤ y := by omega
        have hsq : hi * hi ≤ y * y := Nat.mul_le_mul hhi hhi
        omega
    · simp only [hle, ↓reduceIte] at h
      by_cases h1 : ((lo + hi) / 2) * ((lo + hi) / 2) < v
      · simp only [h1, ↓reduceIte] at h
        exact checkGap_sound v fuel ((lo + hi) / 2) hi h
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : v < ((lo + hi) / 2) * ((lo + hi) / 2)
        · simp only [h2, ↓reduceIte] at h
          exact checkGap_sound v fuel lo ((lo + hi) / 2) h
        · simp only [h2, ↓reduceIte] at h
          exact Bool.noConfusion h

private def pairRefuted (k c : Nat) : Bool :=
  let s := 2 * k + 1
  let m := 2 * k * (k + 1)
  if m % c = 0 then
    let y2 := m / c - c
    let y3 := y2 + s + 2 * c
    if 2 * y2 * y2 + 2 < y3 * y3 then true
    else if 3 * y2 * y2 + 6 < 2 * y3 * y3 then true
    else
      let v1 := 2 * y2 * y2 + 2 - y3 * y3
      let v0 := 3 * y2 * y2 + 6 - 2 * y3 * y3
      (notSqMod v1 || notSqMod v0) ||
        (checkGap v1 21 0 1048576 || checkGap v0 21 0 1048576)
  else true

private lemma pairRefuted_sound {k c y0 y1 y2 y3 : Nat}
    (h : pairRefuted k c = true)
    (hmod : (2 * k * (k + 1)) % c = 0)
    (hy2 : y2 = (2 * k * (k + 1)) / c - c)
    (hy3 : y3 = y2 + (2 * k + 1) + 2 * c)
    (hv1 : y1 * y1 + y3 * y3 = 2 * y2 * y2 + 2)
    (hv0 : y0 * y0 + 2 * y3 * y3 = 3 * y2 * y2 + 6) : False := by
  unfold pairRefuted at h
  dsimp only at h
  simp only [hmod, ↓reduceIte] at h
  rw [← hy2, ← hy3] at h
  have h1 : ¬ (2 * y2 * y2 + 2 < y3 * y3) := by omega
  have h2 : ¬ (3 * y2 * y2 + 6 < 2 * y3 * y3) := by omega
  simp only [h1, h2, ↓reduceIte, Bool.or_eq_true] at h
  rcases h with (hm1 | hm0) | (hg1 | hg0)
  · exact notSqMod_sound hm1 y1 (by omega)
  · exact notSqMod_sound hm0 y0 (by omega)
  · exact checkGap_sound _ 21 0 1048576 hg1 y1 (by omega)
  · exact checkGap_sound _ 21 0 1048576 hg0 y0 (by omega)

private def checkCUp (k : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, c =>
    let s := 2 * k + 1
    if s * s - 1 < 18 * c * c + 8 * s * c + 2 * c then true
    else pairRefuted k c && checkCUp k fuel (c + 1)

private lemma checkCUp_sound (k : Nat) :
    ∀ (fuel c0 c : Nat), checkCUp k fuel c0 = true →
      c0 ≤ c → c < c0 + fuel →
      18 * c * c + 8 * (2 * k + 1) * c + 2 * c ≤ (2 * k + 1) * (2 * k + 1) - 1 →
      pairRefuted k c = true
  | 0, _, _, _, hle, hlt, _ => by omega
  | fuel + 1, c0, c, h, hle, hlt, hbound => by
    unfold checkCUp at h
    dsimp only at h
    have hnot : ¬ ((2 * k + 1) * (2 * k + 1) - 1 <
        18 * c0 * c0 + 8 * (2 * k + 1) * c0 + 2 * c0) := by
      have h1 : 18 * c0 * c0 ≤ 18 * c * c :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 18 hle) hle
      have h2 : 8 * (2 * k + 1) * c0 ≤ 8 * (2 * k + 1) * c :=
        Nat.mul_le_mul_left (8 * (2 * k + 1)) hle
      omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact h.1
    · exact checkCUp_sound k fuel (c0 + 1) c h.2 (by omega) (by omega) hbound

private def checkRange (k0 : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => checkCUp (k0 + len) 105 1 && checkRange k0 len

private lemma checkRange_sound (k0 : Nat) :
    ∀ (len k : Nat), checkRange k0 len = true → k0 ≤ k → k < k0 + len →
      checkCUp k 105 1 = true
  | 0, _, _, _, hlt => by omega
  | len + 1, k, h, hle, hlt => by
    unfold checkRange at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · exact h.1
    · exact checkRange_sound k0 len k h.2 hle hlt'

private lemma chunk_01 : checkRange 1 32 = true := by decide +kernel
private lemma chunk_02 : checkRange 33 32 = true := by decide +kernel
private lemma chunk_03 : checkRange 65 32 = true := by decide +kernel
private lemma chunk_04 : checkRange 97 32 = true := by decide +kernel
private lemma chunk_05 : checkRange 129 32 = true := by decide +kernel
private lemma chunk_06 : checkRange 161 32 = true := by decide +kernel
private lemma chunk_07 : checkRange 193 32 = true := by decide +kernel
private lemma chunk_08 : checkRange 225 32 = true := by decide +kernel
private lemma chunk_09 : checkRange 257 32 = true := by decide +kernel
private lemma chunk_10 : checkRange 289 32 = true := by decide +kernel
private lemma chunk_11 : checkRange 321 32 = true := by decide +kernel
private lemma chunk_12 : checkRange 353 32 = true := by decide +kernel
private lemma chunk_13 : checkRange 385 32 = true := by decide +kernel
private lemma chunk_14 : checkRange 417 32 = true := by decide +kernel
private lemma chunk_15 : checkRange 449 32 = true := by decide +kernel
private lemma chunk_16 : checkRange 481 31 = true := by decide +kernel

private lemma check_all_k {k : Nat} (hk1 : 1 ≤ k) (hk511 : k ≤ 511) :
    checkCUp k 105 1 = true := by
  by_cases h1 : k < 33
  · exact checkRange_sound 1 32 k chunk_01 (by omega) (by omega)
  by_cases h2 : k < 65
  · exact checkRange_sound 33 32 k chunk_02 (by omega) (by omega)
  by_cases h3 : k < 97
  · exact checkRange_sound 65 32 k chunk_03 (by omega) (by omega)
  by_cases h4 : k < 129
  · exact checkRange_sound 97 32 k chunk_04 (by omega) (by omega)
  by_cases h5 : k < 161
  · exact checkRange_sound 129 32 k chunk_05 (by omega) (by omega)
  by_cases h6 : k < 193
  · exact checkRange_sound 161 32 k chunk_06 (by omega) (by omega)
  by_cases h7 : k < 225
  · exact checkRange_sound 193 32 k chunk_07 (by omega) (by omega)
  by_cases h8 : k < 257
  · exact checkRange_sound 225 32 k chunk_08 (by omega) (by omega)
  by_cases h9 : k < 289
  · exact checkRange_sound 257 32 k chunk_09 (by omega) (by omega)
  by_cases h10 : k < 321
  · exact checkRange_sound 289 32 k chunk_10 (by omega) (by omega)
  by_cases h11 : k < 353
  · exact checkRange_sound 321 32 k chunk_11 (by omega) (by omega)
  by_cases h12 : k < 385
  · exact checkRange_sound 353 32 k chunk_12 (by omega) (by omega)
  by_cases h13 : k < 417
  · exact checkRange_sound 385 32 k chunk_13 (by omega) (by omega)
  by_cases h14 : k < 449
  · exact checkRange_sound 417 32 k chunk_14 (by omega) (by omega)
  by_cases h15 : k < 481
  · exact checkRange_sound 449 32 k chunk_15 (by omega) (by omega)
  exact checkRange_sound 481 31 k chunk_16 (by omega) (by omega)

private lemma h2_proof : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H2 := by
  intro y0 y1 y2 y3 y4 hy0 hy1 hy2 e0 e1 e2 hs3 hs1023 hsr
  let s : ℤ := y4 - y3
  let r : ℤ := y3 - y2
  have hgap : 2 * y3 * (r - s) = r ^ 2 + s ^ 2 - 2 := by
    have hy4eq : y4 = y3 + s := by omega
    have hy2eq : y2 = y3 - r := by omega
    nlinarith [e2, hy4eq, hy2eq]
  have hrs_even : (r - s) % 2 = 0 := by
    have hmod : (r ^ 2 + s ^ 2 - 2) % 2 = 0 := by
      rw [← hgap, mul_assoc]
      omega
    have hsq : ((r - s) ^ 2) % 2 = 0 := by
      have : (r - s) ^ 2 = (r ^ 2 + s ^ 2 - 2) + 2 * (1 - r * s) := by ring
      omega
    by_contra hne
    have h1 : (r - s) % 2 = 1 := by omega
    have hdiv := Int.mul_ediv_add_emod (r - s) 2
    have hlin : r - s = 2 * ((r - s) / 2) + 1 := by omega
    have hodd : (r - s) ^ 2 = 2 * (2 * ((r - s) / 2) ^ 2 + 2 * ((r - s) / 2)) + 1 := by
      rw [hlin]
      ring
    omega
  obtain ⟨c, hrc⟩ : ∃ c : ℤ, r = s + 2 * c := ⟨(r - s) / 2, by omega⟩
  have hc1 : 1 ≤ c := by omega
  have hcy3 : 2 * c * y3 = s ^ 2 + 2 * c * s + 2 * c ^ 2 - 1 := by
    nlinarith [hgap, hrc]
  have hs_odd : s % 2 = 1 := by
    by_contra hne
    have h0 : s % 2 = 0 := by omega
    have hdiv := Int.mul_ediv_add_emod s 2
    have hs2 : s = 2 * (s / 2) := by omega
    have hsq : s ^ 2 = 2 * (2 * (s / 2) ^ 2) := by
      rw [hs2]
      ring
    have hpar : s ^ 2 - 1 = 2 * (c * y3 - c * s - c ^ 2) := by linarith [hcy3]
    omega
  obtain ⟨k, hsk⟩ : ∃ k : ℤ, s = 2 * k + 1 := ⟨(s - 1) / 2, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hk511 : k ≤ 511 := by omega
  have hcy2 : 2 * c * y2 = s ^ 2 - 1 - 2 * c ^ 2 := by
    have hy2eq : y2 = y3 - s - 2 * c := by omega
    nlinarith [hcy3, hy2eq]
  have hdiv_eq : c * (y2 + c) = 2 * k * (k + 1) := by
    nlinarith [hcy2, hsk]
  have hv1Z : y1 ^ 2 + y3 ^ 2 = 2 * y2 ^ 2 + 2 := by linarith [e1]
  have hv0Z : y0 ^ 2 + 2 * y3 ^ 2 = 3 * y2 ^ 2 + 6 := by linarith [e0, e1]
  have hy2_lb : 4 * r + 1 ≤ y2 := by
    by_contra hlt
    have hle : y2 ≤ 4 * r := by omega
    have hr5 : 5 ≤ r := by omega
    have hnonneg : 0 ≤ 3 * y2 ^ 2 - 2 * y3 ^ 2 + 6 := by nlinarith [hv0Z]
    have hy3r : y3 = y2 + r := by omega
    have hrew : 3 * y2 ^ 2 - 2 * (y2 + r) ^ 2 + 6 = (y2 - 2 * r) ^ 2 - 6 * r ^ 2 + 6 := by ring
    rw [hy3r, hrew] at hnonneg
    have hmid : (y2 - 2 * r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith [hy2, hle]
    nlinarith [hnonneg, hmid, hr5]
  have hboundZ : 18 * c ^ 2 + 8 * s * c + 2 * c ≤ s ^ 2 - 1 := by
    have hmul : 2 * c * (4 * (s + 2 * c) + 1) ≤ 2 * c * y2 := by
      nlinarith [hc1, hy2_lb, hrc]
    linarith [hmul, hcy2]
  have hc104 : c ≤ 104 := by
    by_contra hgt
    have hc105 : 105 ≤ c := by omega
    have hquad : 0 ≤ (1023 - s) * (s + 183) := by nlinarith [hs3, hs1023]
    nlinarith [hboundZ, hc105, hs3, hs1023, hquad]
  have hy3_eqZ : y3 = y2 + (2 * k + 1) + 2 * c := by omega
  have hboundZ_add : 18 * c * c + 8 * (2 * k + 1) * c + 2 * c + 1 ≤
      (2 * k + 1) * (2 * k + 1) := by
    nlinarith [hboundZ, hsk]
  have hy3_nonneg : 0 ≤ y3 := by omega
  let kN : ℕ := k.toNat
  let cN : ℕ := c.toNat
  let y0N : ℕ := y0.toNat
  let y1N : ℕ := y1.toNat
  let y2N : ℕ := y2.toNat
  let y3N : ℕ := y3.toNat
  have hkN : (kN : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hcN : (cN : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hy0N : (y0N : ℤ) = y0 := Int.toNat_of_nonneg hy0
  have hy1N : (y1N : ℤ) = y1 := Int.toNat_of_nonneg hy1
  have hy2N : (y2N : ℤ) = y2 := Int.toNat_of_nonneg hy2
  have hy3N : (y3N : ℤ) = y3 := Int.toNat_of_nonneg hy3_nonneg
  have hk1N : 1 ≤ kN := by omega
  have hk511N : kN ≤ 511 := by omega
  have hc1N : 1 ≤ cN := by omega
  have hc104N : cN ≤ 104 := by omega
  have hdivN : cN * (y2N + cN) = 2 * kN * (kN + 1) := by
    rw [← hcN, ← hy2N, ← hkN] at hdiv_eq
    exact_mod_cast hdiv_eq
  have hmodN : (2 * kN * (kN + 1)) % cN = 0 := by
    rw [← hdivN]
    exact Nat.mul_mod_right cN (y2N + cN)
  have hy2N_eq : y2N = (2 * kN * (kN + 1)) / cN - cN := by
    rw [← hdivN, Nat.mul_div_cancel_left _ (by omega : 0 < cN)]
    omega
  have hy3N_eq : y3N = y2N + (2 * kN + 1) + 2 * cN := by omega
  have hv1N : y1N * y1N + y3N * y3N = 2 * y2N * y2N + 2 := by
    rw [← hy1N, ← hy3N, ← hy2N] at hv1Z
    have h : y1N ^ 2 + y3N ^ 2 = 2 * y2N ^ 2 + 2 := by exact_mod_cast hv1Z
    nlinarith [h]
  have hv0N : y0N * y0N + 2 * y3N * y3N = 3 * y2N * y2N + 6 := by
    rw [← hy0N, ← hy3N, ← hy2N] at hv0Z
    have h : y0N ^ 2 + 2 * y3N ^ 2 = 3 * y2N ^ 2 + 6 := by exact_mod_cast hv0Z
    nlinarith [h]
  have hboundN : 18 * cN * cN + 8 * (2 * kN + 1) * cN + 2 * cN ≤
      (2 * kN + 1) * (2 * kN + 1) - 1 := by
    rw [← hcN, ← hkN] at hboundZ_add
    have h : 18 * cN * cN + 8 * (2 * kN + 1) * cN + 2 * cN + 1 ≤
        (2 * kN + 1) * (2 * kN + 1) := by exact_mod_cast hboundZ_add
    omega
  have hck := check_all_k hk1N hk511N
  have hpr := checkCUp_sound kN 105 1 cN hck hc1N (by omega) hboundN
  exact pairRefuted_sound hpr hmodN hy2N_eq hy3N_eq hv1N hv0N

end OMA.Buchi_M5_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H2 :=
  OMA.Buchi_M5_R1_H2_R1_H2.h2_proof
