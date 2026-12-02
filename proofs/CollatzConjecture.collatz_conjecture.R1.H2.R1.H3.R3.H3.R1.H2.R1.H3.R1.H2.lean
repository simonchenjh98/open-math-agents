import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.CollatzH2

open CollatzConjecture

private lemma collatzStep_even {x : ℕ} (hx : x % 2 = 0) : collatzStep x = x / 2 := by
  unfold collatzStep
  rw [if_pos (Nat.even_iff.mpr hx)]

private lemma collatzStep_odd {x : ℕ} (hx : x % 2 ≠ 0) : collatzStep x = 3 * x + 1 := by
  unfold collatzStep
  have hodd : ¬ Even x := by
    rw [Nat.even_iff]
    exact hx
  rw [if_neg hodd]

private def collatzOk (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x target
  | fuel + 1, x =>
    match Nat.blt x target with
    | true => true
    | false =>
      match Nat.beq (x % 2) 0 with
      | true => collatzOk target fuel (x / 2)
      | false => collatzOk target fuel ((3 * x + 1) / 2)

private lemma collatzOk_sound (target : ℕ) :
    ∀ (fuel x : ℕ), collatzOk target fuel x = true → ∃ j : ℕ, collatzStep^[j] x < target
  | 0, x, h => ⟨0, Nat.blt_eq.mp (by simpa only [collatzOk] using h)⟩
  | fuel + 1, x, h => by
    simp only [collatzOk] at h
    cases hlt : Nat.blt x target with
    | true => exact ⟨0, Nat.blt_eq.mp hlt⟩
    | false =>
      rw [hlt] at h
      dsimp only at h
      cases hev : Nat.beq (x % 2) 0 with
      | true =>
        rw [hev] at h
        dsimp only at h
        have hx : x % 2 = 0 := Nat.beq_eq.mp hev
        obtain ⟨j, hj⟩ := collatzOk_sound target fuel (x / 2) h
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply, collatzStep_even hx]
        exact hj
      | false =>
        rw [hev] at h
        dsimp only at h
        have hx : x % 2 ≠ 0 := by
          intro h0
          rw [Nat.beq_eq.mpr h0] at hev
          exact Bool.true_ne_false hev
        obtain ⟨j, hj⟩ := collatzOk_sound target fuel ((3 * x + 1) / 2) h
        refine ⟨j + 2, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          collatzStep_odd hx, collatzStep_even (by omega)]
        exact hj

private def checkLeaf (R mod2 r A B fuel : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, q =>
    let n := mod2 * q + r
    match Nat.ble R n with
    | true => true
    | false =>
      match collatzOk n fuel (A * q + B) with
      | true => checkLeaf R mod2 r A B fuel cnt (q + 1)
      | false => false

private lemma checkLeaf_sound (R mod2 r A B fuel : ℕ) :
    ∀ (cnt q0 : ℕ), checkLeaf R mod2 r A B fuel cnt q0 = true →
      ∀ q : ℕ, q0 ≤ q → q < q0 + cnt → mod2 * q + r < R →
        ∃ j : ℕ, collatzStep^[j] (A * q + B) < mod2 * q + r
  | 0, _, _, _, h1, h2, _ => by omega
  | cnt + 1, q0, h, q, hq0, hqhi, hltR => by
    simp only [checkLeaf] at h
    cases hR0 : Nat.ble R (mod2 * q0 + r) with
    | true =>
      have hleR : R ≤ mod2 * q0 + r := Nat.ble_eq.mp hR0
      have hle : mod2 * q0 + r ≤ mod2 * q + r := by
        have hm := Nat.mul_le_mul_left mod2 hq0
        omega
      omega
    | false =>
      rw [hR0] at h
      dsimp only at h
      cases hok : collatzOk (mod2 * q0 + r) fuel (A * q0 + B) with
      | false =>
        rw [hok] at h
        dsimp only at h
        exact absurd h Bool.false_ne_true
      | true =>
        rw [hok] at h
        dsimp only at h
        by_cases hqq : q = q0
        · subst hqq
          exact collatzOk_sound (mod2 * q + r) fuel (A * q + B) hok
        · exact checkLeaf_sound R mod2 r A B fuel cnt (q0 + 1) h q (by omega) (by omega) hltR

private def calcQMin (L mod2 r : ℕ) : ℕ :=
  match Nat.blt r L with
  | true => (L - r + mod2 - 1) / mod2
  | false => 0

private lemma calcQMin_le {L mod2 r q : ℕ} (hmod : 0 < mod2) (hL : L ≤ mod2 * q + r) :
    calcQMin L mod2 r ≤ q := by
  simp only [calcQMin]
  cases hb : Nat.blt r L with
  | false => exact Nat.zero_le q
  | true =>
    have hrL : r < L := Nat.blt_eq.mp hb
    have hdm := Nat.div_add_mod (L - r + mod2 - 1) mod2
    by_contra h
    have h1 : q + 1 ≤ (L - r + mod2 - 1) / mod2 := Nat.lt_of_not_ge h
    have h2 := Nat.mul_le_mul_left mod2 h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

private lemma le_calcQMin_val {L mod2 r : ℕ} (hmod : 0 < mod2) :
    L ≤ mod2 * calcQMin L mod2 r + r := by
  simp only [calcQMin]
  cases hb : Nat.blt r L with
  | false =>
    have hge : L ≤ r := by
      by_contra h
      have hlt : r < L := Nat.lt_of_not_ge h
      rw [Nat.blt_eq.mpr hlt] at hb
      exact Bool.true_ne_false hb
    omega
  | true =>
    have hrL : r < L := Nat.blt_eq.mp hb
    have hdm := Nat.div_add_mod (L - r + mod2 - 1) mod2
    have hml := Nat.mod_lt (L - r + mod2 - 1) hmod
    omega

private def canPrune (L R mod2 r A B : ℕ) : Bool :=
  let qMin := calcQMin L mod2 r
  match Nat.ble R (mod2 * qMin + r) with
  | true => true
  | false =>
    match Nat.blt A mod2 with
    | true => Nat.blt (A * qMin + B) (mod2 * qMin + r)
    | false => false

private lemma canPrune_sound {L R mod2 r A B q : ℕ}
    (hmod : 0 < mod2)
    (hinv : ∃ t : ℕ, collatzStep^[t] (mod2 * q + r) = A * q + B)
    (hprune : canPrune L R mod2 r A B = true)
    (hL : L ≤ mod2 * q + r) (hR : mod2 * q + r < R) :
    ∃ i : ℕ, collatzStep^[i] (mod2 * q + r) < mod2 * q + r := by
  simp only [canPrune] at hprune
  have hqMin : calcQMin L mod2 r ≤ q := calcQMin_le hmod hL
  cases hble : Nat.ble R (mod2 * calcQMin L mod2 r + r) with
  | true =>
    have hleR : R ≤ mod2 * calcQMin L mod2 r + r := Nat.ble_eq.mp hble
    have hm := Nat.mul_le_mul_left mod2 hqMin
    omega
  | false =>
    rw [hble] at hprune
    dsimp only at hprune
    cases hA : Nat.blt A mod2 with
    | false =>
      rw [hA] at hprune
      dsimp only at hprune
      exact absurd hprune Bool.false_ne_true
    | true =>
      rw [hA] at hprune
      dsimp only at hprune
      have hAlt : A < mod2 := Nat.blt_eq.mp hA
      have hB_lt : A * calcQMin L mod2 r + B < mod2 * calcQMin L mod2 r + r := Nat.blt_eq.mp hprune
      set d : ℕ := q - calcQMin L mod2 r
      have hqd : q = calcQMin L mod2 r + d := by omega
      have hmul : A * d ≤ mod2 * d := Nat.mul_le_mul_right d (Nat.le_of_lt hAlt)
      have hlt : A * q + B < mod2 * q + r := by
        rw [hqd, Nat.mul_add, Nat.mul_add]
        omega
      obtain ⟨t, ht⟩ := hinv
      exact ⟨t, by rw [ht]; exact hlt⟩

private lemma shift_even_q {mod2 r A B : ℕ}
    (hinv : ∀ q : ℕ, ∃ t : ℕ, collatzStep^[t] (mod2 * q + r) = A * q + B) :
    ∀ u : ℕ, ∃ t : ℕ, collatzStep^[t] (2 * mod2 * u + r) = 2 * A * u + B := by
  intro u
  obtain ⟨t, ht⟩ := hinv (2 * u)
  refine ⟨t, ?_⟩
  have h1 : 2 * mod2 * u + r = mod2 * (2 * u) + r := by ring
  have h2 : 2 * A * u + B = A * (2 * u) + B := by ring
  rw [h1, h2]
  exact ht

private lemma shift_odd_q {mod2 r A B : ℕ}
    (hinv : ∀ q : ℕ, ∃ t : ℕ, collatzStep^[t] (mod2 * q + r) = A * q + B) :
    ∀ u : ℕ, ∃ t : ℕ, collatzStep^[t] (2 * mod2 * u + (r + mod2)) = 2 * A * u + (A + B) := by
  intro u
  obtain ⟨t, ht⟩ := hinv (2 * u + 1)
  refine ⟨t, ?_⟩
  have h1 : 2 * mod2 * u + (r + mod2) = mod2 * (2 * u + 1) + r := by ring
  have h2 : 2 * A * u + (A + B) = A * (2 * u + 1) + B := by ring
  rw [h1, h2]
  exact ht

private lemma halve_even {M r A B : ℕ}
    (hinv : ∀ u : ℕ, ∃ t : ℕ, collatzStep^[t] (M * u + r) = 2 * A * u + B)
    (hB : B % 2 = 0) :
    ∀ u : ℕ, ∃ t : ℕ, collatzStep^[t] (M * u + r) = A * u + B / 2 := by
  intro u
  obtain ⟨t, ht⟩ := hinv u
  refine ⟨t + 1, ?_⟩
  rw [Function.iterate_succ_apply', ht]
  have hB2 : B = 2 * (B / 2) := by omega
  have hsum : 2 * A * u + B = 2 * (A * u + B / 2) := by
    calc 2 * A * u + B = 2 * (A * u) + 2 * (B / 2) := by rw [← hB2]; ring
      _ = 2 * (A * u + B / 2) := by ring
  have hev : (2 * A * u + B) % 2 = 0 := by rw [hsum]; omega
  rw [collatzStep_even hev, hsum]
  omega

private lemma halve_odd {M r A B : ℕ}
    (hinv : ∀ u : ℕ, ∃ t : ℕ, collatzStep^[t] (M * u + r) = 2 * A * u + B)
    (hB : B % 2 ≠ 0) :
    ∀ u : ℕ, ∃ t : ℕ, collatzStep^[t] (M * u + r) = 3 * A * u + (3 * B + 1) / 2 := by
  intro u
  obtain ⟨t, ht⟩ := hinv u
  refine ⟨t + 2, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ht]
  have hB2 : B = 2 * (B / 2) + 1 := by omega
  have hsum1 : 2 * A * u + B = 2 * (A * u + B / 2) + 1 := by
    calc 2 * A * u + B = 2 * (A * u) + (2 * (B / 2) + 1) := by rw [← hB2]; ring
      _ = 2 * (A * u + B / 2) + 1 := by ring
  have hodd : (2 * A * u + B) % 2 ≠ 0 := by rw [hsum1]; omega
  rw [collatzStep_odd hodd]
  have hB3 : 3 * B + 1 = 2 * ((3 * B + 1) / 2) := by omega
  have hsum2 : 3 * (2 * A * u + B) + 1 = 2 * (3 * A * u + (3 * B + 1) / 2) := by
    calc 3 * (2 * A * u + B) + 1
        = 2 * (3 * A * u) + (3 * B + 1) := by ring
      _ = 2 * (3 * A * u) + 2 * ((3 * B + 1) / 2) := by rw [hB3]
      _ = 2 * (3 * A * u + (3 * B + 1) / 2) := by ring
  have hev2 : (3 * (2 * A * u + B) + 1) % 2 = 0 := by rw [hsum2]; omega
  rw [collatzStep_even hev2, hsum2]
  omega

private def checkTree (L R fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, mod2, r, A, B =>
    match canPrune L R mod2 r A B with
    | true => true
    | false => checkLeaf R mod2 r A B fuel ((R - L) / mod2 + 2) (calcQMin L mod2 r)
  | d + 1, mod2, r, A, B =>
    match canPrune L R mod2 r A B with
    | true => true
    | false =>
      (match Nat.beq (B % 2) 0 with
        | true => checkTree L R fuel d (2 * mod2) r A (B / 2)
        | false => checkTree L R fuel d (2 * mod2) r (3 * A) ((3 * B + 1) / 2)) &&
      (match Nat.beq ((A + B) % 2) 0 with
        | true => checkTree L R fuel d (2 * mod2) (r + mod2) A ((A + B) / 2)
        | false => checkTree L R fuel d (2 * mod2) (r + mod2) (3 * A) ((3 * (A + B) + 1) / 2))

private lemma checkTree_sound (L R fuel : ℕ) :
    ∀ (depth mod2 r A B : ℕ),
      0 < mod2 →
      (∀ q : ℕ, ∃ t : ℕ, collatzStep^[t] (mod2 * q + r) = A * q + B) →
      checkTree L R fuel depth mod2 r A B = true →
      ∀ q : ℕ, L ≤ mod2 * q + r → mod2 * q + r < R →
        ∃ i : ℕ, collatzStep^[i] (mod2 * q + r) < mod2 * q + r
  | 0, mod2, r, A, B, hmod, hinv, hok, q, hL, hR => by
    simp only [checkTree] at hok
    cases hp : canPrune L R mod2 r A B with
    | true => exact canPrune_sound hmod (hinv q) hp hL hR
    | false =>
      rw [hp] at hok
      dsimp only at hok
      have hqMin_le : calcQMin L mod2 r ≤ q := calcQMin_le hmod hL
      have hL_qMin : L ≤ mod2 * calcQMin L mod2 r + r := le_calcQMin_val hmod
      have hq_hi : q < calcQMin L mod2 r + ((R - L) / mod2 + 2) := by
        have hdm := Nat.div_add_mod (R - L) mod2
        have hml := Nat.mod_lt (R - L) hmod
        by_contra h
        have h1 : (R - L) / mod2 + 2 ≤ q - calcQMin L mod2 r := by omega
        have h2 := Nat.mul_le_mul_left mod2 h1
        rw [Nat.mul_add] at h2
        have h3 : mod2 * calcQMin L mod2 r + mod2 * (q - calcQMin L mod2 r) = mod2 * q := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hqMin_le]
        omega
      obtain ⟨j, hj⟩ := checkLeaf_sound R mod2 r A B fuel ((R - L) / mod2 + 2)
        (calcQMin L mod2 r) hok q hqMin_le hq_hi hR
      obtain ⟨t, ht⟩ := hinv q
      refine ⟨j + t, ?_⟩
      rw [Function.iterate_add_apply, ht]
      exact hj
  | d + 1, mod2, r, A, B, hmod, hinv, hok, q, hL, hR => by
    simp only [checkTree] at hok
    cases hp : canPrune L R mod2 r A B with
    | true => exact canPrune_sound hmod (hinv q) hp hL hR
    | false =>
      rw [hp] at hok
      dsimp only at hok
      have hmod2 : 0 < 2 * mod2 := by omega
      rcases Bool.and_eq_true_iff.mp hok with ⟨hokL, hokR⟩
      by_cases hqev : q % 2 = 0
      · set u : ℕ := q / 2
        have hqeq : mod2 * q + r = 2 * mod2 * u + r := by
          have hq2 : q = 2 * u := by omega
          conv_lhs => rw [hq2]
          ring
        rw [hqeq] at hL hR ⊢
        cases hB : Nat.beq (B % 2) 0 with
        | true =>
          rw [hB] at hokL
          dsimp only at hokL
          exact checkTree_sound L R fuel d (2 * mod2) r A (B / 2) hmod2
            (halve_even (shift_even_q hinv) (Nat.beq_eq.mp hB)) hokL u hL hR
        | false =>
          rw [hB] at hokL
          dsimp only at hokL
          have hBne : B % 2 ≠ 0 := by
            intro h0
            rw [Nat.beq_eq.mpr h0] at hB
            exact Bool.true_ne_false hB
          exact checkTree_sound L R fuel d (2 * mod2) r (3 * A) ((3 * B + 1) / 2) hmod2
            (halve_odd (shift_even_q hinv) hBne) hokL u hL hR
      · set u : ℕ := q / 2
        have hqeq : mod2 * q + r = 2 * mod2 * u + (r + mod2) := by
          have hq2 : q = 2 * u + 1 := by omega
          conv_lhs => rw [hq2]
          ring
        rw [hqeq] at hL hR ⊢
        cases hAB : Nat.beq ((A + B) % 2) 0 with
        | true =>
          rw [hAB] at hokR
          dsimp only at hokR
          exact checkTree_sound L R fuel d (2 * mod2) (r + mod2) A ((A + B) / 2) hmod2
            (halve_even (shift_odd_q hinv) (Nat.beq_eq.mp hAB)) hokR u hL hR
        | false =>
          rw [hAB] at hokR
          dsimp only at hokR
          have hABne : (A + B) % 2 ≠ 0 := by
            intro h0
            rw [Nat.beq_eq.mpr h0] at hAB
            exact Bool.true_ne_false hAB
          exact checkTree_sound L R fuel d (2 * mod2) (r + mod2) (3 * A)
            ((3 * (A + B) + 1) / 2) hmod2
            (halve_odd (shift_odd_q hinv) hABne) hokR u hL hR

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
private lemma check_H2 : checkTree 900000 1200000 220 16 1 0 1 0 = true := by
  decide +kernel

end OMA.CollatzH2

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H2 := by
  intro n hL hR _hsurv
  have h := OMA.CollatzH2.checkTree_sound 900000 1200000 220 16 1 0 1 0 (by decide)
    (fun q => ⟨0, by simp⟩) OMA.CollatzH2.check_H2 n (by simpa using hL) (by simpa using hR)
  simpa using h
