import OMAReductions.R_OeisA227923_conjecture_4_R2
import Mathlib

namespace OeisA227923H1

private def maskFull : Nat := (1 <<< 262145) - 1

private def maskPos : Nat := ((1 <<< 262144) - 1) <<< 1

private def maskLow : Nat := (1 <<< 262144) - 1

private def tgtMask : Nat := (1 <<< 262142) - 1

private lemma testBit_maskFull (k : Nat) : maskFull.testBit k = decide (k < 262145) := by
  unfold maskFull
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one 262145 k

private lemma testBit_maskPos (k : Nat) :
    maskPos.testBit k = (decide (1 ≤ k) && decide (k - 1 < 262144)) := by
  unfold maskPos
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_maskLow (k : Nat) : maskLow.testBit k = decide (k < 262144) := by
  unfold maskLow
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one 262144 k

private lemma testBit_tgtMask (k : Nat) : tgtMask.testBit k = decide (k < 262142) := by
  unfold tgtMask
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one 262142 k

private def repeatMask (step : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 =>
    let m := repeatMask step r
    (m ||| (m <<< (step * (1 <<< r)))) &&& maskFull

private lemma testBit_repeatMask (step : Nat) :
    ∀ (r t : Nat), t < 2 ^ r → step * t ≤ 262144 →
      (repeatMask step r).testBit (step * t) = true
  | 0, t, ht, _ => by
    have ht0 : t = 0 := by omega
    subst ht0
    simpa [repeatMask] using Nat.testBit_one_zero
  | r + 1, t, ht, hle => by
    unfold repeatMask
    dsimp only
    rw [Nat.testBit_and, testBit_maskFull, decide_eq_true (by omega : step * t < 262145),
      Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul]
    by_cases hlt : t < 2 ^ r
    · rw [testBit_repeatMask step r t hlt hle, Bool.true_or]
    · have hge : step * 2 ^ r ≤ step * t := Nat.mul_le_mul_left step (by omega)
      have hsub : step * t - step * 2 ^ r = step * (t - 2 ^ r) := by
        have hadd : step * (t - 2 ^ r) + step * 2 ^ r = step * t := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        exact Nat.sub_eq_of_eq_add hadd.symm
      have ht' : t - 2 ^ r < 2 ^ r := by rw [pow_succ] at ht; omega
      have hle' : step * (t - 2 ^ r) ≤ 262144 := by
        have : step * (t - 2 ^ r) ≤ step * t := Nat.mul_le_mul_left step (Nat.sub_le t (2 ^ r))
        omega
      rw [decide_eq_true hge, Bool.true_and, hsub,
        testBit_repeatMask step r (t - 2 ^ r) ht' hle', Bool.or_true]

private def stepSieve (d : Nat) (acc : Nat) : Nat :=
  if d % 6 == 5 then
    let k1 := (d + 1) / 6 + d
    (acc ||| ((repeatMask d 16) <<< k1)) &&& maskFull
  else if d % 6 == 1 then
    let k1 := (5 * d + 1) / 6
    (acc ||| ((repeatMask d 16) <<< k1)) &&& maskFull
  else acc

private lemma testBit_stepSieve_mono (d acc k : Nat) (hk : k ≤ 262144)
    (h : acc.testBit k = true) : (stepSieve d acc).testBit k = true := by
  unfold stepSieve
  split_ifs
  · rw [Nat.testBit_and, testBit_maskFull, decide_eq_true (by omega : k < 262145),
      Bool.and_true, Nat.testBit_or, h, Bool.true_or]
  · rw [Nat.testBit_and, testBit_maskFull, decide_eq_true (by omega : k < 262145),
      Bool.and_true, Nat.testBit_or, h, Bool.true_or]
  · exact h

private lemma testBit_stepSieve_hit (d acc k : Nat)
    (hd5 : 5 ≤ d) (hmod : d % 6 = 5 ∨ d % 6 = 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 262144)
    (hdvd : d ∣ 6 * k - 1) (hlt : d < 6 * k - 1) :
    (stepSieve d acc).testBit k = true := by
  obtain ⟨m, hm⟩ := hdvd
  unfold stepSieve
  rcases hmod with h5 | h1
  · have hcond : (d % 6 == 5) = true := by rw [h5]; rfl
    rw [if_pos hcond]
    dsimp only
    rw [Nat.testBit_and, testBit_maskFull, decide_eq_true (by omega : k < 262145),
      Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt2
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> omega
    have hm_mod : m % 6 = 1 := by
      have h6 : (d * m) % 6 = 5 := by rw [← hm]; omega
      rw [Nat.mul_mod, h5] at h6
      omega
    have hm_ge7 : 7 ≤ m := by omega
    set t : Nat := (m - 7) / 6
    have hm_eq : m = 7 + 6 * t := by omega
    have hk1_eq : 6 * ((d + 1) / 6 + d) - 1 = 7 * d := by omega
    have hk_eq : k = ((d + 1) / 6 + d) + d * t := by
      have h6k : 6 * k - 1 = d * (7 + 6 * t) := by rw [hm, hm_eq]
      have h6k' : 6 * k = 6 * ((d + 1) / 6 + d) + 6 * (d * t) := by
        have : 7 * d + 6 * (d * t) = d * (7 + 6 * t) := by ring
        omega
      omega
    have ht_lt : t < 2 ^ 16 := by
      have h5t : 5 * t ≤ d * t := Nat.mul_le_mul_right t hd5
      omega
    have hdt_le : d * t ≤ 262144 := by omega
    have hge : (d + 1) / 6 + d ≤ k := by omega
    have hsub : k - ((d + 1) / 6 + d) = d * t := by omega
    rw [decide_eq_true hge, Bool.true_and, hsub, testBit_repeatMask d 16 t ht_lt hdt_le,
      Bool.or_true]
  · have hcond5 : ¬ ((d % 6 == 5) = true) := by rw [h1]; decide
    have hcond1 : (d % 6 == 1) = true := by rw [h1]; rfl
    rw [if_neg hcond5, if_pos hcond1]
    dsimp only
    rw [Nat.testBit_and, testBit_maskFull, decide_eq_true (by omega : k < 262145),
      Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hm_mod : m % 6 = 5 := by
      have h6 : (d * m) % 6 = 5 := by rw [← hm]; omega
      rw [Nat.mul_mod, h1] at h6
      omega
    have hm_ge5 : 5 ≤ m := by omega
    set t : Nat := (m - 5) / 6
    have hm_eq : m = 5 + 6 * t := by omega
    have hk1_eq : 6 * ((5 * d + 1) / 6) - 1 = 5 * d := by omega
    have hk_eq : k = (5 * d + 1) / 6 + d * t := by
      have h6k : 6 * k - 1 = d * (5 + 6 * t) := by rw [hm, hm_eq]
      have h6k' : 6 * k = 6 * ((5 * d + 1) / 6) + 6 * (d * t) := by
        have : 5 * d + 6 * (d * t) = d * (5 + 6 * t) := by ring
        omega
      omega
    have ht_lt : t < 2 ^ 16 := by
      have h5t : 5 * t ≤ d * t := Nat.mul_le_mul_right t hd5
      omega
    have hdt_le : d * t ≤ 262144 := by omega
    have hge : (5 * d + 1) / 6 ≤ k := by omega
    have hsub : k - (5 * d + 1) / 6 = d * t := by omega
    rw [decide_eq_true hge, Bool.true_and, hsub, testBit_repeatMask d 16 t ht_lt hdt_le,
      Bool.or_true]

private def runSieve (d : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc => runSieve (d + 1) fuel (stepSieve d acc)

private lemma testBit_runSieve_mono :
    ∀ (fuel d acc k : Nat), k ≤ 262144 → acc.testBit k = true →
      (runSieve d fuel acc).testBit k = true
  | 0, _, _, _, _, h => h
  | fuel + 1, d, acc, k, hk, h =>
    testBit_runSieve_mono fuel (d + 1) (stepSieve d acc) k hk (testBit_stepSieve_mono d acc k hk h)

private lemma testBit_runSieve_hit :
    ∀ (fuel d acc k p : Nat),
      d ≤ p → p < d + fuel → 5 ≤ p → (p % 6 = 5 ∨ p % 6 = 1) →
      1 ≤ k → k ≤ 262144 → p ∣ 6 * k - 1 → p < 6 * k - 1 →
      (runSieve d fuel acc).testBit k = true
  | 0, _, _, _, _, h1, h2, _, _, _, _, _, _ => by omega
  | fuel + 1, d, acc, k, p, h1, h2, hp5, hmod, hk1, hk2, hdvd, hlt => by
    unfold runSieve
    by_cases hdp : d = p
    · subst hdp
      exact testBit_runSieve_mono fuel (d + 1) (stepSieve d acc) k hk2
        (testBit_stepSieve_hit d acc k hp5 hmod hk1 hk2 hdvd hlt)
    · exact testBit_runSieve_hit fuel (d + 1) (stepSieve d acc) k p
        (by omega) (by omega) hp5 hmod hk1 hk2 hdvd hlt

private def comp6m1 : Nat := runSieve 5 1250 0

private def prime6m1 : Nat := (maskFull ^^^ comp6m1) &&& maskPos

private lemma prime_of_comp6m1_false (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 262144)
    (hfalse : comp6m1.testBit k = false) : (6 * k - 1).Prime := by
  by_contra hnp
  set m : Nat := 6 * k - 1 with hm_def
  have hm_ge5 : 5 ≤ m := by omega
  have hp_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hp_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  set p : Nat := m.minFac
  have hp_le : p ≤ 1254 := by
    by_contra hgt
    have h1255 : 1255 ≤ p := by omega
    have hsq : 1255 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h1255 2
    omega
  have hp_ne2 : p ≠ 2 := by
    intro h2
    have hd2 : 2 ∣ m := h2 ▸ hp_dvd
    have hmod2 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
    omega
  have hp_ne3 : p ≠ 3 := by
    intro h3
    have hd3 : 3 ∣ m := h3 ▸ hp_dvd
    have hmod3 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd hd3
    omega
  have hp_ge5 : 5 ≤ p := by
    have := hp_prime.two_le
    omega
  have hp_mod : p % 6 = 5 ∨ p % 6 = 1 := by
    have h2 : p % 2 ≠ 0 := by
      intro hz
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hp_prime).mp hd with h1 | h2
      · omega
      · exact hp_ne2 h2.symm
    have h3 : p % 3 ≠ 0 := by
      intro hz
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hp_prime).mp hd with h1 | h3
      · omega
      · exact hp_ne3 h3.symm
    omega
  have hp_lt : p < m := by
    have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    have hsq' : p * p ≤ m := by simpa [sq] using hp_sq
    omega
  have htrue : comp6m1.testBit k = true :=
    testBit_runSieve_hit 1250 5 0 k p hp_ge5 (by omega) hp_ge5 hp_mod hk1 hk2 hp_dvd hp_lt
  rw [htrue] at hfalse
  cases hfalse

private lemma prime6m1_sound (k : Nat) (h : prime6m1.testBit k = true) :
    1 ≤ k ∧ k ≤ 262144 ∧ (6 * k - 1).Prime := by
  unfold prime6m1 at h
  rw [Nat.testBit_and, Nat.testBit_xor, testBit_maskFull, testBit_maskPos] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hxor, hk1, hk2⟩ := h
  have hk_le : k ≤ 262144 := by omega
  have hlt : k < 262145 := by omega
  rw [decide_eq_true hlt] at hxor
  have hfalse : comp6m1.testBit k = false := by
    cases hc : comp6m1.testBit k with
    | false => rfl
    | true => rw [hc] at hxor; cases hxor
  exact ⟨hk1, hk_le, prime_of_comp6m1_false k hk1 hk_le hfalse⟩

private def A0 : List Nat := [
  1, 2, 4, 5, 7, 9, 14, 15, 19, 22, 29, 30, 32, 39, 40, 42, 47, 49, 60, 70,
  72, 74, 82, 85, 99, 107, 109, 110, 114, 120, 124, 127, 135, 152, 159, 169, 170, 172, 175, 184,
  204, 205, 215, 235, 240, 242, 247, 250, 252, 260, 264, 267, 289, 302, 315, 317, 322, 329, 334, 340,
  344, 345, 355, 357, 379, 390, 392, 399, 400, 410, 424, 425, 449, 450, 457, 459, 470, 484, 490, 494,
  495, 504, 550, 555, 560, 565, 569, 575, 582, 590, 599, 604, 627, 630, 634, 637, 642, 644, 652, 670,
  679, 702, 712, 725, 729, 732, 735, 747, 789, 799, 812, 820, 824, 834, 840, 842, 847, 862, 872, 880,
  884, 889, 900, 907, 917, 940, 952, 957, 975, 984, 1009, 1017, 1019, 1022, 1029, 1044, 1045, 1054, 1055, 1075,
  1082, 1087, 1092, 1094, 1097, 1127, 1150, 1164, 1174, 1180, 1184, 1187, 1192, 1199, 1202, 1225, 1239, 1257, 1274, 1275,
  1282, 1304, 1307, 1314, 1317, 1345, 1349, 1352, 1374, 1379, 1419, 1444, 1449, 1457, 1492, 1495, 1505, 1537, 1549, 1562,
  1570, 1579, 1580, 1590, 1605, 1615, 1632, 1677, 1682, 1694, 1712, 1722, 1755, 1769, 1782, 1789, 1797, 1862, 1887, 1895,
  1899, 1912, 1930, 1964, 1967, 1972, 2002, 2007, 2017, 2034, 2055, 2112, 2132, 2137, 2160, 2167, 2242, 2244, 2317, 2347,
  2387, 2427, 2437, 2457, 2472, 2517, 2527, 2567, 2632, 2667, 2682, 2717, 2737, 2802, 2882, 2892, 2947, 3007, 3022, 3057,
  3077, 3122, 3217, 3232, 3292, 3332, 3402, 3407, 3462, 3502, 3537, 3557, 3602, 3712, 3792, 4092, 4102, 4162, 4547, 5357
]

private def checkA (p : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    decide (1 ≤ x) && decide (2 * x ≤ 262144) && p.testBit x && p.testBit (2 * x) && checkA p xs

private lemma checkA_sound (p : Nat) :
    ∀ (xs : List Nat), checkA p xs = true →
      ∀ x ∈ xs, 1 ≤ x ∧ p.testBit x = true ∧ p.testBit (2 * x) = true
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    unfold checkA at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hy1, _⟩, hpy⟩, hp2y⟩, hrest⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hy1, hpy, hp2y⟩
    · exact checkA_sound p ys hrest x hx'

private def coverAll (mB : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => coverAll mB xs (acc ||| (mB <<< x))

private lemma coverAll_sound (mB : Nat) :
    ∀ (xs : List Nat) (acc n : Nat),
      (coverAll mB xs acc).testBit n = true →
      acc.testBit n = true ∨ ∃ x ∈ xs, x ≤ n ∧ mB.testBit (n - x) = true
  | [], _, _, h => Or.inl h
  | y :: ys, acc, n, h => by
    unfold coverAll at h
    rcases coverAll_sound mB ys (acc ||| (mB <<< y)) n h with h1 | ⟨x, hx, hxn, hmB⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with hacc | hsh
      · exact Or.inl hacc
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hsh
        exact Or.inr ⟨y, List.mem_cons_self, hsh.1, hsh.2⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, hxn, hmB⟩

private def checkWith (p : Nat) : Bool :=
  let mB := (p &&& (p >>> 1)) &&& maskLow
  let cov := coverAll mB A0 0
  checkA p A0 && (((cov >>> 2) &&& tgtMask) == tgtMask)

private def checkAll : Bool := checkWith prime6m1

set_option maxRecDepth 80000 in
set_option maxHeartbeats 2000000 in
private theorem checkAll_true : checkAll = true := by decide +kernel

private lemma main_proof : OMA.R_OeisA227923_conjecture_4_R2.H1 := by
  have hok : checkWith prime6m1 = true := checkAll_true
  unfold checkWith at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hA, hcov⟩ := hok
  intro n hn
  obtain ⟨hn2, hn_lt⟩ := Finset.mem_Ico.mp hn
  set mB : Nat := (prime6m1 &&& (prime6m1 >>> 1)) &&& maskLow
  set cov : Nat := coverAll mB A0 0
  have hcov_bit : cov.testBit n = true := by
    have hbit := congrArg (fun z : Nat => z.testBit (n - 2)) hcov
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_tgtMask,
      decide_eq_true (by omega : n - 2 < 262142), Bool.and_true] at hbit
    have hadd : 2 + (n - 2) = n := by omega
    rw [hadd] at hbit
    exact hbit
  rcases coverAll_sound mB A0 0 n hcov_bit with h0 | ⟨x, hxA, hxn, hmB⟩
  · rw [Nat.zero_testBit] at h0
    cases h0
  · obtain ⟨hx1, hpx, hp2x⟩ := checkA_sound prime6m1 A0 hA x hxA
    have hp1 := (prime6m1_sound x hpx).2.2
    have hp2 : (12 * x - 1).Prime := by
      have h := (prime6m1_sound (2 * x) hp2x).2.2
      rwa [show 6 * (2 * x) - 1 = 12 * x - 1 by omega] at h
    have hmB' : ((prime6m1 &&& (prime6m1 >>> 1)) &&& maskLow).testBit (n - x) = true := hmB
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight] at hmB'
    simp only [Bool.and_eq_true] at hmB'
    obtain ⟨⟨hpy, hpy1⟩, _⟩ := hmB'
    obtain ⟨hy1, _, hp3⟩ := prime6m1_sound (n - x) hpy
    have hp4 : (6 * (n - x) + 5).Prime := by
      have h := (prime6m1_sound (1 + (n - x)) hpy1).2.2
      rwa [show 6 * (1 + (n - x)) - 1 = 6 * (n - x) + 5 by omega] at h
    refine ⟨x, Finset.mem_Ico.mpr ⟨hx1, by omega⟩, hp1, hp2, hp3, hp4⟩

end OeisA227923H1

theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R2.H1 := OeisA227923H1.main_proof
