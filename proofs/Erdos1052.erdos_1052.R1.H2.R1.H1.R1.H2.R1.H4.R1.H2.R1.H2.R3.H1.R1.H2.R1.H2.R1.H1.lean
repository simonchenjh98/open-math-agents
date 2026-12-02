import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1

namespace OMA.Erdos1052R1H2H1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (source_rules upper_tail balance_q)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1 (shortlist)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1 (cover prime_list)

private def V_list : List ℕ :=
  [3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 5323, 5503, 8191, 9811, 16381, 30271, 58321, 78487, 82903, 117127, 131071]

private def D_list : List ℕ := [3, 5, 31, 61]

private def X_list : List ℕ :=
  [7, 43, 127, 223, 241, 967, 5323, 5503, 8191, 9811, 16381, 30271, 58321, 78487, 82903, 117127, 131071]

private def basePrimes : List ℕ :=
  [2, 11, 43, 127, 223, 241, 967, 5323, 5503, 8191, 9811, 16381, 30271, 58321, 78487, 82903]

private def smoothList : List ℕ := [
  1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127,
  128, 172, 176, 223, 241, 242, 254, 256, 344, 352, 446, 473, 482, 484, 508,
  512, 688, 704, 892, 946, 964, 967, 968, 1016, 1024, 1331, 1376, 1397, 1408, 1784,
  1849, 1892, 1928, 1934, 1936, 2032, 2048, 2453, 2651, 2662, 2752, 2794, 2816, 3568, 3698,
  3784, 3856, 3868, 3872, 4064, 4096, 4906, 5203, 5302, 5323, 5324, 5461, 5503, 5504, 5588,
  5632, 7136, 7396, 7568, 7712, 7736, 7744, 8128, 8191, 8192, 9589, 9811, 9812, 10363, 10406,
  10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14272, 14641, 14792, 15136, 15367, 15424,
  15472, 15488, 16129, 16256, 16381, 16382, 16384, 19178, 19622, 19624, 20339, 20726, 20812, 21208, 21274,
  21292, 21296, 21844, 22012, 22016, 22352, 22528, 26983, 28321, 28544, 29161, 29282, 29584, 30271, 30272,
  30607, 30734, 30848, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 38356, 39244, 39248, 40678, 41452,
  41581, 41624, 42416, 42548, 42584, 42592, 43688, 44024, 44032, 44704, 45056, 49729, 53743, 53966, 56642,
  57088, 57233, 58081, 58321, 58322, 58553, 58564, 59168, 60071, 60533, 60542, 60544, 61214, 61468, 61696,
  61888, 61952, 64516, 65024, 65524, 65528, 65536, 76712, 78487, 78488, 78496, 79507, 81356, 82903, 82904,
  83162, 83248, 84832, 85096, 85168, 85184, 87376, 88048, 88064, 89408, 90101, 90112, 99458
]

private def answersList : List ℕ := [
  1, 3, 7, 31, 43, 127, 241, 967, 1783, 1933, 3697, 5323, 5503, 8191, 9811,
  16381, 30271, 32257, 58321, 59167, 78487, 82903, 117127, 131071, 159013
]

private def certList : List (ℕ × ℕ) := [
  (1, 0), (2, 0), (4, 0), (8, 3), (11, 3), (16, 0), (22, 0), (32, 3), (43, 5), (44, 3),
  (64, 0), (86, 3), (88, 5), (121, 0), (127, 11), (128, 3), (172, 7), (176, 3), (223, 5), (241, 13),
  (242, 3), (254, 3), (256, 7), (344, 3), (352, 19), (446, 3), (473, 3), (482, 3), (484, 0), (508, 5),
  (512, 3), (688, 5), (704, 3), (892, 0), (946, 31), (964, 41), (967, 0), (968, 3), (1016, 3), (1024, 23),
  (1331, 3), (1376, 3), (1397, 3), (1408, 5), (1784, 3), (1849, 0), (1892, 3), (1928, 3), (1934, 3), (1936, 7),
  (2032, 17), (2048, 3), (2453, 3), (2651, 3), (2662, 0), (2752, 0), (2794, 37), (2816, 3), (3568, 5), (3698, 3),
  (3784, 7), (3856, 11), (3868, 5), (3872, 3), (4064, 3), (4096, 0), (4906, 0), (5203, 5), (5302, 23), (5323, 5),
  (5324, 3), (5461, 67), (5503, 5), (5504, 3), (5588, 3), (5632, 7), (7136, 3), (7396, 7), (7568, 3), (7712, 3),
  (7736, 3), (7744, 17), (8128, 5), (8191, 0), (8192, 3), (9589, 127), (9811, 7), (9812, 3), (10363, 5), (10406, 3),
  (10604, 3), (10637, 3), (10646, 3), (10648, 5), (10922, 3), (11006, 3), (11008, 5), (11176, 7), (11264, 3), (14272, 17),
  (14641, 7), (14792, 3), (15136, 0), (15367, 73), (15424, 109), (15472, 11), (15488, 3), (16129, 0), (16256, 3), (16381, 181),
  (16382, 3), (16384, 7), (19178, 3), (19622, 3), (19624, 13), (20339, 3), (20726, 3), (20812, 107), (21208, 5), (21274, 157),
  (21292, 97), (21296, 3), (21844, 7), (22012, 7), (22016, 3), (22352, 3), (22528, 5), (26983, 5), (28321, 13), (28544, 3),
  (29161, 0), (29282, 3), (29584, 0), (30271, 13), (30272, 3), (30607, 41), (30734, 3), (30848, 3), (30944, 3), (30976, 41),
  (32258, 3), (32512, 7), (32762, 3), (32764, 7), (32768, 3), (38356, 41), (39244, 0), (39248, 3), (40678, 5), (41452, 0),
  (41581, 13), (41624, 3), (42416, 3), (42548, 3), (42584, 3), (42592, 7), (43688, 3), (44024, 3), (44032, 83), (44704, 29),
  (45056, 3), (49729, 271), (53743, 5), (53966, 3), (56642, 3), (57088, 5), (57233, 3), (58081, 17), (58321, 7), (58322, 3),
  (58553, 3), (58564, 0), (59168, 3), (60071, 3), (60533, 3), (60542, 3), (60544, 19), (61214, 3), (61468, 5), (61696, 163),
  (61888, 5), (61952, 3), (64516, 7), (65024, 3), (65524, 7), (65528, 3), (65536, 0), (76712, 3), (78487, 79), (78488, 3),
  (78496, 37), (79507, 0), (81356, 3), (82903, 5), (82904, 3), (83162, 3), (83248, 5), (84832, 13), (85096, 7), (85168, 5),
  (85184, 3), (87376, 37), (88048, 5), (88064, 3), (89408, 3), (90101, 3), (90112, 229), (99458, 3)
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma cover_ok :
    (basePrimes.all fun p => smoothList.all fun j =>
      decide (100001 ≤ j * p) || smoothList.contains (j * p)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma cert_keys : certList.map Prod.fst = smoothList := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma cert_ok :
    certList.all (fun x => answersList.contains (2 * x.1 - 1) ||
      decide (1 < x.2 ∧ x.2 < 2 * x.1 - 1 ∧ x.2 ∣ 2 * x.1 - 1)) = true := by
  decide +kernel

private lemma V_to_base_ok :
    V_list.all (fun x =>
      decide (x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 31 ∨ x = 61 ∨ 100001 ≤ x) ||
        basePrimes.contains x) = true := by
  decide +kernel

private lemma V_to_X_ok :
    V_list.all (fun x => D_list.contains x || X_list.contains x) = true := by
  decide +kernel

private lemma X_sub_V_ok :
    X_list.all (fun x => V_list.contains x) = true := by
  decide +kernel

private lemma D_sub_V_ok :
    D_list.all (fun x => V_list.contains x) = true := by
  decide +kernel

private lemma V_pos_ok :
    V_list.all (fun x => decide (0 < x)) = true := by
  decide +kernel

private lemma X_len_eq : X_list.length = 17 := by
  decide

private lemma prefix_200k {P : Finset ℕ} {a b : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (no11 : 11 ∉ P) (no13 : 13 ∉ P) (h223 : 223 ∈ P)
    (no1783 : 1783 ∉ P) (no1933 : 1933 ∉ P)
    (ha20 : 20 ≤ a) (hb6 : 6 ≤ b) (ha4 : a % 4 = 2) (hb4 : b % 4 = 2)
    (E : (2 ^ a + 1) * (1 + 11 ^ b) * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 11 ^ b * (∏ p ∈ P, p)) :
    ∀ p ∈ P, p < 200000 → p ∈ V_list := by
  have rul := source_rules hP E ha4 hb4
  obtain ⟨_, _, uniq, _⟩ := facts hP (prime_dvd_prime_pow (z := 11) (e := b) (by decide)) E
  have hshort := shortlist hP no11 no13 (by omega) hb6 ha4 hb4 h223 E
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hlt
    by_cases h44 : p < 43999
    · have hm := hshort p hp h44
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact False.elim (no1783 hp)
      · exact False.elim (no1933 hp)
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
    · have hp_pr : p.Prime := (hP p hp).1
      have hp_ne2 : p ≠ 2 := (hP p hp).2
      have hodd : p % 2 = 1 := by
        by_contra hne
        have h2p : 2 ∣ p := ⟨p / 2, by omega⟩
        rcases hp_pr.eq_one_or_self_of_dvd 2 h2p with h1 | h2 <;> omega
      set k : ℕ := (p + 1) / 2
      have hk2 : 2 * k = p + 1 := by omega
      have hk_pos : 0 < k := by omega
      have hk_lt : k < 100001 := by omega
      have hallow : ∀ t : ℕ, t.Prime → t ∣ k → t ∈ basePrimes := by
        intro t ht htk
        by_cases ht2 : t = 2
        · subst ht2; decide
        by_cases ht11 : t = 11
        · subst ht11; decide
        have htd : t ∣ p + 1 := by
          rw [← hk2]
          exact htk.trans (dvd_mul_left k 2)
        obtain ⟨htP, ⟨ht3, ht31, ht5, ht61⟩, _⟩ := rul p hp t ht ht2 ht11 htd
        have ht7 : t ≠ 7 := by
          rintro rfl
          have heq := uniq 7 (by decide) (by decide) (by decide) p hp 223 h223 htd (by decide)
          omega
        have ht_le : t ≤ k := Nat.le_of_dvd hk_pos htk
        have htV : t ∈ V_list := ih t (by omega) htP (by omega)
        have hrow := List.all_eq_true.mp V_to_base_ok t htV
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrow
        rcases hrow with (rfl | rfl | rfl | rfl | rfl | hbig) | hmem
        · have := ht3 rfl; omega
        · exact False.elim (ht5 rfl)
        · exact False.elim (ht7 rfl)
        · have := ht31 rfl; omega
        · exact False.elim (ht61 rfl)
        · omega
        · exact hmem
      have hk_mem : k ∈ smoothList :=
        cover basePrimes smoothList 100001 (by decide) cover_ok k hk_pos hk_lt hallow
      have hkp : 2 * k - 1 = p := by omega
      have hp_ans : p ∈ answersList := by
        rw [← hkp]
        exact prime_list 2 answersList smoothList certList cert_keys cert_ok hk_mem
          (by rw [hkp]; exact hp_pr)
      simp only [answersList, List.mem_cons, List.not_mem_nil, or_false] at hp_ans
      rcases hp_ans with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · decide
      · exact False.elim ((rul _ hp 43 (by norm_num) (by decide) (by decide) (by decide)).2.2 (by decide))
      · decide
      · decide
      · decide
      · decide
      · exact False.elim ((rul _ hp 43 (by norm_num) (by decide) (by decide) (by decide)).2.2 (by decide))

private def prodNum : List ℕ → ℕ
  | [] => 1
  | p :: ps => (p + 1) * prodNum ps

private def prodDen : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * prodDen ps

private lemma prodDen_V_pos : 0 < prodDen V_list := by
  decide

private lemma prodDen_pos : ∀ (L : List ℕ), (∀ p ∈ L, 0 < p) → 0 < prodDen L
  | [], _ => by simp [prodDen]
  | p :: ps, hpos => by
    simp only [prodDen]
    exact Nat.mul_pos (hpos p List.mem_cons_self)
      (prodDen_pos ps (fun q hq => hpos q (List.mem_cons_of_mem p hq)))

private lemma prod_one_add_inv_le :
    ∀ (L : List ℕ), (∀ p ∈ L, 0 < p) →
      (∏ p ∈ L.toFinset, (1 + 1 / (p : ℚ))) ≤ (prodNum L : ℚ) / (prodDen L : ℚ)
  | [], _ => by simp [prodNum, prodDen]
  | p :: ps, hpos => by
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpos p List.mem_cons_self
    have hps_pos : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    have hd_pos : (0 : ℚ) < (prodDen ps : ℚ) := by exact_mod_cast prodDen_pos ps hps_pos
    have hih := prod_one_add_inv_le ps hps_pos
    have hto : (p :: ps).toFinset = insert p ps.toFinset := by
      ext x; simp only [List.mem_toFinset, List.mem_cons, Finset.mem_insert]
    have hfrac : (prodNum (p :: ps) : ℚ) / (prodDen (p :: ps) : ℚ) =
        (1 + 1 / (p : ℚ)) * ((prodNum ps : ℚ) / (prodDen ps : ℚ)) := by
      simp only [prodNum, prodDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hp_pos.ne', hd_pos.ne']
      ring
    rw [hto, hfrac]
    by_cases hmem : p ∈ ps.toFinset
    · rw [Finset.insert_eq_of_mem hmem]
      have hge1 : (1 : ℚ) ≤ 1 + 1 / (p : ℚ) := le_add_of_nonneg_right (by positivity)
      have hprod_nn : (0 : ℚ) ≤ (prodNum ps : ℚ) / (prodDen ps : ℚ) := by positivity
      calc ∏ q ∈ ps.toFinset, (1 + 1 / (q : ℚ))
          ≤ 1 * ((prodNum ps : ℚ) / (prodDen ps : ℚ)) := by rw [one_mul]; exact hih
        _ ≤ (1 + 1 / (p : ℚ)) * ((prodNum ps : ℚ) / (prodDen ps : ℚ)) :=
            mul_le_mul_of_nonneg_right hge1 hprod_nn
    · rw [Finset.prod_insert hmem]
      exact mul_le_mul_of_nonneg_left hih (by positivity)

private lemma one_add_inv_eq {x : ℚ} (hx : x ≠ 0) : 1 + 1 / x = (x + 1) / x := by
  field_simp [hx]

private lemma frac6_lt {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℚ}
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3 : 0 < b3) (hb4 : 0 < b4) (hb5 : 0 < b5) (hb6 : 0 < b6)
    (hlt : a1 * a2 * a3 * a4 * a5 * a6 < 2 * (b1 * b2 * b3 * b4 * b5 * b6)) :
    (a1 / b1) * (a2 / b2) * ((a3 / b3) * ((a4 / b4) * ((a5 / b5) * (a6 / b6)))) < 2 := by
  have hden : 0 < b1 * b2 * b3 * b4 * b5 * b6 := by positivity
  have heq : (a1 / b1) * (a2 / b2) * ((a3 / b3) * ((a4 / b4) * ((a5 / b5) * (a6 / b6)))) =
      (a1 * a2 * a3 * a4 * a5 * a6) / (b1 * b2 * b3 * b4 * b5 * b6) := by
    field_simp [hb1.ne', hb2.ne', hb3.ne', hb4.ne', hb5.ne', hb6.ne']
    ring
  rw [heq, div_lt_iff₀ hden]
  exact hlt

private lemma num_lt_nat :
    (2 ^ 20 + 1) * (11 ^ 6 + 1) * prodNum V_list * 200001 ^ 17 * 200001 ^ 5 * 11 ^ 5 <
      2 * (2 ^ 20 * 11 ^ 6 * prodDen V_list * 199999 ^ 17 * 199997 ^ 5 * (11 ^ 5 - 5)) := by
  decide +kernel

private lemma num_lt_rat :
    (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (11 : ℚ) ^ 6) *
      (((prodNum V_list : ℚ) / (prodDen V_list : ℚ)) *
        (((200001 : ℚ) / 199999) ^ 17 *
          (((200001 : ℚ) / 199997) ^ 5 * ((11 : ℚ) ^ 5 / ((11 : ℚ) ^ 5 - 5))))) < 2 := by
  have hq : (((2 ^ 20 + 1) * (11 ^ 6 + 1) * prodNum V_list * 200001 ^ 17 * 200001 ^ 5 * 11 ^ 5 : ℕ) : ℚ) <
      ((2 * (2 ^ 20 * 11 ^ 6 * prodDen V_list * 199999 ^ 17 * 199997 ^ 5 * (11 ^ 5 - 5)) : ℕ) : ℚ) := by
    exact_mod_cast num_lt_nat
  have hsub : ((11 ^ 5 - 5 : ℕ) : ℚ) = (11 : ℚ) ^ 5 - 5 := by
    rw [Nat.cast_sub (by decide)]
    push_cast
    rfl
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, hsub] at hq
  rw [one_add_inv_eq (by positivity : (2 : ℚ) ^ 20 ≠ 0),
    one_add_inv_eq (by positivity : (11 : ℚ) ^ 6 ≠ 0),
    div_pow, div_pow]
  have hpden : (0 : ℚ) < (prodDen V_list : ℚ) := by
    exact_mod_cast prodDen_V_pos
  exact frac6_lt (by positivity) (by positivity) hpden (by positivity) (by positivity) (by norm_num) hq

end OMA.Erdos1052R1H2H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro P a b hP no11 no13 h223 ha20 hb6 ha4 hb4 E
  by_contra hnone
  have no1783 : 1783 ∉ P := fun h => hnone (Or.inl h)
  have no1933 : 1933 ∉ P := fun h => hnone (Or.inr h)
  have cl := OMA.Erdos1052R1H2H1.prefix_200k hP no11 no13 h223 no1783 no1933 ha20 hb6 ha4 hb4 E
  let Q := P.filter (fun p => p ∉ OMA.Erdos1052R1H2H1.D_list)
  let W := fun p : ℕ => 1 + 1 / (p : ℚ)
  have rul := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3.source_rules hP E ha4 hb4
  obtain ⟨_, _, uniq, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (z := 11) (e := b) (by decide)) E
  have sub : ∀ {p : ℕ}, p ∈ Q → p ∈ P := fun hp => (Finset.mem_filter.mp hp).1
  have noD : ∀ {p : ℕ}, p ∈ Q → p ∉ OMA.Erdos1052R1H2H1.D_list := fun hp => (Finset.mem_filter.mp hp).2
  have clQ : ∀ p ∈ Q, p < 200000 → p ∈ OMA.Erdos1052R1H2H1.X_list := by
    intro p hp hlt
    have hv := cl p (sub hp) hlt
    have hrow := List.all_eq_true.mp OMA.Erdos1052R1H2H1.V_to_X_ok p hv
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hrow
    exact hrow.resolve_left (noD hp)
  have tail := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3.upper_tail
      (P := Q) (X := OMA.Erdos1052R1H2H1.X_list) (N := 200000) (J := 5) (by decide) (by decide)
      (fun _ hp => hP _ (sub hp))
      (by
        intro q hq h2 h11 p hp hd
        obtain ⟨hmem, ⟨h3, h31, h5, h61⟩, _⟩ := rul p (sub hp) q hq h2 h11 hd
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        intro h
        simp only [OMA.Erdos1052R1H2H1.D_list, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h
        · exact noD hp (by rw [h3 h]; decide)
        · exact h5 h
        · exact noD hp (by rw [h31 h]; decide)
        · exact h61 h)
      (fun q hq h2 h11 p hp t ht => uniq q hq h2 (by simpa using h11) p (sub hp) t (sub ht))
      clQ
  have ident : P.filter (fun p => p ∉ OMA.Erdos1052R1H2H1.V_list) =
      Q.filter (fun p => p ∉ OMA.Erdos1052R1H2H1.X_list) := by
    ext p
    simp only [Q, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hnv⟩
      refine ⟨⟨hp, ?_⟩, ?_⟩
      · intro hd
        have hv := List.contains_iff_mem.mp (List.all_eq_true.mp OMA.Erdos1052R1H2H1.D_sub_V_ok p hd)
        exact hnv hv
      · intro hx
        have hv := List.contains_iff_mem.mp (List.all_eq_true.mp OMA.Erdos1052R1H2H1.X_sub_V_ok p hx)
        exact hnv hv
    · rintro ⟨⟨hp, hnd⟩, hnx⟩
      refine ⟨hp, fun hv => ?_⟩
      have hrow := List.all_eq_true.mp OMA.Erdos1052R1H2H1.V_to_X_ok p hv
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hrow
      exact hnx (hrow.resolve_left hnd)
  have hVpos : ∀ p ∈ OMA.Erdos1052R1H2H1.V_list, 0 < p := fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp OMA.Erdos1052R1H2H1.V_pos_ok p hp)
  have small : ∏ p ∈ P.filter (fun p => p ∈ OMA.Erdos1052R1H2H1.V_list), W p ≤
      (OMA.Erdos1052R1H2H1.prodNum OMA.Erdos1052R1H2H1.V_list : ℚ) /
        (OMA.Erdos1052R1H2H1.prodDen OMA.Erdos1052R1H2H1.V_list : ℚ) := by
    calc ∏ p ∈ P.filter (fun p => p ∈ OMA.Erdos1052R1H2H1.V_list), W p
        ≤ ∏ p ∈ OMA.Erdos1052R1H2H1.V_list.toFinset, W p :=
          Finset.prod_le_prod_of_subset_of_one_le
            (fun _ hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
            (fun p _ => by dsimp [W]; positivity)
            (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
      _ ≤ (OMA.Erdos1052R1H2H1.prodNum OMA.Erdos1052R1H2H1.V_list : ℚ) /
            (OMA.Erdos1052R1H2H1.prodDen OMA.Erdos1052R1H2H1.V_list : ℚ) :=
          OMA.Erdos1052R1H2H1.prod_one_add_inv_le OMA.Erdos1052R1H2H1.V_list hVpos
  have outside : ∏ p ∈ P.filter (fun p => p ∉ OMA.Erdos1052R1H2H1.V_list), W p ≤
      ((200001 : ℚ) / 199999) ^ 17 *
        (((200001 : ℚ) / 199997) ^ 5 * ((11 : ℚ) ^ 5 / ((11 : ℚ) ^ 5 - 5))) := by
    rw [ident]
    rw [OMA.Erdos1052R1H2H1.X_len_eq] at tail
    have h201 : ((200000 : ℕ) : ℚ) + 1 = 200001 := by norm_num
    have h199 : ((200000 : ℕ) : ℚ) - 1 = 199999 := by norm_num
    have h197 : ((200000 : ℕ) : ℚ) - 3 = 199997 := by norm_num
    rw [h201, h199, h197] at tail
    exact tail
  have ha_le : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha20)
  have hb_le : 1 / (11 : ℚ) ^ b ≤ 1 / (11 : ℚ) ^ 6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb6)
  have seed : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (11 : ℚ) ^ b) ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (11 : ℚ) ^ 6) :=
    mul_le_mul (by linarith) (by linarith)
      (by positivity) (by positivity)
  have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3.balance_q hP E
  change (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (11 : ℚ) ^ b) * (∏ p ∈ P, W p) = 2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ OMA.Erdos1052R1H2H1.V_list) W] at bal
  have tot := mul_le_mul seed
    (mul_le_mul small outside
      (Finset.prod_nonneg fun p _ => pos p)
      (by
        have : (0 : ℚ) < (OMA.Erdos1052R1H2H1.prodDen OMA.Erdos1052R1H2H1.V_list : ℚ) := by
          exact_mod_cast OMA.Erdos1052R1H2H1.prodDen_V_pos
        positivity))
    (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (by positivity)
  rw [bal] at tot
  exact not_lt_of_ge tot OMA.Erdos1052R1H2H1.num_lt_rat
