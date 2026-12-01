import OMAReductions.R_arxiv_1807_00908_R1_H1_R1
import Mathlib

namespace Arxiv180700908R1H1R1H1

open OMA.S_arxiv_1807_00908

private def simStep (m b : ℕ) : Option (ℕ × ℕ) :=
  match m % 4 with
  | 0 =>
    match b % 4 with
    | 0 => some (m / 2, b / 2)
    | 1 => some (7 * m, 7 * b + 1)
    | 2 => some (m / 2, b / 2)
    | 3 => some (7 * m, 7 * b - 1)
    | _ => none
  | 2 =>
    match b % 4 with
    | 0 => some (m / 2, b / 2)
    | 2 => some (m / 2, b / 2)
    | _ => none
  | _ => none

private lemma step_even (m b q : ℕ) (hm : m % 2 = 0) (hb : b % 2 = 0) :
    OMA.S_arxiv_1807_00908.f (m * q + b) = (m / 2) * q + b / 2 := by
  obtain ⟨m0, rfl⟩ : ∃ m0, m = 2 * m0 := ⟨m / 2, by omega⟩
  obtain ⟨b0, rfl⟩ : ∃ b0, b = 2 * b0 := ⟨b / 2, by omega⟩
  have heq : 2 * m0 * q + 2 * b0 = 2 * (m0 * q + b0) := by ring
  have hm2 : 2 * m0 / 2 = m0 := by omega
  have hb2 : 2 * b0 / 2 = b0 := by omega
  rw [heq, hm2, hb2]
  unfold OMA.S_arxiv_1807_00908.f
  set t := m0 * q + b0
  have h1 : (2 * t) % 4 ≠ 1 := by omega
  have h3 : (2 * t) % 4 ≠ 3 := by omega
  rw [if_neg h1, if_neg h3]
  omega

private lemma step_one (m b q : ℕ) (hm : m % 4 = 0) (hb : b % 4 = 1) :
    OMA.S_arxiv_1807_00908.f (m * q + b) = (7 * m) * q + (7 * b + 1) := by
  obtain ⟨m0, rfl⟩ : ∃ m0, m = 4 * m0 := ⟨m / 4, by omega⟩
  have heq : 4 * m0 * q + b = 4 * (m0 * q) + b := by ring
  have hmul : 7 * (4 * (m0 * q) + b) + 1 = 7 * (4 * m0) * q + (7 * b + 1) := by ring
  rw [heq]
  unfold OMA.S_arxiv_1807_00908.f
  set t := m0 * q
  have h1 : (4 * t + b) % 4 = 1 := by omega
  rw [if_pos h1]
  exact hmul

private lemma step_three (m b q : ℕ) (hm : m % 4 = 0) (hb : b % 4 = 3) :
    OMA.S_arxiv_1807_00908.f (m * q + b) = (7 * m) * q + (7 * b - 1) := by
  obtain ⟨m0, rfl⟩ : ∃ m0, m = 4 * m0 := ⟨m / 4, by omega⟩
  have heq : 4 * m0 * q + b = 4 * (m0 * q) + b := by ring
  rw [heq]
  unfold OMA.S_arxiv_1807_00908.f
  set t := m0 * q
  have h1 : (4 * t + b) % 4 ≠ 1 := by omega
  have h3 : (4 * t + b) % 4 = 3 := by omega
  rw [if_neg h1, if_pos h3]
  have hmul : 7 * (4 * t + b) = 7 * (4 * m0) * q + 7 * b := by dsimp only [t]; ring
  rw [hmul]
  set A := 7 * (4 * m0) * q
  omega

private lemma simStep_sound (m b m' b' q : ℕ) (h : simStep m b = some (m', b')) :
    OMA.S_arxiv_1807_00908.f (m * q + b) = m' * q + b' := by
  have hm4 : m % 4 < 4 := Nat.mod_lt m (by decide)
  have hb4 : b % 4 < 4 := Nat.mod_lt b (by decide)
  unfold simStep at h
  generalize hm : m % 4 = rm at hm4 h
  generalize hb : b % 4 = rb at hb4 h
  interval_cases rm <;> interval_cases rb <;> simp at h
  · rcases h with ⟨rfl, rfl⟩
    exact step_even m b q (by omega) (by omega)
  · rcases h with ⟨rfl, rfl⟩
    exact step_one m b q hm hb
  · rcases h with ⟨rfl, rfl⟩
    exact step_even m b q (by omega) (by omega)
  · rcases h with ⟨rfl, rfl⟩
    exact step_three m b q hm hb
  · rcases h with ⟨rfl, rfl⟩
    exact step_even m b q (by omega) (by omega)
  · rcases h with ⟨rfl, rfl⟩
    exact step_even m b q (by omega) (by omega)

private def checkDrop (fuel m b r : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match simStep m b with
    | none => false
    | some (m', b') =>
      match Nat.ble m' 8192 with
      | false => checkDrop fuel m' b' r
      | true =>
        match Nat.blt b' r with
        | true => true
        | false => checkDrop fuel m' b' r

private lemma checkDrop_sound (fuel m b r q : ℕ) (h : checkDrop fuel m b r = true) :
    ∃ k : ℕ, OMA.S_arxiv_1807_00908.f^[k] (m * q + b) < 8192 * q + r := by
  induction fuel generalizing m b with
  | zero => simp [checkDrop] at h
  | succ fuel ih =>
    simp only [checkDrop] at h
    cases hstep : simStep m b with
    | none =>
      rw [hstep] at h
      cases h
    | some p =>
      rcases p with ⟨m', b'⟩
      rw [hstep] at h
      dsimp only at h
      have hf : OMA.S_arxiv_1807_00908.f (m * q + b) = m' * q + b' :=
        simStep_sound m b m' b' q hstep
      cases hle : Nat.ble m' 8192 with
      | false =>
        rw [hle] at h
        obtain ⟨k, hk⟩ := ih m' b' h
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, hf]
        exact hk
      | true =>
        rw [hle] at h
        cases hlt : Nat.blt b' r with
        | false =>
          rw [hlt] at h
          obtain ⟨k, hk⟩ := ih m' b' h
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, hf]
          exact hk
        | true =>
          have hm' : m' ≤ 8192 := by simpa [Nat.ble_eq] using hle
          have hb' : b' < r := by simpa [Nat.blt_eq] using hlt
          have hmq : m' * q ≤ 8192 * q := Nat.mul_le_mul_right q hm'
          refine ⟨1, ?_⟩
          rw [Function.iterate_succ_apply, Function.iterate_zero_apply, hf]
          omega

private def checkAll : List ℕ → Bool
  | [] => true
  | r :: rs => checkDrop 18 8192 r r && checkAll rs

private lemma checkAll_mem :
    ∀ (l : List ℕ), checkAll l = true → ∀ r ∈ l, checkDrop 18 8192 r r = true
  | [], _, _, hr => by cases hr
  | a :: as, h, r, hr => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact h.1
    · exact checkAll_mem as h.2 r hmem

private lemma checkAll_append (l₁ l₂ : List ℕ) :
    checkAll (l₁ ++ l₂) = true ↔ checkAll l₁ = true ∧ checkAll l₂ = true := by
  induction l₁ with
  | nil => simp [checkAll]
  | cons a as ih =>
    simp only [List.cons_append, checkAll, Bool.and_eq_true, ih, and_assoc]

private def chunk1 : List ℕ :=
  [3, 27, 99, 139, 227, 339, 355, 363, 403, 475, 483, 515, 539, 587, 651, 715, 739, 771, 795, 851, 875, 899, 915, 923, 987, 1027]

private def chunk2 : List ℕ :=
  [1051, 1155, 1163, 1179, 1251, 1283, 1307, 1363, 1387, 1427, 1499, 1539, 1563, 1619, 1643, 1675, 1747, 1763, 1771, 1875, 1899, 1939, 2003, 2011, 2027, 2051]

private def chunk3 : List ℕ :=
  [2075, 2131, 2155, 2187, 2211, 2275, 2339, 2387, 2411, 2443, 2451, 2523, 2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923, 2955, 2963, 3011, 3035, 3075, 3099]

private def chunk4 : List ℕ :=
  [3139, 3211, 3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067]

private def chunk5 : List ℕ :=
  [4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123]

private def chunk6 : List ℕ :=
  [5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147]

private def chunk7 : List ℕ :=
  [6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195]

private def chunk8 : List ℕ :=
  [7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163]

private lemma chunk1_ok : checkAll chunk1 = true := rfl
private lemma chunk2_ok : checkAll chunk2 = true := rfl
private lemma chunk3_ok : checkAll chunk3 = true := rfl
private lemma chunk4_ok : checkAll chunk4 = true := rfl
private lemma chunk5_ok : checkAll chunk5 = true := rfl
private lemma chunk6_ok : checkAll chunk6 = true := rfl
private lemma chunk7_ok : checkAll chunk7 = true := rfl
private lemma chunk8_ok : checkAll chunk8 = true := rfl

private lemma all_target_ok : checkAll (chunk1 ++ (chunk2 ++ (chunk3 ++ (chunk4 ++ (chunk5 ++ (chunk6 ++ (chunk7 ++ chunk8))))))) = true := by
  rw [checkAll_append, checkAll_append, checkAll_append, checkAll_append,
    checkAll_append, checkAll_append, checkAll_append]
  exact ⟨chunk1_ok, chunk2_ok, chunk3_ok, chunk4_ok, chunk5_ok, chunk6_ok, chunk7_ok, chunk8_ok⟩

end Arxiv180700908R1H1R1H1

theorem OMA.solution : OMA.R_arxiv_1807_00908_R1_H1_R1.H1 := by
  intro n _ hmem
  have hmem' : n % 8192 ∈ (Arxiv180700908R1H1R1H1.chunk1 ++ (Arxiv180700908R1H1R1H1.chunk2 ++ (Arxiv180700908R1H1R1H1.chunk3 ++ (Arxiv180700908R1H1R1H1.chunk4 ++ (Arxiv180700908R1H1R1H1.chunk5 ++ (Arxiv180700908R1H1R1H1.chunk6 ++ (Arxiv180700908R1H1R1H1.chunk7 ++ Arxiv180700908R1H1R1H1.chunk8))))))) := hmem
  have hok : Arxiv180700908R1H1R1H1.checkDrop 18 8192 (n % 8192) (n % 8192) = true :=
    Arxiv180700908R1H1R1H1.checkAll_mem _ Arxiv180700908R1H1R1H1.all_target_ok (n % 8192) hmem'
  have hdrop := Arxiv180700908R1H1R1H1.checkDrop_sound 18 8192 (n % 8192) (n % 8192) (n / 8192) hok
  have hdiv : 8192 * (n / 8192) + n % 8192 = n := by omega
  simpa only [hdiv] using hdrop
