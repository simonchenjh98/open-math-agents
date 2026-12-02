import OMAReductions.R_OeisA38107_conjecture_R2
import Mathlib

namespace OMA.OeisA38107R2H1

open Finset

private def maskAll : ℕ := (1 <<< 48400) - 1

private lemma maskAll_testBit (n : ℕ) (hn : n < 48400) : maskAll.testBit n = true := by
  unfold maskAll
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hn

private lemma bool_and_true (b : Bool) : (b && true) = b := by cases b <;> rfl
private lemma bool_true_and (b : Bool) : (true && b) = b := by cases b <;> rfl
private lemma bool_false_and (b : Bool) : (false && b) = false := by cases b <;> rfl
private lemma bool_or_false (b : Bool) : (b || false) = b := by cases b <;> rfl
private lemma bool_false_or (b : Bool) : (false || b) = b := by cases b <;> rfl

private def repAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, span, clip, acc =>
    repAux k (2 * span) clip ((acc ||| (acc <<< span)) &&& clip)

private lemma dvd_sub_of_dvd {d a b : ℕ} (hle : b ≤ a) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ a - b := by
  rcases ha with ⟨q1, hq1⟩
  rcases hb with ⟨q2, hq2⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.zero_mul] at hq1 hq2
    subst hq1; subst hq2; exact dvd_zero 0
  · have hq : q2 ≤ q1 := by nlinarith
    refine ⟨q1 - q2, ?_⟩
    have hsum : (q1 - q2) + q2 = q1 := by omega
    have hmul : d * (q1 - q2) + d * q2 = d * q1 := by
      rw [← Nat.mul_add, hsum]
    omega

private lemma repAux_testBit (d : ℕ) (hd : 0 < d) :
    ∀ (k span acc : ℕ), d ∣ span →
      (∀ n : ℕ, n < 48400 → acc.testBit n = true ↔ n < span ∧ d ∣ n) →
      ∀ n : ℕ, n < 48400 →
        (repAux k span maskAll acc).testBit n = true ↔ n < span * 2 ^ k ∧ d ∣ n
  | 0, span, acc, _, hacc, n, hn => by
    simpa [repAux] using hacc n hn
  | k + 1, span, acc, hdspan, hacc, n, hn => by
    simp only [repAux]
    have hstep : ∀ m : ℕ, m < 48400 →
        (((acc ||| (acc <<< span)) &&& maskAll).testBit m = true) ↔ m < 2 * span ∧ d ∣ m := by
      intro m hm
      rw [Nat.testBit_and, maskAll_testBit m hm, bool_and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      rcases Nat.lt_or_ge m span with hlt | hge
      · have hdf : decide (m ≥ span) = false := decide_eq_false (by omega)
        rw [hdf, bool_false_and, bool_or_false, hacc m hm]
        constructor
        · rintro ⟨_, hdm⟩; exact ⟨by omega, hdm⟩
        · rintro ⟨_, hdm⟩; exact ⟨hlt, hdm⟩
      · have hacc_f : acc.testBit m = false := by
          cases hb : acc.testBit m with
          | false => rfl
          | true =>
            have hlt' := ((hacc m hm).mp hb).1
            omega
        have hdt : decide (m ≥ span) = true := decide_eq_true hge
        rw [hacc_f, hdt, bool_false_or, bool_true_and, hacc (m - span) (by omega)]
        have hdvd_iff : d ∣ m - span ↔ d ∣ m := by
          constructor
          · intro hsub
            have heq : m - span + span = m := Nat.sub_add_cancel hge
            rw [← heq]
            exact dvd_add hsub hdspan
          · intro hm_dvd
            exact dvd_sub_of_dvd hge hm_dvd hdspan
        rw [hdvd_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have hih := repAux_testBit d hd k (2 * span) ((acc ||| (acc <<< span)) &&& maskAll)
      (dvd_mul_of_dvd_right hdspan 2) hstep n hn
    have hpow : 2 * span * 2 ^ k = span * 2 ^ (k + 1) := by
      rw [pow_succ]
      ring
    rwa [hpow] at hih

private lemma rep16_testBit {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (hn : n < 48400) :
    (repAux 16 d maskAll 1).testBit n = true ↔ d ∣ n := by
  have hbase : ∀ m : ℕ, m < 48400 → (1 : ℕ).testBit m = true ↔ m < d ∧ d ∣ m := by
    intro m _
    rw [show (1 : ℕ) = 2 ^ 1 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · intro hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨by omega, dvd_zero d⟩
    · rintro ⟨hmd, hdm⟩
      rcases hdm with ⟨q, rfl⟩
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · omega
      · have : d ≤ d * q := Nat.le_mul_of_pos_right d hq
        omega
  have h := repAux_testBit d (by omega) 16 d 1 dvd_rfl hbase n hn
  have hbig : 48400 ≤ d * 2 ^ 16 := by
    have : 2 * 2 ^ 16 ≤ d * 2 ^ 16 := Nat.mul_le_mul_right (2 ^ 16) hd
    omega
  rw [h]
  constructor
  · exact fun x => x.2
  · exact fun x => ⟨by omega, x⟩

private def compMaskAux : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if k + 1 < 2 then 0
    else compMaskAux k ||| (((repAux 16 (k + 1) maskAll 1) <<< (2 * (k + 1))) &&& maskAll)

private lemma compMaskAux_testBit :
    ∀ (m n : ℕ), n < 48400 →
      ((compMaskAux m).testBit n = true ↔ ∃ d : ℕ, 2 ≤ d ∧ d ≤ m ∧ 2 * d ≤ n ∧ d ∣ n)
  | 0, n, _ => by
    simp only [compMaskAux, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨d, hd2, hd0, _, _⟩
    omega
  | k + 1, n, hn => by
    simp only [compMaskAux]
    by_cases hk : k + 1 < 2
    · rw [if_pos hk, Nat.zero_testBit]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨d, hd2, hdk, _, _⟩
      omega
    · rw [if_neg hk, Nat.testBit_or, Nat.testBit_and, maskAll_testBit n hn, bool_and_true,
        Nat.testBit_shiftLeft]
      have hor : ∀ a b : Bool, (a || b) = true ↔ a = true ∨ b = true := by
        intro a b; cases a <;> cases b <;> simp
      have hand : ∀ a b : Bool, (a && b) = true ↔ a = true ∧ b = true := by
        intro a b; cases a <;> cases b <;> simp
      rw [hor, hand, decide_eq_true_eq, compMaskAux_testBit k n hn]
      constructor
      · rintro (⟨d, hd2, hdk, h2d, hdn⟩ | ⟨hge, hrep⟩)
        · exact ⟨d, hd2, by omega, h2d, hdn⟩
        · have hsub := (rep16_testBit (by omega : 2 ≤ k + 1) (n - 2 * (k + 1)) (by omega)).mp hrep
          have hdn : k + 1 ∣ n := by
            have heq : n - 2 * (k + 1) + 2 * (k + 1) = n := Nat.sub_add_cancel hge
            rw [← heq]
            exact dvd_add hsub (dvd_mul_left (k + 1) 2)
          exact ⟨k + 1, by omega, le_rfl, hge, hdn⟩
      · rintro ⟨d, hd2, hdk, h2d, hdn⟩
        by_cases hdeq : d = k + 1
        · subst hdeq
          right
          refine ⟨h2d, (rep16_testBit hd2 (n - 2 * d) (by omega)).mpr ?_⟩
          exact dvd_sub_of_dvd h2d hdn (dvd_mul_left d 2)
        · left
          exact ⟨d, hd2, by omega, h2d, hdn⟩

private def primeMask : ℕ := (maskAll ^^^ 3) &&& (maskAll ^^^ compMaskAux 220)

private lemma primeMask_testBit (n : ℕ) (hn : n < 48400) :
    primeMask.testBit n = true ↔ n.Prime := by
  unfold primeMask
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, maskAll_testBit n hn]
  have h1 : ∀ a b : Bool, ((true ^^ a) && (true ^^ b)) = true ↔ a = false ∧ b = false := by
    intro a b; cases a <;> cases b <;> simp
  rw [h1, show (3 : ℕ) = 2 ^ 2 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  have h3 : (decide (n < 2) = false) ↔ 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · rw [decide_eq_true hlt]
      exact ⟨fun h => False.elim (Bool.false_ne_true h.symm), fun h => by omega⟩
    · rw [decide_eq_false (by omega : ¬ n < 2)]
      exact ⟨fun _ => hge, fun _ => rfl⟩
  have hcomp : ((compMaskAux 220).testBit n = false) ↔
      ¬ (∃ d : ℕ, 2 ≤ d ∧ d ≤ 220 ∧ 2 * d ≤ n ∧ d ∣ n) := by
    rw [← compMaskAux_testBit 220 n hn]
    cases (compMaskAux 220).testBit n <;> simp
  rw [h3, hcomp]
  constructor
  · rintro ⟨hn2, hno⟩
    by_contra hnp
    set d : ℕ := n.minFac
    have hdp : d.Prime := Nat.minFac_prime (by omega)
    have hdn : d ∣ n := Nat.minFac_dvd n
    have hdsq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hd2 : 2 ≤ d := hdp.two_le
    have hd220 : d ≤ 220 := by nlinarith
    have h2d : 2 * d ≤ n := by nlinarith
    exact hno ⟨d, hd2, hd220, h2d, hdn⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨d, hd2, _, h2d, hdn⟩
    rcases hp.eq_one_or_self_of_dvd d hdn with rfl | rfl <;> omega

private def pop4 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 3
  | 12 => 2
  | 13 => 3
  | 14 => 3
  | _ => 4

private lemma pop4_eq (x : ℕ) (hx : x < 16) :
    pop4 x = ((Finset.range 4).filter (fun j => x.testBit j = true)).card := by
  interval_cases x <;> decide

private lemma pop4_mod (m : ℕ) :
    pop4 (m % 16) = ((Finset.range 4).filter (fun j => m.testBit j = true)).card := by
  rw [pop4_eq (m % 16) (Nat.mod_lt m (by decide))]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hb⟩
    rw [show (16 : ℕ) = 2 ^ 4 by rfl, Nat.testBit_mod_two_pow, decide_eq_true hj, bool_true_and] at hb
    exact ⟨hj, hb⟩
  · rintro ⟨hj, hb⟩
    refine ⟨hj, ?_⟩
    rw [show (16 : ℕ) = 2 ^ 4 by rfl, Nat.testBit_mod_two_pow, decide_eq_true hj, bool_true_and]
    exact hb

private def popBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => pop4 (m % 16) + popBits k (m >>> 4)

private lemma popBits_eq :
    ∀ (k m : ℕ), popBits k m = ((Finset.range (4 * k)).filter (fun j => m.testBit j = true)).card
  | 0, m => by simp [popBits]
  | k + 1, m => by
    simp only [popBits, pop4_mod, popBits_eq k (m >>> 4)]
    have hsplit : (Finset.range (4 * (k + 1))).filter (fun j => m.testBit j = true) =
        (Finset.range 4).filter (fun j => m.testBit j = true) ∪
          ((Finset.range (4 * k)).filter (fun j => (m >>> 4).testBit j = true)).image (· + 4) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hx, hb⟩
        rcases Nat.lt_or_ge x 4 with hlt | hge
        · exact Or.inl ⟨hlt, hb⟩
        · right
          refine ⟨x - 4, ⟨by omega, ?_⟩, by omega⟩
          rw [Nat.testBit_shiftRight, show 4 + (x - 4) = x by omega]
          exact hb
      · rintro (⟨hlt, hb⟩ | ⟨j, ⟨hj, hb⟩, rfl⟩)
        · exact ⟨by omega, hb⟩
        · refine ⟨by omega, ?_⟩
          rw [Nat.testBit_shiftRight, Nat.add_comm] at hb
          exact hb
    have hdisj : Disjoint ((Finset.range 4).filter (fun j => m.testBit j = true))
        (((Finset.range (4 * k)).filter (fun j => (m >>> 4).testBit j = true)).image (· + 4)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
      rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => by omega)]

private def popRem : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, m => (if m.testBit 0 then 1 else 0) + popRem r (m >>> 1)

private lemma popRem_eq :
    ∀ (r m : ℕ), popRem r m = ((Finset.range r).filter (fun j => m.testBit j = true)).card
  | 0, m => by simp [popRem]
  | r + 1, m => by
    simp only [popRem, popRem_eq r (m >>> 1)]
    have hsplit : (Finset.range (r + 1)).filter (fun j => m.testBit j = true) =
        ((Finset.range 1).filter (fun j => m.testBit j = true)) ∪
          ((Finset.range r).filter (fun j => (m >>> 1).testBit j = true)).image (· + 1) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hx, hb⟩
        cases x with
        | zero => exact Or.inl ⟨by omega, hb⟩
        | succ j =>
          right
          refine ⟨j, ⟨by omega, ?_⟩, rfl⟩
          rw [Nat.testBit_shiftRight, Nat.add_comm]
          exact hb
      · rintro (⟨hlt, hb⟩ | ⟨j, ⟨hj, hb⟩, rfl⟩)
        · exact ⟨by omega, hb⟩
        · refine ⟨by omega, ?_⟩
          rw [Nat.testBit_shiftRight, Nat.add_comm] at hb
          exact hb
    have hdisj : Disjoint ((Finset.range 1).filter (fun j => m.testBit j = true))
        (((Finset.range r).filter (fun j => (m >>> 1).testBit j = true)).image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
      rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
      omega
    have h0 : ((Finset.range 1).filter (fun j => m.testBit j = true)).card =
        if m.testBit 0 then 1 else 0 := by
      cases hb : m.testBit 0 with
      | true =>
        have heq : (Finset.range 1).filter (fun j => m.testBit j = true) = {0} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hj, _⟩; omega
          · rintro rfl; exact ⟨by omega, hb⟩
        simp [heq]
      | false =>
        have heq : (Finset.range 1).filter (fun j => m.testBit j = true) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro ⟨hj, hbj⟩
          have hj0 : j = 0 := by omega
          subst hj0
          rw [hb] at hbj
          exact Bool.false_ne_true hbj
        simp [heq]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, h0,
      Finset.card_image_of_injective _ (fun a b h => by omega)]

private def popSlice (m lo hi : ℕ) : ℕ :=
  let len := hi - lo
  let sh := m >>> lo
  popBits (len / 4) sh + popRem (len % 4) (sh >>> (4 * (len / 4)))

private lemma popSlice_eq (m lo hi : ℕ) (hle : lo ≤ hi) :
    popSlice m lo hi = ((Finset.Ico lo hi).filter (fun j => m.testBit j = true)).card := by
  unfold popSlice
  dsimp only
  rw [popBits_eq, popRem_eq]
  set q : ℕ := (hi - lo) / 4
  set r : ℕ := (hi - lo) % 4
  have hqr : 4 * q + r = hi - lo := Nat.div_add_mod (hi - lo) 4
  have hsplit : (Finset.Ico lo hi).filter (fun j => m.testBit j = true) =
      ((Finset.range (4 * q)).filter (fun j => (m >>> lo).testBit j = true)).image (· + lo) ∪
      ((Finset.range r).filter (fun j => ((m >>> lo) >>> (4 * q)).testBit j = true)).image
        (· + (lo + 4 * q)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hb⟩
      rcases Nat.lt_or_ge x (lo + 4 * q) with hlt | hge
      · left
        refine ⟨x - lo, ⟨by omega, ?_⟩, by omega⟩
        rw [Nat.testBit_shiftRight, show lo + (x - lo) = x by omega]
        exact hb
      · right
        refine ⟨x - (lo + 4 * q), ⟨by omega, ?_⟩, by omega⟩
        rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
          show lo + (4 * q + (x - (lo + 4 * q))) = x by omega]
        exact hb
    · rintro (⟨j, ⟨hj, hb⟩, rfl⟩ | ⟨j, ⟨hj, hb⟩, rfl⟩)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.testBit_shiftRight, Nat.add_comm] at hb
        exact hb
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
          show lo + (4 * q + j) = j + (lo + 4 * q) by omega] at hb
        exact hb
  have hdisj : Disjoint
      (((Finset.range (4 * q)).filter (fun j => (m >>> lo).testBit j = true)).image (· + lo))
      (((Finset.range r).filter (fun j => ((m >>> lo) >>> (4 * q)).testBit j = true)).image
        (· + (lo + 4 * q))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j2, _, heq⟩
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_image_of_injective _ (fun a b h => by omega)]

private def checkTable (m : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | i, acc, v :: rest =>
    let acc' := acc + popSlice m (i * i) ((i + 1) * (i + 1))
    Nat.beq acc' v && checkTable m (i + 1) acc' rest

private lemma checkTable_sound (m : ℕ) :
    ∀ (L : List ℕ) (i0 acc : ℕ),
      acc = ((Finset.range (i0 * i0)).filter (fun j => m.testBit j = true)).card →
      checkTable m i0 acc L = true →
      ∀ k : ℕ, k < L.length →
        ((Finset.range ((i0 + k + 1) * (i0 + k + 1))).filter (fun j => m.testBit j = true)).card =
          L.getD k 0
  | [], _, _, _, _, k, hk => by simp at hk
  | v :: rest, i0, acc, hacc, hok, k, hk => by
    simp only [checkTable] at hok
    rcases Bool.and_eq_true_iff.mp hok with ⟨hbeq, hrest⟩
    have hv : acc + popSlice m (i0 * i0) ((i0 + 1) * (i0 + 1)) = v := Nat.beq_eq.mp hbeq
    have hle : i0 * i0 ≤ (i0 + 1) * (i0 + 1) := by nlinarith
    have hsplit : (Finset.range ((i0 + 1) * (i0 + 1))).filter (fun j => m.testBit j = true) =
        (Finset.range (i0 * i0)).filter (fun j => m.testBit j = true) ∪
          (Finset.Ico (i0 * i0) ((i0 + 1) * (i0 + 1))).filter (fun j => m.testBit j = true) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint
        ((Finset.range (i0 * i0)).filter (fun j => m.testBit j = true))
        ((Finset.Ico (i0 * i0) ((i0 + 1) * (i0 + 1))).filter (fun j => m.testBit j = true)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj2).1).1
      omega
    have hacc' : acc + popSlice m (i0 * i0) ((i0 + 1) * (i0 + 1)) =
        ((Finset.range ((i0 + 1) * (i0 + 1))).filter (fun j => m.testBit j = true)).card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hacc,
        popSlice_eq m (i0 * i0) ((i0 + 1) * (i0 + 1)) hle]
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      rw [← hacc', hv]
    | succ k' =>
      dsimp only [List.length] at hk
      simp only [List.getD_cons_succ]
      have hidx : i0 + (k' + 1) + 1 = (i0 + 1) + k' + 1 := by omega
      rw [hidx]
      exact checkTable_sound m rest (i0 + 1) (acc + popSlice m (i0 * i0) ((i0 + 1) * (i0 + 1)))
        hacc' hrest k' (by omega)

private def aVals : List ℕ := [
  0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48,
  54, 61, 66, 72, 78, 85, 92, 99, 105, 114, 122, 129, 137, 146, 154,
  162, 172, 181, 191, 200, 210, 219, 228, 240, 251, 263, 274, 283, 295, 306,
  319, 329, 342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487, 503,
  519, 532, 549, 564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722, 739,
  757, 779, 793, 811, 834, 847, 867, 886, 906, 923, 939, 960, 982, 1000, 1018,
  1038, 1058, 1077, 1100, 1121, 1142, 1163, 1185, 1208, 1229, 1252, 1274, 1294, 1315, 1336,
  1357, 1381, 1400, 1423, 1447, 1471, 1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667, 1686,
  1715, 1743, 1766, 1796, 1821, 1848, 1877, 1900, 1924, 1948, 1976, 2004, 2032, 2057, 2088,
  2118, 2141, 2163, 2190, 2223, 2248, 2281, 2310, 2334, 2366, 2392, 2426, 2456, 2489, 2515,
  2547, 2580, 2607, 2637, 2672, 2702, 2729, 2757, 2788, 2818, 2851, 2883, 2915, 2951, 2980,
  3010, 3043, 3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302, 3338, 3377, 3407, 3436, 3476,
  3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868, 3908, 3945, 3986, 4018,
  4052, 4089, 4127, 4164, 4203, 4236, 4271, 4313, 4352, 4396, 4436, 4480, 4515, 4551, 4589,
  4627, 4669, 4707, 4743, 4781, 4821, 4857, 4899, 4942
]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
private lemma table_ok : checkTable primeMask 0 0 aVals = true := by
  decide +kernel

private lemma a_eq_aVals (i : ℕ) (hi1 : 1 ≤ i) (hi219 : i ≤ 219) :
    OeisA38107.a i = aVals.getD (i - 1) 0 := by
  have hlen : aVals.length = 219 := by decide
  have hchk := checkTable_sound primeMask aVals 0 0 (by simp) table_ok (i - 1) (by omega)
  have hidx : 0 + (i - 1) + 1 = i := by omega
  rw [hidx] at hchk
  rw [← hchk]
  unfold OeisA38107.a
  rw [Nat.primesBelow_eq_filter_range, sq]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hp⟩
    have hj_lt : j < 48400 := by nlinarith
    exact ⟨hj, (primeMask_testBit j hj_lt).mpr hp⟩
  · rintro ⟨hj, hb⟩
    have hj_lt : j < 48400 := by nlinarith
    exact ⟨hj, (primeMask_testBit j hj_lt).mp hb⟩

private def D_SCALE : ℕ := 10000000

private def checkPos : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.blt 0 x && checkPos xs

private lemma checkPos_sound :
    ∀ (L : List ℕ), checkPos L = true → ∀ k : ℕ, k < L.length → 0 < L.getD k 0
  | [], _, k, hk => by simp at hk
  | x :: xs, hok, k, hk => by
    simp only [checkPos] at hok
    rcases Bool.and_eq_true_iff.mp hok with ⟨hx, hxs⟩
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      exact Nat.blt_eq.mp hx
    | succ k' =>
      dsimp only [List.length] at hk
      simp only [List.getD_cons_succ]
      exact checkPos_sound xs hxs k' (by omega)

private lemma aVals_tail_pos : checkPos aVals.tail = true := by
  decide +kernel

private lemma aVals_pos (i : ℕ) (hlo : 2 ≤ i) (hhi : i ≤ 219) : 0 < aVals.getD (i - 1) 0 := by
  have hlen : aVals.tail.length = 218 := by decide
  have htail : ∀ k : ℕ, aVals.getD (k + 1) 0 = aVals.tail.getD k 0 := by
    intro k
    cases h : aVals with
    | nil =>
      have h0 : aVals.length = 219 := by decide
      rw [h] at h0
      simp at h0
    | cons x xs =>
      dsimp only [List.tail]
      exact List.getD_cons_succ
  have hi1 : i - 1 = (i - 2) + 1 := by omega
  rw [hi1, htail (i - 2)]
  exact checkPos_sound aVals.tail aVals_tail_pos (i - 2) (by omega)

private def sumCeilRec : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, len + 1 =>
    let v := aVals.getD (lo - 1) 0
    (D_SCALE + v - 1) / v + sumCeilRec (lo + 1) len

private def sumFloorRec : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, len + 1 =>
    let v := aVals.getD (lo - 1) 0
    D_SCALE / v + sumFloorRec (lo + 1) len

private lemma sumCeilRec_eq :
    ∀ (len lo : ℕ), sumCeilRec lo len =
      ∑ i ∈ Finset.Ico lo (lo + len),
        (D_SCALE + aVals.getD (i - 1) 0 - 1) / aVals.getD (i - 1) 0
  | 0, lo => by simp [sumCeilRec]
  | len + 1, lo => by
    simp only [sumCeilRec]
    dsimp only
    rw [sumCeilRec_eq len (lo + 1)]
    have hsplit : Finset.Ico lo (lo + (len + 1)) =
        insert lo (Finset.Ico (lo + 1) (lo + 1 + len)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : lo ∉ Finset.Ico (lo + 1) (lo + 1 + len) := by
      simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnot]

private lemma sumFloorRec_eq :
    ∀ (len lo : ℕ), sumFloorRec lo len =
      ∑ i ∈ Finset.Ico lo (lo + len), D_SCALE / aVals.getD (i - 1) 0
  | 0, lo => by simp [sumFloorRec]
  | len + 1, lo => by
    simp only [sumFloorRec]
    dsimp only
    rw [sumFloorRec_eq len (lo + 1)]
    have hsplit : Finset.Ico lo (lo + (len + 1)) =
        insert lo (Finset.Ico (lo + 1) (lo + 1 + len)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : lo ∉ Finset.Ico (lo + 1) (lo + 1 + len) := by
      simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnot]

private lemma sum_inv_le_of_ceil (lo hi : ℕ) (hlo : 3 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 219) :
    ∑ i ∈ Finset.Icc lo hi, (1 : ℝ) / (OeisA38107.a i : ℝ) ≤
      (sumCeilRec lo (hi - lo + 1) : ℝ) / (D_SCALE : ℝ) := by
  have hIcc : Finset.Icc lo hi = Finset.Ico lo (lo + (hi - lo + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [sumCeilRec_eq, ← hIcc, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi_mem => ?_
  rcases Finset.mem_Icc.mp hi_mem with ⟨hi_lo, hi_hi⟩
  rw [a_eq_aVals i (by omega) (by omega)]
  set v : ℕ := aVals.getD (i - 1) 0
  have hv_pos : 0 < v := aVals_pos i (by omega) (by omega)
  have hD_pos : (0 : ℝ) < (D_SCALE : ℝ) := by unfold D_SCALE; norm_num
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
  have hnat : D_SCALE ≤ ((D_SCALE + v - 1) / v) * v := by
    have hdm := Nat.div_add_mod (D_SCALE + v - 1) v
    have hml := Nat.mod_lt (D_SCALE + v - 1) hv_pos
    rw [Nat.mul_comm]
    omega
  have hreal : (D_SCALE : ℝ) ≤ (((D_SCALE + v - 1) / v : ℕ) : ℝ) * (v : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_div_iff₀ hvR hD_pos]
  linarith

private lemma sum_inv_ge_of_floor (lo hi : ℕ) (hlo : 3 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 219) :
    (sumFloorRec lo (hi - lo + 1) : ℝ) / (D_SCALE : ℝ) ≤
      ∑ i ∈ Finset.Icc lo hi, (1 : ℝ) / (OeisA38107.a i : ℝ) := by
  have hIcc : Finset.Icc lo hi = Finset.Ico lo (lo + (hi - lo + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [sumFloorRec_eq, ← hIcc, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi_mem => ?_
  rcases Finset.mem_Icc.mp hi_mem with ⟨hi_lo, hi_hi⟩
  rw [a_eq_aVals i (by omega) (by omega)]
  set v : ℕ := aVals.getD (i - 1) 0
  have hv_pos : 0 < v := aVals_pos i (by omega) (by omega)
  have hD_pos : (0 : ℝ) < (D_SCALE : ℝ) := by unfold D_SCALE; norm_num
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
  have hnat : (D_SCALE / v) * v ≤ D_SCALE := Nat.div_mul_le_self D_SCALE v
  have hreal : ((D_SCALE / v : ℕ) : ℝ) * (v : ℝ) ≤ (D_SCALE : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_div_iff₀ hD_pos hvR]
  linarith

private lemma check_u3_17 : sumCeilRec 3 15 ≤ D_SCALE := by decide +kernel
private lemma check_l3_18 : 3001 * D_SCALE ≤ 3000 * sumFloorRec 3 16 := by decide +kernel
private lemma check_u4_73 : sumCeilRec 4 70 ≤ D_SCALE := by decide +kernel
private lemma check_l4_74 : 3001 * D_SCALE ≤ 3000 * sumFloorRec 4 71 := by decide +kernel
private lemma check_u5_219 : sumCeilRec 5 215 ≤ 9086200 := by decide +kernel

private lemma a_eq_primeCounting {i : ℕ} (hi : 2 ≤ i) :
    OeisA38107.a i = Nat.primeCounting (i ^ 2) := by
  unfold OeisA38107.a
  have hnp : ¬ (i ^ 2).Prime := by
    intro hp
    have hdvd : i ∣ i ^ 2 := by rw [sq]; exact dvd_mul_right i i
    rcases hp.eq_one_or_self_of_dvd i hdvd with h1 | h2
    · omega
    · nlinarith
  have hsucc : Nat.primesBelow (i ^ 2 + 1) = Nat.primesBelow (i ^ 2) := by
    ext p
    simp only [Nat.primesBelow_eq_filter_range, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp_lt, hp⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp_lt) with hlt | heq
      · exact ⟨hlt, hp⟩
      · rw [heq] at hp
        exact absurd hp hnp
    · rintro ⟨hp_lt, hp⟩
      exact ⟨by omega, hp⟩
  rw [← hsucc]
  change (Nat.primesLE (i ^ 2)).card = Nat.primeCounting (i ^ 2)
  exact Nat.primesLE_card_eq_primeCounting (i ^ 2)

private lemma inv_a_le_log_div_sq {i : ℕ} (hi : 220 ≤ i) :
    (1 : ℝ) / (OeisA38107.a i : ℝ) ≤ (100 / 34 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2) := by
  rw [a_eq_primeCounting (by omega)]
  have hiR : (220 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_ne : (i : ℝ) ≠ 0 := by linarith
  have hlogi_pos : 0 < Real.log (i : ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge (i ^ 2)
  have hlog_sq : Real.log ((i ^ 2 : ℕ) : ℝ) = 2 * Real.log (i : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hlog_p1 : Real.log (((i ^ 2 : ℕ) : ℝ) + 1) ≤ 2 * (i : ℝ) := by
    have hle1 : ((i ^ 2 : ℕ) : ℝ) + 1 ≤ ((i : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith
    have h1 : Real.log (((i ^ 2 : ℕ) : ℝ) + 1) ≤ Real.log (((i : ℝ) + 1) ^ 2) :=
      Real.log_le_log (by positivity) hle1
    have h2 : Real.log (((i : ℝ) + 1) ^ 2) = 2 * Real.log ((i : ℝ) + 1) := by
      rw [Real.log_pow]; push_cast; ring
    have h3 : Real.log ((i : ℝ) + 1) ≤ (i : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (i : ℝ) + 1)
      linarith
    linarith
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hnum : (68 / 100 : ℝ) * (i : ℝ) ^ 2 ≤
      ((i ^ 2 : ℕ) : ℝ) * Real.log 2 - Real.log (((i ^ 2 : ℕ) : ℝ) + 1) := by
    have hmul2 : (693 / 1000 : ℝ) * (i : ℝ) ^ 2 ≤ (i : ℝ) ^ 2 * Real.log 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlog2.le (sq_nonneg (i : ℝ))
    push_cast at hlog_p1 ⊢
    nlinarith
  have h2log : 0 < 2 * Real.log (i : ℝ) := by positivity
  have hlower : (34 / 100 : ℝ) * (i : ℝ) ^ 2 / Real.log (i : ℝ) ≤
      (Nat.primeCounting (i ^ 2) : ℝ) := by
    calc (34 / 100 : ℝ) * (i : ℝ) ^ 2 / Real.log (i : ℝ)
        = ((68 / 100 : ℝ) * (i : ℝ) ^ 2) / (2 * Real.log (i : ℝ)) := by ring
      _ ≤ (((i ^ 2 : ℕ) : ℝ) * Real.log 2 - Real.log (((i ^ 2 : ℕ) : ℝ) + 1)) /
            Real.log ((i ^ 2 : ℕ) : ℝ) := by
          rw [hlog_sq, div_le_div_iff₀ h2log h2log]
          exact mul_le_mul_of_nonneg_right hnum h2log.le
      _ ≤ (Nat.primeCounting (i ^ 2) : ℝ) := hpi
  have hpos_low : 0 < (34 / 100 : ℝ) * (i : ℝ) ^ 2 / Real.log (i : ℝ) := by positivity
  calc (1 : ℝ) / (Nat.primeCounting (i ^ 2) : ℝ)
      ≤ 1 / ((34 / 100 : ℝ) * (i : ℝ) ^ 2 / Real.log (i : ℝ)) :=
        one_div_le_one_div_of_le hpos_low hlower
    _ = (100 / 34 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2) := by
        field_simp [hlogi_pos.ne', hi_ne]
        ring

private def gTail (x : ℝ) : ℝ := (Real.log x + 101 / 100) / x

private lemma log_div_sq_le_gTail_diff {i : ℕ} (hi : 101 ≤ i) :
    Real.log (i : ℝ) / (i : ℝ) ^ 2 ≤ gTail ((i : ℝ) - 1) - gTail (i : ℝ) := by
  have hiR : (101 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
  have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith
  have hprod_pos : (0 : ℝ) < (i : ℝ) * ((i : ℝ) - 1) := mul_pos hi_pos hi1_pos
  have hlogi_nonneg : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by linarith)
  have hlog_step : Real.log (i : ℝ) - Real.log ((i : ℝ) - 1) ≤ 1 / ((i : ℝ) - 1) := by
    rw [← Real.log_div hi_pos.ne' hi1_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hi_pos hi1_pos)
    have h2 : (i : ℝ) / ((i : ℝ) - 1) - 1 = 1 / ((i : ℝ) - 1) := by
      field_simp [hi1_pos.ne']
      ring
    linarith
  have hmul : (i : ℝ) * (Real.log (i : ℝ) - Real.log ((i : ℝ) - 1)) ≤ 101 / 100 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_step hi_pos.le
    have h2 : (i : ℝ) * (1 / ((i : ℝ) - 1)) ≤ 101 / 100 := by
      have heq : (i : ℝ) * (1 / ((i : ℝ) - 1)) = (i : ℝ) / ((i : ℝ) - 1) := by ring
      rw [heq, div_le_iff₀ hi1_pos]
      linarith
    linarith
  have hnum : Real.log (i : ℝ) ≤
      (i : ℝ) * (Real.log ((i : ℝ) - 1) + 101 / 100) -
        ((i : ℝ) - 1) * (Real.log (i : ℝ) + 101 / 100) := by
    linarith
  have hdiff : gTail ((i : ℝ) - 1) - gTail (i : ℝ) =
      ((i : ℝ) * (Real.log ((i : ℝ) - 1) + 101 / 100) -
        ((i : ℝ) - 1) * (Real.log (i : ℝ) + 101 / 100)) / ((i : ℝ) * ((i : ℝ) - 1)) := by
    unfold gTail
    field_simp [hi_pos.ne', hi1_pos.ne']
    ring
  calc Real.log (i : ℝ) / (i : ℝ) ^ 2
      ≤ Real.log (i : ℝ) / ((i : ℝ) * ((i : ℝ) - 1)) := by
        rw [div_le_div_iff₀ (by positivity) hprod_pos]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hlogi_nonneg
    _ ≤ gTail ((i : ℝ) - 1) - gTail (i : ℝ) := by
        rw [hdiff, div_le_div_iff₀ hprod_pos hprod_pos]
        exact mul_le_mul_of_nonneg_right hnum hprod_pos.le

private lemma sum_gTail_diff (M : ℕ) (hM : 2 ≤ M) :
    ∀ K : ℕ, M ≤ K →
      ∑ i ∈ Finset.Icc M K, (gTail ((i : ℝ) - 1) - gTail (i : ℝ)) =
        gTail ((M : ℝ) - 1) - gTail (K : ℝ) := by
  intro K hMK
  induction K, hMK using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc M k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hcast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [hcast]
    ring

private lemma tail_sum_le (M K : ℕ) (hM : 220 ≤ M) :
    ∑ i ∈ Finset.Icc M K, (1 : ℝ) / (OeisA38107.a i : ℝ) ≤
      (100 / 34 : ℝ) * gTail ((M : ℝ) - 1) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (220 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hgM_nonneg : 0 ≤ gTail ((M : ℝ) - 1) := by
    unfold gTail
    have : 0 ≤ Real.log ((M : ℝ) - 1) := Real.log_nonneg hM1
    positivity
  by_cases hMK : M ≤ K
  · have hgK_nonneg : 0 ≤ gTail (K : ℝ) := by
      unfold gTail
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
        have : (220 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hM.trans hMK)
        linarith
      have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK1
      positivity
    calc ∑ i ∈ Finset.Icc M K, (1 : ℝ) / (OeisA38107.a i : ℝ)
        ≤ ∑ i ∈ Finset.Icc M K, (100 / 34 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i hi =>
            inv_a_le_log_div_sq (hM.trans (Finset.mem_Icc.mp hi).1)
      _ = (100 / 34 : ℝ) * ∑ i ∈ Finset.Icc M K, Real.log (i : ℝ) / (i : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (100 / 34 : ℝ) * ∑ i ∈ Finset.Icc M K, (gTail ((i : ℝ) - 1) - gTail (i : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun i hi =>
            log_div_sq_le_gTail_diff (by have := (Finset.mem_Icc.mp hi).1; omega)
      _ = (100 / 34 : ℝ) * (gTail ((M : ℝ) - 1) - gTail (K : ℝ)) := by
          rw [sum_gTail_diff M (by omega) K hMK]
      _ ≤ (100 / 34 : ℝ) * gTail ((M : ℝ) - 1) := by linarith
  · have hempty : Finset.Icc M K = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    positivity

end OMA.OeisA38107R2H1

theorem OMA.solution : OMA.R_OeisA38107_conjecture_R2.H1 := by
  have hlog2_lt : Real.log 2 < 6932 / 10000 := by
    have := Real.log_two_lt_d9
    linarith
  have hD_eq : (OMA.OeisA38107R2H1.D_SCALE : ℝ) = 10000000 := by
    unfold OMA.OeisA38107R2H1.D_SCALE
    norm_num
  have h5_219 : ∑ i ∈ Finset.Icc 5 219, (1 : ℝ) / (OeisA38107.a i : ℝ) ≤ 9086200 / 10000000 := by
    have h1 := OMA.OeisA38107R2H1.sum_inv_le_of_ceil 5 219 (by decide) (by decide) (by decide)
    have h2 : (OMA.OeisA38107R2H1.sumCeilRec 5 215 : ℝ) ≤ 9086200 := by
      exact_mod_cast OMA.OeisA38107R2H1.check_u5_219
    rw [show 219 - 5 + 1 = 215 by decide, hD_eq] at h1
    linarith
  have htail220 : ∀ K : ℕ, ∑ i ∈ Finset.Icc 220 K, (1 : ℝ) / (OeisA38107.a i : ℝ) < 9 / 100 := by
    intro K
    have h1 := OMA.OeisA38107R2H1.tail_sum_le 220 K le_rfl
    have h220 : ((220 : ℕ) : ℝ) - 1 = 219 := by norm_num
    rw [h220] at h1
    have hlog219 : Real.log (219 : ℝ) < 8 * (6932 / 10000 : ℝ) := by
      have hlt : Real.log (219 : ℝ) < Real.log ((2 : ℝ) ^ 8) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlt
      push_cast at hlt
      linarith
    have hg : OMA.OeisA38107R2H1.gTail 219 < (8 * (6932 / 10000 : ℝ) + 101 / 100) / 219 := by
      unfold OMA.OeisA38107R2H1.gTail
      linarith
    linarith
  refine ⟨fun K => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · by_cases hK : K ≤ 219
    · have hsub : Finset.Icc 5 K ⊆ Finset.Icc 5 219 := fun x hx => by
        rw [Finset.mem_Icc] at hx ⊢; omega
      have hle : ∑ i ∈ Finset.Icc 5 K, (1 : ℝ) / (OeisA38107.a i : ℝ) ≤
          ∑ i ∈ Finset.Icc 5 219, (1 : ℝ) / (OeisA38107.a i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      linarith
    · have hsplit : Finset.Icc 5 K = Finset.Icc 5 219 ∪ Finset.Icc 220 K := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 5 219) (Finset.Icc 220 K) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      linarith [htail220 K]
  · have h1 := OMA.OeisA38107R2H1.tail_sum_le 262144 K (by decide)
    have h262 : ((262144 : ℕ) : ℝ) - 1 = 262143 := by norm_num
    rw [h262] at h1
    have hlog262 : Real.log (262143 : ℝ) < 18 * (6932 / 10000 : ℝ) := by
      have hlt : Real.log (262143 : ℝ) < Real.log ((2 : ℝ) ^ 18) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlt
      push_cast at hlt
      linarith
    have hg : OMA.OeisA38107R2H1.gTail 262143 <
        (18 * (6932 / 10000 : ℝ) + 101 / 100) / 262143 := by
      unfold OMA.OeisA38107R2H1.gTail
      linarith
    linarith
  · have h1 := OMA.OeisA38107R2H1.sum_inv_le_of_ceil 3 17 (by decide) (by decide) (by decide)
    have h2 : (OMA.OeisA38107R2H1.sumCeilRec 3 15 : ℝ) ≤ (OMA.OeisA38107R2H1.D_SCALE : ℝ) := by
      exact_mod_cast OMA.OeisA38107R2H1.check_u3_17
    rw [show 17 - 3 + 1 = 15 by decide, hD_eq] at h1
    rw [hD_eq] at h2
    linarith
  · have h1 := OMA.OeisA38107R2H1.sum_inv_ge_of_floor 3 18 (by decide) (by decide) (by decide)
    have h2 : (3001 : ℝ) * (OMA.OeisA38107R2H1.D_SCALE : ℝ) ≤
        3000 * (OMA.OeisA38107R2H1.sumFloorRec 3 16 : ℝ) := by
      exact_mod_cast OMA.OeisA38107R2H1.check_l3_18
    rw [show 18 - 3 + 1 = 16 by decide, hD_eq] at h1
    rw [hD_eq] at h2
    linarith
  · have h1 := OMA.OeisA38107R2H1.sum_inv_le_of_ceil 4 73 (by decide) (by decide) (by decide)
    have h2 : (OMA.OeisA38107R2H1.sumCeilRec 4 70 : ℝ) ≤ (OMA.OeisA38107R2H1.D_SCALE : ℝ) := by
      exact_mod_cast OMA.OeisA38107R2H1.check_u4_73
    rw [show 73 - 4 + 1 = 70 by decide, hD_eq] at h1
    rw [hD_eq] at h2
    linarith
  · have h1 := OMA.OeisA38107R2H1.sum_inv_ge_of_floor 4 74 (by decide) (by decide) (by decide)
    have h2 : (3001 : ℝ) * (OMA.OeisA38107R2H1.D_SCALE : ℝ) ≤
        3000 * (OMA.OeisA38107R2H1.sumFloorRec 4 71 : ℝ) := by
      exact_mod_cast OMA.OeisA38107R2H1.check_l4_74
    rw [show 74 - 4 + 1 = 71 by decide, hD_eq] at h1
    rw [hD_eq] at h2
    linarith
