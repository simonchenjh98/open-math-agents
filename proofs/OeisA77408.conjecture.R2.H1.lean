import OMAReductions.R_OeisA77408_conjecture_R2
import Mathlib

namespace OeisA77408H1

open OeisA77408

private lemma ofDigits_append_zero (l : List ℕ) :
    Nat.ofDigits 3 (l ++ [0]) = Nat.ofDigits 3 l := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih]

private lemma ofDigits_eq_sum (l : List ℕ) :
    Nat.ofDigits 3 l = ∑ i ∈ Finset.range l.length, l.getD i 0 * 3 ^ i := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    rw [Finset.mul_sum]
    have hterm : ∑ i ∈ Finset.range xs.length, 3 * (xs.getD i 0 * 3 ^ i) =
        ∑ i ∈ Finset.range xs.length, xs.getD i 0 * (3 * 3 ^ i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hterm, add_comm]

private lemma getD_lt_three :
    ∀ (l : List ℕ) (i : ℕ), (∀ x ∈ l, x < 3) → l.getD i 0 < 3
  | [], _, _ => by simp
  | x :: _, 0, h => by simp [h x List.mem_cons_self]
  | x :: xs, i + 1, h => by
    simp only [List.getD_cons_succ]
    exact getD_lt_three xs i (fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma getD_reverse_eq (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  have hi' : i < l.reverse.length := by simpa using hi
  have hj : l.length - 1 - i < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hi',
    List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj,
    List.getElem_reverse]

private lemma sum_digits_lt_pow (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i < k, f i < 3) :
    ∑ i ∈ Finset.range k, f i * 3 ^ i < 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f k ≤ 2 := by have := hf k (by omega); omega
    have h3 : f k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ h2
    omega

private lemma base3_digits_unique (k : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < k, f i < 3) (hg : ∀ i < k, g i < 3)
    (hsum : ∑ i ∈ Finset.range k, f i * 3 ^ i = ∑ i ∈ Finset.range k, g i * 3 ^ i) :
    ∀ i < k, f i = g i := by
  induction k generalizing f g with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
    simp only [pow_zero, mul_one, pow_succ'] at hsum
    have h3f : ∑ i ∈ Finset.range k, f (i + 1) * (3 * 3 ^ i) =
        3 * ∑ i ∈ Finset.range k, f (i + 1) * 3 ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h3g : ∑ i ∈ Finset.range k, g (i + 1) * (3 * 3 ^ i) =
        3 * ∑ i ∈ Finset.range k, g (i + 1) * 3 ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h3f, h3g] at hsum
    have hf0 : f 0 < 3 := hf 0 (by omega)
    have hg0 : g 0 < 3 := hg 0 (by omega)
    have h0 : f 0 = g 0 := by omega
    have htail : ∑ i ∈ Finset.range k, f (i + 1) * 3 ^ i =
        ∑ i ∈ Finset.range k, g (i + 1) * 3 ^ i := by omega
    intro i hi
    cases i with
    | zero => exact h0
    | succ j =>
      exact ih (fun x => f (x + 1)) (fun x => g (x + 1))
        (fun x hx => hf (x + 1) (by omega)) (fun x hx => hg (x + 1) (by omega)) htail j (by omega)

private def carry (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (s i + carry s i) / 3

private lemma carry_sum_eq (s : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range k, s i * 3 ^ i =
      (∑ i ∈ Finset.range k, ((s i + carry s i) % 3) * 3 ^ i) + carry s k * 3 ^ k := by
  induction k with
  | zero => simp [carry]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hdiv : s k + carry s k = (s k + carry s k) % 3 + 3 * carry s (k + 1) := by
      simp only [carry]
      omega
    have hmul : (s k + carry s k) * 3 ^ k =
        ((s k + carry s k) % 3) * 3 ^ k + carry s (k + 1) * 3 ^ (k + 1) := by
      rw [hdiv, pow_succ]
      ring
    calc
      (∑ i ∈ Finset.range k, ((s i + carry s i) % 3) * 3 ^ i) + carry s k * 3 ^ k + s k * 3 ^ k
          = (∑ i ∈ Finset.range k, ((s i + carry s i) % 3) * 3 ^ i) + (s k + carry s k) * 3 ^ k := by
            ring
      _ = (∑ i ∈ Finset.range k, ((s i + carry s i) % 3) * 3 ^ i) +
            (((s k + carry s k) % 3) * 3 ^ k + carry s (k + 1) * 3 ^ (k + 1)) := by
          rw [hmul]
      _ = (∑ i ∈ Finset.range k, ((s i + carry s i) % 3) * 3 ^ i) +
            ((s k + carry s k) % 3) * 3 ^ k + carry s (k + 1) * 3 ^ (k + 1) := by
          ring

private lemma digits_reverse_eq_of_pal (r : ℕ) (hr : 0 < r) (hpal : IsBasePalindrome 3 r) :
    (Nat.digits 3 r).reverse = Nat.digits 3 r := by
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  have hbase : 3 ^ (Nat.digits 3 r).length ≤ 3 * r :=
    Nat.base_pow_length_digits_le 3 r (by decide : 1 < 3) hr0
  have hne : Nat.digits 3 r ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hr0
  have hlt_rd : ∀ x ∈ Nat.digits 3 r, x < 3 := fun x hx => Nat.digits_lt_base (by decide) hx
  have hpal' : r = Nat.ofDigits 3 (Nat.digits 3 r).reverse := hpal
  generalize hrd_def : Nat.digits 3 r = rd at hbase hne hlt_rd hpal' ⊢
  have hlt_rev : ∀ x ∈ rd.reverse, x < 3 := fun x hx => hlt_rd x (List.mem_reverse.mp hx)
  have hlast_ne : ∀ h : rd.reverse ≠ [], rd.reverse.getLast h ≠ 0 := by
    cases rd with
    | nil => exact False.elim (hne rfl)
    | cons h t =>
      intro hrev_ne hzero
      rw [List.getLast_reverse hrev_ne] at hzero
      simp only [List.head_cons] at hzero
      have hof : r = Nat.ofDigits 3 t.reverse := by
        rw [hzero, List.reverse_cons, ofDigits_append_zero] at hpal'
        exact hpal'
      have hlt_t : ∀ x ∈ t.reverse, x < 3 := by
        intro x hx
        exact hlt_rd x (List.mem_cons_of_mem h (List.mem_reverse.mp hx))
      have hr_lt : r < 3 ^ t.length := by
        rw [hof]
        simpa [List.length_reverse] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 3) hlt_t
      rw [List.length_cons, pow_succ'] at hbase
      omega
  have hdig := Nat.digits_ofDigits 3 (by decide : 1 < 3) rd.reverse hlt_rev hlast_ne
  rw [← hpal', hrd_def] at hdig
  exact hdig.symm

end OeisA77408H1

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R2.H1 := by
  intro m hm hpal hlen
  set d : List ℕ := Nat.digits 3 m
  set L : ℕ := d.length
  set r : ℕ := m + OeisA77408.revBase 3 m
  set rd : List ℕ := Nat.digits 3 r
  set s : ℕ → ℕ := fun i => d.getD i 0 + d.reverse.getD i 0
  set e : ℕ → ℕ := fun i => rd.getD i 0
  have hlen' : rd.length = L := hlen
  have hr_pos : 0 < r := by omega
  have hrd_rev : rd.reverse = rd := OeisA77408H1.digits_reverse_eq_of_pal r hr_pos hpal
  have he_sym : ∀ i < L, e (L - 1 - i) = e i := by
    intro i hi
    have hi' : i < rd.length := by omega
    have h1 := OeisA77408H1.getD_reverse_eq rd i hi'
    rw [hrd_rev, hlen'] at h1
    exact h1.symm
  have hs_sym : ∀ i < L, s (L - 1 - i) = s i := by
    intro i hi
    have hj : L - 1 - i < L := by omega
    have h1 := OeisA77408H1.getD_reverse_eq d i hi
    have h2 := OeisA77408H1.getD_reverse_eq d (L - 1 - i) hj
    have hsub : L - 1 - (L - 1 - i) = i := by omega
    change d.getD (L - 1 - i) 0 + d.reverse.getD (L - 1 - i) 0 = d.getD i 0 + d.reverse.getD i 0
    rw [h2, h1, hsub, add_comm]
  have hm_sum : m = ∑ i ∈ Finset.range L, d.getD i 0 * 3 ^ i := by
    have h1 := OeisA77408H1.ofDigits_eq_sum (Nat.digits 3 m)
    rw [Nat.ofDigits_digits] at h1
    exact h1
  have hrev_sum : OeisA77408.revBase 3 m = ∑ i ∈ Finset.range L, d.reverse.getD i 0 * 3 ^ i := by
    have h1 := OeisA77408H1.ofDigits_eq_sum d.reverse
    simpa [OeisA77408.revBase, List.length_reverse] using h1
  have hr_s : r = ∑ i ∈ Finset.range L, s i * 3 ^ i := by
    calc
      r = m + OeisA77408.revBase 3 m := rfl
      _ = (∑ i ∈ Finset.range L, d.getD i 0 * 3 ^ i) +
            ∑ i ∈ Finset.range L, d.reverse.getD i 0 * 3 ^ i := by rw [hm_sum, hrev_sum]
      _ = ∑ i ∈ Finset.range L, (d.getD i 0 * 3 ^ i + d.reverse.getD i 0 * 3 ^ i) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ i ∈ Finset.range L, s i * 3 ^ i := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [s]
            ring
  have hr_e : r = ∑ i ∈ Finset.range L, e i * 3 ^ i := by
    have h1 := OeisA77408H1.ofDigits_eq_sum (Nat.digits 3 r)
    rw [Nat.ofDigits_digits] at h1
    change r = ∑ i ∈ Finset.range rd.length, e i * 3 ^ i at h1
    rw [hlen'] at h1
    exact h1
  have hcarry := OeisA77408H1.carry_sum_eq s L
  rw [← hr_s, hr_e] at hcarry
  have he_lt : ∀ i < L, e i < 3 := fun i _ =>
    OeisA77408H1.getD_lt_three rd i (fun x hx => Nat.digits_lt_base (by decide) hx)
  have hr_lt : ∑ i ∈ Finset.range L, e i * 3 ^ i < 3 ^ L :=
    OeisA77408H1.sum_digits_lt_pow L e he_lt
  have hcL : OeisA77408H1.carry s L = 0 := by
    by_contra hc_ne
    have h1 : 1 ≤ OeisA77408H1.carry s L := Nat.pos_of_ne_zero hc_ne
    have h2 : 3 ^ L ≤ OeisA77408H1.carry s L * 3 ^ L := by
      simpa using Nat.mul_le_mul_right (3 ^ L) h1
    omega
  rw [hcL, zero_mul, add_zero] at hcarry
  have he_eq : ∀ i < L, e i = (s i + OeisA77408H1.carry s i) % 3 :=
    OeisA77408H1.base3_digits_unique L e (fun i => (s i + OeisA77408H1.carry s i) % 3)
      he_lt (fun _ _ => Nat.mod_lt _ (by decide)) hcarry
  have hzero : ∀ k : ℕ, k ≤ L →
      OeisA77408H1.carry s k = 0 ∧ OeisA77408H1.carry s (L - k) = 0 := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, by simpa using hcL⟩
    | succ k ih =>
      obtain ⟨hck, hcLk⟩ := ih (by omega)
      set j : ℕ := L - 1 - k with hj_def
      have hj_lt : j < L := by omega
      have hj1 : j + 1 = L - k := by omega
      have hcj1 : OeisA77408H1.carry s (j + 1) = 0 := by
        rw [hj1]
        exact hcLk
      have hsj_lt : s j + OeisA77408H1.carry s j < 3 := by
        simp only [OeisA77408H1.carry] at hcj1
        omega
      have hsk_eq : s j = s k := hs_sym k (by omega)
      have hsk_lt : s k < 3 := by omega
      have hck1 : OeisA77408H1.carry s (k + 1) = 0 := by
        simp only [OeisA77408H1.carry, hck]
        omega
      have hek : e k = s k := by
        rw [he_eq k (by omega), hck, add_zero, Nat.mod_eq_of_lt hsk_lt]
      have hej : e j = s j + OeisA77408H1.carry s j := by
        rw [he_eq j hj_lt, Nat.mod_eq_of_lt hsj_lt]
      have he_eq_kj : e j = e k := he_sym k (by omega)
      have hcj0 : OeisA77408H1.carry s j = 0 := by omega
      have hLj : L - (k + 1) = j := by omega
      exact ⟨hck1, by rw [hLj]; exact hcj0⟩
  intro i hi
  have hci := (hzero i (by omega)).1
  have hci1 := (hzero (i + 1) (by omega)).1
  simp only [OeisA77408H1.carry, hci] at hci1
  change s i < 3
  omega
