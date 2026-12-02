import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2_H2_R1
import Mathlib

namespace OMA.Erdos396R1H2

open Finset
open scoped Classical

private lemma card_le_of_inj {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hf_mem : ∀ a ∈ s, f a ∈ t)
    (hf_inj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, f a₁ = f a₂ → a₁ = a₂) :
    s.card ≤ t.card := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ∈ t := hf_mem a (Finset.mem_insert_self a s)
    have hih := ih (t.erase (f a))
      (fun x hx => Finset.mem_erase.mpr ⟨fun heq =>
        ha (hf_inj x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) heq ▸ hx),
        hf_mem x (Finset.mem_insert_of_mem hx)⟩)
      (fun x hx y hy hxy =>
        hf_inj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    rw [Finset.card_insert_of_notMem ha]
    have hpos : 0 < t.card := Finset.card_pos.mpr ⟨f a, hfa⟩
    have her : (t.erase (f a)).card = t.card - 1 := Finset.card_erase_of_mem hfa
    omega

private lemma one_le_div {a b : ℕ} (h : b ≤ a) (hb : 0 < b) : 1 ≤ a / b := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  by_contra hlt
  have h0 : a / b = 0 := by omega
  rw [h0, Nat.mul_zero, Nat.zero_add] at h1
  omega

private lemma pow_dvd_pow_of_le (p : ℕ) {a b : ℕ} (h : a ≤ b) : p ^ a ∣ p ^ b :=
  ⟨p ^ (b - a), by rw [← pow_add, show a + (b - a) = b by omega]⟩

private lemma two_mul_le_two_pow : ∀ L : ℕ, 1 ≤ L → 2 * L ≤ 2 ^ L
  | 0, h => by omega
  | 1, _ => by decide
  | L + 2, _ => by
    have ih := two_mul_le_two_pow (L + 1) (by omega)
    rw [pow_succ']
    omega

private lemma six_mul_sq_le_two_pow {r : ℕ} (hr : 10 ≤ r) : 6 * r ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 6 * (k + 1) ^ 2 ≤ 2 * (6 * k ^ 2) := by nlinarith
    calc 6 * (k + 1) ^ 2 ≤ 2 * (6 * k ^ 2) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma twoone6_mul_sq_le_six_pow {r : ℕ} (hr : 10 ≤ r) : 216 * r ^ 2 ≤ 6 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 216 * (k + 1) ^ 2 ≤ 6 * (216 * k ^ 2) := by nlinarith
    calc 216 * (k + 1) ^ 2 ≤ 6 * (216 * k ^ 2) := hstep
      _ ≤ 6 * 6 ^ k := Nat.mul_le_mul_left 6 ih
      _ = 6 ^ (k + 1) := by rw [pow_succ']

private lemma mod_pow_succ {p : ℕ} (hp : 0 < p) (n j : ℕ) :
    n % p ^ (j + 1) = ((n / p ^ j) % p) * p ^ j + n % p ^ j := by
  have h1 : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  have h2 : p * ((n / p ^ j) / p) + (n / p ^ j) % p = n / p ^ j := Nat.div_add_mod (n / p ^ j) p
  have hdecomp : n = p ^ (j + 1) * ((n / p ^ j) / p) + (((n / p ^ j) % p) * p ^ j + n % p ^ j) := by
    calc n = p ^ j * (n / p ^ j) + n % p ^ j := h1.symm
      _ = p ^ j * (p * ((n / p ^ j) / p) + (n / p ^ j) % p) + n % p ^ j := by rw [h2]
      _ = p ^ (j + 1) * ((n / p ^ j) / p) + (((n / p ^ j) % p) * p ^ j + n % p ^ j) := by
          rw [pow_succ']
          ring
  have hlt1 : (n / p ^ j) % p < p := Nat.mod_lt _ hp
  have hlt2 : n % p ^ j < p ^ j := Nat.mod_lt _ (pow_pos hp j)
  have hbound : ((n / p ^ j) % p) * p ^ j + n % p ^ j < p ^ (j + 1) := by
    have hmul : ((n / p ^ j) % p + 1) * p ^ j ≤ p * p ^ j :=
      Nat.mul_le_mul_right (p ^ j) (by omega)
    rw [pow_succ']
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]

private noncomputable def carryCount (p n D : ℕ) : ℕ :=
  ((Finset.range D).filter (fun j => p ≤ 2 * ((n / p ^ j) % p))).card

private lemma carryCount_le_factorization {p : ℕ} (hp : p.Prime) (n D : ℕ) :
    carryCount p n D ≤ n.centralBinom.factorization p := by
  let b : ℕ := max (Nat.log p (n + n)) D + 1
  have hnb : Nat.log p (n + n) < b := (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hnb]
  unfold carryCount
  refine card_le_of_inj _ _ (fun j => j + 1) ?_ (fun _ _ _ _ h => by omega)
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hjD, hdig⟩
  have hjD' : j < D := Finset.mem_range.mp hjD
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
  have hmod := mod_pow_succ hp.pos n j
  have hle : ((n / p ^ j) % p) * p ^ j ≤ n % p ^ (j + 1) := by omega
  have hmul : p * p ^ j ≤ 2 * ((n / p ^ j) % p) * p ^ j :=
    Nat.mul_le_mul_right (p ^ j) hdig
  rw [pow_succ']
  omega

private lemma carryCount_shift {p : ℕ} (hp : p.Prime) (u e D : ℕ) :
    carryCount p u D ≤ (p ^ e * u).centralBinom.factorization p := by
  have hle : carryCount p u D ≤ carryCount p (p ^ e * u) (e + D) := by
    unfold carryCount
    refine card_le_of_inj _ _ (fun j => e + j) ?_ (fun _ _ _ _ h => by omega)
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjD, hdig⟩
    have hjD' : j < D := Finset.mem_range.mp hjD
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [pow_add, Nat.mul_div_mul_left u (p ^ j) (pow_pos hp.pos e)]
    exact hdig
  exact hle.trans (carryCount_le_factorization hp (p ^ e * u) (e + D))

private lemma digit_mod_eq {p : ℕ} (hp : p.Prime) {n j K : ℕ} (hj : j < K) :
    ((n % p ^ K) / p ^ j) % p = (n / p ^ j) % p := by
  have hK : K = (j + 1) + (K - (j + 1)) := by omega
  have hpow : p ^ K = p ^ j * (p * p ^ (K - (j + 1))) := by
    conv_lhs => rw [hK, pow_add, pow_succ]
    ring
  have hdecomp : n = p ^ j * (p * (p ^ (K - (j + 1)) * (n / p ^ K))) + n % p ^ K := by
    have h1 := Nat.div_add_mod n (p ^ K)
    rw [hpow] at h1
    calc n = p ^ j * (p * p ^ (K - (j + 1))) * (n / p ^ K) + n % p ^ K := h1.symm
      _ = p ^ j * (p * (p ^ (K - (j + 1)) * (n / p ^ K))) + n % p ^ K := by ring
  have hdiv : n / p ^ j = p * (p ^ (K - (j + 1)) * (n / p ^ K)) + (n % p ^ K) / p ^ j := by
    conv_lhs => rw [hdecomp]
    exact Nat.mul_add_div (pow_pos hp.pos j) _ _
  rw [hdiv, Nat.mul_add_mod]

private lemma carryCount_mod {p : ℕ} (hp : p.Prime) (n K : ℕ) :
    carryCount p (n % p ^ K) K = carryCount p n K := by
  unfold carryCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, h⟩
    rw [digit_mod_eq hp hj] at h
    exact ⟨hj, h⟩
  · rintro ⟨hj, h⟩
    rw [← digit_mod_eq hp hj] at h
    exact ⟨hj, h⟩

private noncomputable def noCarrySet (p K : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (p ^ K)).filter (fun x => ∀ j ∈ S, 2 * ((x / p ^ j) % p) < p)

private lemma card_noCarrySet {p : ℕ} (hp : p.Prime) :
    ∀ (K : ℕ) (S : Finset ℕ), S ⊆ Finset.range K →
      3 ^ S.card * (noCarrySet p K S).card ≤ 2 ^ S.card * p ^ K
  | 0, S, hS => by
    have hSe : S = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      have := Finset.mem_range.mp (hS hj)
      omega
    subst hSe
    have hle : (noCarrySet p 0 ∅).card ≤ 1 := by
      calc (noCarrySet p 0 ∅).card ≤ (Finset.range (p ^ 0)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    simpa using hle
  | K + 1, S, hS => by
    let S' : Finset ℕ := (S.filter (fun j => j ≠ 0)).image (fun j => j - 1)
    have hS'_sub : S' ⊆ Finset.range K := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨j0, hj0, rfl⟩
      rcases Finset.mem_filter.mp hj0 with ⟨hj0S, hj0ne⟩
      have hlt := Finset.mem_range.mp (hS hj0S)
      exact Finset.mem_range.mpr (by omega)
    have hS'_card : S'.card = (S.filter (fun j => j ≠ 0)).card := by
      refine le_antisymm ?_ ?_
      · refine card_le_of_inj _ _ (fun j => j + 1) ?_ (fun _ _ _ _ h => by omega)
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨j0, hj0, rfl⟩
        have hj0ne : j0 ≠ 0 := (Finset.mem_filter.mp hj0).2
        rw [show j0 - 1 + 1 = j0 by omega]
        exact hj0
      · refine card_le_of_inj _ _ (fun j => j - 1)
          (fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩) ?_
        intro a ha b hb hab
        have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
        have hb0 : b ≠ 0 := (Finset.mem_filter.mp hb).2
        omega
    have hih := card_noCarrySet hp K S' hS'_sub
    have hdiv_mem : ∀ x ∈ noCarrySet p (K + 1) S, x / p ∈ noCarrySet p K S' := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxlt, hxcond⟩
      have hxlt' : x < p ^ (K + 1) := Finset.mem_range.mp hxlt
      have hqlt : x / p < p ^ K := by
        by_contra hge
        have hmul : p * p ^ K ≤ p * (x / p) := Nat.mul_le_mul_left p (by omega)
        have hdm := Nat.mul_div_le x p
        rw [pow_succ'] at hxlt'
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqlt, ?_⟩
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨j0, hj0, rfl⟩
      rcases Finset.mem_filter.mp hj0 with ⟨hj0S, hj0ne⟩
      have hstep : (x / p) / p ^ (j0 - 1) = x / p ^ j0 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show j0 - 1 + 1 = j0 by omega]
      rw [hstep]
      exact hxcond j0 hj0S
    by_cases h0 : 0 ∈ S
    · have hScard : S.card = S'.card + 1 := by
        have hsplit : S = insert 0 (S.filter (fun j => j ≠ 0)) := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · intro hj
            by_cases hj0 : j = 0
            · exact Or.inl hj0
            · exact Or.inr ⟨hj, hj0⟩
          · rintro (rfl | ⟨hj, _⟩)
            · exact h0
            · exact hj
        have hnot : 0 ∉ S.filter (fun j => j ≠ 0) := by simp
        rw [hsplit, Finset.card_insert_of_notMem hnot, hS'_card]
      let R : Finset ℕ := Finset.range ((p + 1) / 2)
      have hcard_le : (noCarrySet p (K + 1) S).card ≤ (noCarrySet p K S').card * R.card := by
        rw [← Finset.card_product]
        refine card_le_of_inj _ _ (fun x => (x / p, x % p)) ?_ ?_
        · intro x hx
          refine Finset.mem_product.mpr ⟨hdiv_mem x hx, ?_⟩
          have hcond0 := (Finset.mem_filter.mp hx).2 0 h0
          simp only [pow_zero, Nat.div_one] at hcond0
          exact Finset.mem_range.mpr (by omega)
        · intro x₁ _ x₂ _ heq
          have hq : x₁ / p = x₂ / p := congrArg Prod.fst heq
          have hr : x₁ % p = x₂ % p := congrArg Prod.snd heq
          have h1 := Nat.div_add_mod x₁ p
          have h2 := Nat.div_add_mod x₂ p
          omega
      have hR : 3 * R.card ≤ 2 * p := by
        have hRc : R.card = (p + 1) / 2 := Finset.card_range _
        have hp2 : 2 ≤ p := hp.two_le
        omega
      rw [hScard]
      calc 3 ^ (S'.card + 1) * (noCarrySet p (K + 1) S).card
          ≤ 3 ^ (S'.card + 1) * ((noCarrySet p K S').card * R.card) :=
            Nat.mul_le_mul_left _ hcard_le
        _ = (3 * R.card) * (3 ^ S'.card * (noCarrySet p K S').card) := by
            rw [pow_succ']; ring
        _ ≤ (2 * p) * (2 ^ S'.card * p ^ K) := Nat.mul_le_mul hR hih
        _ = 2 ^ (S'.card + 1) * p ^ (K + 1) := by
            rw [pow_succ', pow_succ']; ring
    · have hScard : S.card = S'.card := by
        have hfeq : S.filter (fun j => j ≠ 0) = S := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · exact fun h => h.1
          · intro hj
            refine ⟨hj, ?_⟩
            rintro rfl
            exact h0 hj
        rw [hS'_card, hfeq]
      have hcard_le : (noCarrySet p (K + 1) S).card ≤ (noCarrySet p K S').card * p := by
        rw [← Finset.card_range p, ← Finset.card_product]
        refine card_le_of_inj _ _ (fun x => (x / p, x % p)) ?_ ?_
        · intro x hx
          exact Finset.mem_product.mpr ⟨hdiv_mem x hx, Finset.mem_range.mpr (Nat.mod_lt x hp.pos)⟩
        · intro x₁ _ x₂ _ heq
          have hq : x₁ / p = x₂ / p := congrArg Prod.fst heq
          have hr : x₁ % p = x₂ % p := congrArg Prod.snd heq
          have h1 := Nat.div_add_mod x₁ p
          have h2 := Nat.div_add_mod x₂ p
          omega
      rw [hScard]
      calc 3 ^ S'.card * (noCarrySet p (K + 1) S).card
          ≤ 3 ^ S'.card * ((noCarrySet p K S').card * p) := Nat.mul_le_mul_left _ hcard_le
        _ = p * (3 ^ S'.card * (noCarrySet p K S').card) := by ring
        _ ≤ p * (2 ^ S'.card * p ^ K) := Nat.mul_le_mul_left p hih
        _ = 2 ^ S'.card * p ^ (K + 1) := by rw [pow_succ']; ring

private lemma card_low_carry_block {p t B : ℕ} (hp : p.Prime) :
    3 ^ B * ((Finset.range (p ^ (t * B))).filter (fun x => carryCount p x (t * B) < t)).card ≤
      t * 2 ^ B * p ^ (t * B) := by
  let Low := (Finset.range (p ^ (t * B))).filter (fun x => carryCount p x (t * B) < t)
  have hsub : Low ⊆ (Finset.range t).biUnion
      (fun u => noCarrySet p (t * B) (Finset.Ico (u * B) ((u + 1) * B))) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxlt, hlow⟩
    by_contra hnot
    have hall : ∀ u ∈ Finset.range t,
        ∃ j ∈ Finset.Ico (u * B) ((u + 1) * B), p ≤ 2 * ((x / p ^ j) % p) := by
      intro u hu
      by_contra hno
      push_neg at hno
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hxlt, hno⟩⟩
    choose f hf_mem hf_dig using hall
    have hinj : t ≤ carryCount p x (t * B) := by
      unfold carryCount
      rw [← Finset.card_range t]
      refine card_le_of_inj _ _ (fun u => if hu : u ∈ Finset.range t then f u hu else 0) ?_ ?_
      · intro u hu
        simp only [dif_pos hu]
        have hIco := Finset.mem_Ico.mp (hf_mem u hu)
        have hut : u < t := Finset.mem_range.mp hu
        have hlt : (u + 1) * B ≤ t * B := Nat.mul_le_mul_right B (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf_dig u hu⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [dif_pos hu₁, dif_pos hu₂] at heq
        have h1 := Finset.mem_Ico.mp (hf_mem u₁ hu₁)
        have h2 := Finset.mem_Ico.mp (hf_mem u₂ hu₂)
        rw [heq] at h1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (u₁ + 1) * B ≤ u₂ * B := Nat.mul_le_mul_right B (by omega)
          omega
        · have : (u₂ + 1) * B ≤ u₁ * B := Nat.mul_le_mul_right B (by omega)
          omega
    omega
  have hcard : Low.card ≤
      ∑ u ∈ Finset.range t, (noCarrySet p (t * B) (Finset.Ico (u * B) ((u + 1) * B))).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc 3 ^ B * Low.card
      ≤ 3 ^ B * ∑ u ∈ Finset.range t,
          (noCarrySet p (t * B) (Finset.Ico (u * B) ((u + 1) * B))).card :=
        Nat.mul_le_mul_left _ hcard
    _ = ∑ u ∈ Finset.range t,
          3 ^ B * (noCarrySet p (t * B) (Finset.Ico (u * B) ((u + 1) * B))).card :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ u ∈ Finset.range t, 2 ^ B * p ^ (t * B) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hut : u < t := Finset.mem_range.mp hu
        have hSsub : Finset.Ico (u * B) ((u + 1) * B) ⊆ Finset.range (t * B) := by
          intro j hj
          have hIco := Finset.mem_Ico.mp hj
          have hle : (u + 1) * B ≤ t * B := Nat.mul_le_mul_right B (by omega)
          exact Finset.mem_range.mpr (by omega)
        have hScard : (Finset.Ico (u * B) ((u + 1) * B)).card = B := by
          rw [Nat.card_Ico, Nat.add_mul, Nat.one_mul]
          omega
        have hnc := card_noCarrySet hp (t * B) (Finset.Ico (u * B) ((u + 1) * B)) hSsub
        rwa [hScard] at hnc
    _ = t * 2 ^ B * p ^ (t * B) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

private lemma div_add_le_add_div_add_one {d : ℕ} (hd : 0 < d) (X c : ℕ) :
    (X + c) / d ≤ X / d + c / d + 1 := by
  have h1 := Nat.div_add_mod X d
  have h2 := Nat.div_add_mod c d
  have h3 := Nat.mod_lt X hd
  have h4 := Nat.mod_lt c hd
  have h5 := Nat.mul_div_le (X + c) d
  by_contra hgt
  have hge : X / d + c / d + 2 ≤ (X + c) / d := by omega
  have hmul : d * (X / d + c / d + 2) ≤ d * ((X + c) / d) := Nat.mul_le_mul_left d hge
  rw [Nat.mul_add, Nat.mul_add] at hmul
  omega

private lemma card_dvd_shift {d : ℕ} (hd : 0 < d) (X c : ℕ) :
    ((Finset.range X).filter (fun m => d ∣ m + c)).card ≤ X / d + 2 := by
  have hle : ((Finset.range X).filter (fun m => d ∣ m + c)).card ≤
      (Finset.Icc (c / d) ((X + c) / d)).card := by
    refine card_le_of_inj _ _ (fun m => (m + c) / d) ?_ ?_
    · intro m hm
      have hlt : m < X := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have hd₁ : d ∣ m₁ + c := (Finset.mem_filter.mp hm₁).2
      have hd₂ : d ∣ m₂ + c := (Finset.mem_filter.mp hm₂).2
      have h1 : d * ((m₁ + c) / d) = m₁ + c := Nat.mul_div_cancel' hd₁
      have h2 : d * ((m₂ + c) / d) = m₂ + c := Nat.mul_div_cancel' hd₂
      rw [heq] at h1
      omega
  have hIcc : (Finset.Icc (c / d) ((X + c) / d)).card = (X + c) / d + 1 - c / d := Nat.card_Icc _ _
  have hdiv := div_add_le_add_div_add_one hd X c
  omega

private lemma card_div_low_carry {p X c e t B : ℕ}
    (hp : p.Prime) (hM : p ^ (e + t * B) ≤ X) :
    3 ^ B * ((Finset.range X).filter (fun m =>
      p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t)).card ≤
      3 * t * 2 ^ B * X := by
  let M : ℕ := p ^ (t * B)
  let M' : ℕ := p ^ (e + t * B)
  let Low := (Finset.range M).filter (fun x => carryCount p x (t * B) < t)
  have hM'_pos : 0 < M' := pow_pos hp.pos _
  have hM_pos : 0 < M := pow_pos hp.pos _
  have hM'_eq : M' = p ^ e * M := pow_add p e (t * B)
  have hcard_le :
      ((Finset.range X).filter (fun m =>
        p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t)).card ≤
      (Finset.Icc (c / M') ((X + c) / M')).card * Low.card := by
    rw [← Finset.card_product]
    refine card_le_of_inj _ _ (fun m => ((m + c) / M', ((m + c) / p ^ e) % M)) ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmX, _, hlow⟩
      have hlt : m < X := Finset.mem_range.mp hmX
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM_pos), ?_⟩
        rw [carryCount_mod hp]
        exact hlow
    · intro m₁ hm₁ m₂ hm₂ heq
      have hd₁ : p ^ e ∣ m₁ + c := (Finset.mem_filter.mp hm₁).2.1
      have hd₂ : p ^ e ∣ m₂ + c := (Finset.mem_filter.mp hm₂).2.1
      have hq : (m₁ + c) / M' = (m₂ + c) / M' := congrArg Prod.fst heq
      have hr : ((m₁ + c) / p ^ e) % M = ((m₂ + c) / p ^ e) % M := congrArg Prod.snd heq
      have hq₁ : ((m₁ + c) / p ^ e) / M = (m₁ + c) / M' := by
        rw [Nat.div_div_eq_div_mul, ← hM'_eq]
      have hq₂ : ((m₂ + c) / p ^ e) / M = (m₂ + c) / M' := by
        rw [Nat.div_div_eq_div_mul, ← hM'_eq]
      have hu : (m₁ + c) / p ^ e = (m₂ + c) / p ^ e := by
        have ha := Nat.div_add_mod ((m₁ + c) / p ^ e) M
        have hb := Nat.div_add_mod ((m₂ + c) / p ^ e) M
        rw [hq₁, hq₂] at ha hb
        rw [hq, hr] at ha
        omega
      have h1 := Nat.mul_div_cancel' hd₁
      have h2 := Nat.mul_div_cancel' hd₂
      rw [hu] at h1
      omega
  have hIcc_le : (Finset.Icc (c / M') ((X + c) / M')).card ≤ 3 * (X / M') := by
    have hIcc : (Finset.Icc (c / M') ((X + c) / M')).card = (X + c) / M' + 1 - c / M' :=
      Nat.card_Icc _ _
    have hdiv := div_add_le_add_div_add_one hM'_pos X c
    have hq1 : 1 ≤ X / M' := one_le_div hM hM'_pos
    omega
  have hlow := card_low_carry_block (p := p) (t := t) (B := B) hp
  have hM_le_M' : M ≤ M' := by
    rw [hM'_eq]
    exact Nat.le_mul_of_pos_left M (pow_pos hp.pos e)
  have hqM : (X / M') * M ≤ X := by
    calc (X / M') * M ≤ (X / M') * M' := Nat.mul_le_mul_left _ hM_le_M'
      _ ≤ X := Nat.div_mul_le_self X M'
  calc 3 ^ B * ((Finset.range X).filter (fun m =>
          p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t)).card
      ≤ 3 ^ B * ((Finset.Icc (c / M') ((X + c) / M')).card * Low.card) :=
        Nat.mul_le_mul_left _ hcard_le
    _ = (Finset.Icc (c / M') ((X + c) / M')).card * (3 ^ B * Low.card) := by ring
    _ ≤ (3 * (X / M')) * (t * 2 ^ B * M) := Nat.mul_le_mul hIcc_le hlow
    _ = 3 * t * 2 ^ B * ((X / M') * M) := by ring
    _ ≤ 3 * t * 2 ^ B * X := Nat.mul_le_mul_left _ hqM

private lemma sum_inv_tel_Ioc {M : ℕ} (hM : 1 ≤ M) :
    ∀ S : ℕ, M ≤ S →
      ∑ k ∈ Finset.Ioc M S, ((1 : ℚ) / ((k : ℚ) - 1) - 1 / (k : ℚ)) =
        1 / (M : ℚ) - 1 / (S : ℚ) := by
  intro S hMS
  induction S, hMS using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    have hsplit : Finset.Ioc M (s + 1) = insert (s + 1) (Finset.Ioc M s) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : s + 1 ∉ Finset.Ioc M s := by
      simp only [Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hcast : ((s + 1 : ℕ) : ℚ) - 1 = (s : ℚ) := by push_cast; ring
    rw [hcast]
    ring

private lemma sum_div_sq_le {M : ℕ} (hM : 1 ≤ M) (S X : ℕ) :
    M * ∑ k ∈ Finset.Ioc M S, (X / k ^ 2) ≤ X := by
  by_cases hMS : M ≤ S
  · have hq : (M : ℚ) * ((∑ k ∈ Finset.Ioc M S, (X / k ^ 2) : ℕ) : ℚ) ≤ (X : ℚ) := by
      rw [Nat.cast_sum]
      have hsum : ∑ k ∈ Finset.Ioc M S, ((X / k ^ 2 : ℕ) : ℚ) ≤ (X : ℚ) / (M : ℚ) := by
        calc ∑ k ∈ Finset.Ioc M S, ((X / k ^ 2 : ℕ) : ℚ)
            ≤ ∑ k ∈ Finset.Ioc M S, (X : ℚ) * ((1 : ℚ) / ((k : ℚ) - 1) - 1 / (k : ℚ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : M < k := (Finset.mem_Ioc.mp hk).1
              have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 2 ≤ k)
              have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
              have hk1_pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith
              have hdiv : ((X / k ^ 2 : ℕ) : ℚ) ≤ (X : ℚ) / (k : ℚ) ^ 2 := by
                have hnat : (X / k ^ 2) * k ^ 2 ≤ X := Nat.div_mul_le_self X (k ^ 2)
                have hcast : ((X / k ^ 2 : ℕ) : ℚ) * (k : ℚ) ^ 2 ≤ (X : ℚ) := by
                  exact_mod_cast hnat
                have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
                calc ((X / k ^ 2 : ℕ) : ℚ)
                    = (((X / k ^ 2 : ℕ) : ℚ) * (k : ℚ) ^ 2) / (k : ℚ) ^ 2 := by
                        field_simp [hk2_pos.ne']
                  _ ≤ (X : ℚ) / (k : ℚ) ^ 2 := by
                        rw [div_le_div_iff₀ hk2_pos hk2_pos]
                        exact mul_le_mul_of_nonneg_right hcast hk2_pos.le
              have htel : (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / ((k : ℚ) - 1) - 1 / (k : ℚ) := by
                have hdiff : (1 : ℚ) / ((k : ℚ) - 1) - 1 / (k : ℚ) =
                    1 / ((k : ℚ) * ((k : ℚ) - 1)) := by
                  field_simp [hk_pos.ne', hk1_pos.ne']
                  ring
                rw [hdiff, div_le_div_iff₀ (by positivity) (mul_pos hk_pos hk1_pos)]
                nlinarith
              calc ((X / k ^ 2 : ℕ) : ℚ)
                  ≤ (X : ℚ) / (k : ℚ) ^ 2 := hdiv
                _ = (X : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 2) := by ring
                _ ≤ (X : ℚ) * (1 / ((k : ℚ) - 1) - 1 / (k : ℚ)) :=
                    mul_le_mul_of_nonneg_left htel (by positivity)
          _ = (X : ℚ) * ∑ k ∈ Finset.Ioc M S, ((1 : ℚ) / ((k : ℚ) - 1) - 1 / (k : ℚ)) :=
              (Finset.mul_sum _ _ _).symm
          _ = (X : ℚ) * (1 / (M : ℚ) - 1 / (S : ℚ)) := by rw [sum_inv_tel_Ioc hM S hMS]
          _ ≤ (X : ℚ) * (1 / (M : ℚ)) := by
              have hSnn : (0 : ℚ) ≤ 1 / (S : ℚ) := by positivity
              have hXnn : (0 : ℚ) ≤ (X : ℚ) := by positivity
              exact mul_le_mul_of_nonneg_left (by linarith) hXnn
          _ = (X : ℚ) / (M : ℚ) := by ring
      have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
      calc (M : ℚ) * ∑ k ∈ Finset.Ioc M S, ((X / k ^ 2 : ℕ) : ℚ)
          ≤ (M : ℚ) * ((X : ℚ) / (M : ℚ)) := mul_le_mul_of_nonneg_left hsum hMpos.le
        _ = (X : ℚ) := by field_simp [hMpos.ne']
    exact_mod_cast hq
  · have hemp : Finset.Ioc M S = ∅ := by
      ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, Nat.mul_zero]
    exact Nat.zero_le X

private lemma bound_small_prime {L X r p : ℕ}
    (hL : 6 ≤ L) (hr : L + 4 ≤ r) (hscale : 2 ^ (32 * L * r ^ 3) ≤ X)
    (hp : p.Prime) (hpL : p ≤ 2 * L) :
    ∃ Ep : Finset ℕ, 2 ^ r * Ep.card ≤ 2 * L * X ∧
      ∀ m < X, (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p →
        m ∈ Ep := by
  let K : ℕ := r + 3
  let t : ℕ := L * K
  let B : ℕ := 4 * r
  let A1 : Finset ℕ := (Finset.range L).biUnion (fun i =>
    (Finset.range X).filter (fun m => p ^ K ∣ m + (L - i)))
  let A2 : Finset ℕ := (Finset.range X).filter (fun m =>
    p ^ 0 ∣ m + L ∧ carryCount p ((m + L) / p ^ 0) (t * B) < t)
  refine ⟨A1 ∪ A2, ?_, ?_⟩
  · have hp2L : p ≤ 2 ^ L := hpL.trans (two_mul_le_two_pow L (by omega))
    have hA1 : 2 ^ r * A1.card ≤ L * X := by
      have hpK_le : p ^ K ≤ X := by
        have hexp : L * K ≤ 32 * L * r ^ 3 := by dsimp [K]; nlinarith
        calc p ^ K ≤ (2 ^ L) ^ K := Nat.pow_le_pow_left hp2L K
          _ = 2 ^ (L * K) := (pow_mul 2 L K).symm
          _ ≤ 2 ^ (32 * L * r ^ 3) := Nat.pow_le_pow_right (by decide) hexp
          _ ≤ X := hscale
      have hpK_ge : 2 ^ K ≤ p ^ K := Nat.pow_le_pow_left hp.two_le K
      have hcard : A1.card ≤ ∑ i ∈ Finset.range L,
          ((Finset.range X).filter (fun m => p ^ K ∣ m + (L - i))).card :=
        Finset.card_biUnion_le
      calc 2 ^ r * A1.card
          ≤ 2 ^ r * ∑ i ∈ Finset.range L,
              ((Finset.range X).filter (fun m => p ^ K ∣ m + (L - i))).card :=
            Nat.mul_le_mul_left _ hcard
        _ = ∑ i ∈ Finset.range L,
              2 ^ r * ((Finset.range X).filter (fun m => p ^ K ∣ m + (L - i))).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ Finset.range L, X := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := card_dvd_shift (pow_pos hp.pos K) X (L - i)
            have hq1 : 1 ≤ X / p ^ K := one_le_div hpK_le (pow_pos hp.pos K)
            have h3 : ((Finset.range X).filter (fun m => p ^ K ∣ m + (L - i))).card ≤
                3 * (X / p ^ K) := by omega
            have h2K : 3 * 2 ^ r ≤ p ^ K := by
              have : 2 ^ K = 8 * 2 ^ r := by
                dsimp [K]
                rw [pow_add]
                ring
              omega
            calc 2 ^ r * ((Finset.range X).filter (fun m => p ^ K ∣ m + (L - i))).card
                ≤ 2 ^ r * (3 * (X / p ^ K)) := Nat.mul_le_mul_left _ h3
              _ = (3 * 2 ^ r) * (X / p ^ K) := by ring
              _ ≤ p ^ K * (X / p ^ K) := Nat.mul_le_mul_right _ h2K
              _ ≤ X := Nat.mul_div_le X (p ^ K)
        _ = L * X := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hA2 : 2 ^ r * A2.card ≤ X := by
      have hpTB_le : p ^ (0 + t * B) ≤ X := by
        have hLtB : L * (t * B) ≤ 32 * L * r ^ 3 := by
          have h1 : L * (r + 3) ≤ r * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : L * (L * (r + 3) * (4 * r)) ≤ L * (r * (2 * r) * (4 * r)) :=
            Nat.mul_le_mul_left L (Nat.mul_le_mul_right (4 * r) h1)
          have h3 : L * (r * (2 * r) * (4 * r)) = 8 * L * r ^ 3 := by ring
          dsimp [t, K, B]
          omega
        calc p ^ (0 + t * B) = p ^ (t * B) := by rw [Nat.zero_add]
          _ ≤ (2 ^ L) ^ (t * B) := Nat.pow_le_pow_left hp2L _
          _ = 2 ^ (L * (t * B)) := (pow_mul 2 L _).symm
          _ ≤ 2 ^ (32 * L * r ^ 3) := Nat.pow_le_pow_right (by decide) hLtB
          _ ≤ X := hscale
      have hlow := card_div_low_carry (p := p) (X := X) (c := L) (e := 0) (t := t) (B := B) hp hpTB_le
      have h3t : 3 * t ≤ 2 ^ r := by
        have ht_le : 3 * t ≤ 6 * r ^ 2 := by dsimp [t, K]; nlinarith
        exact ht_le.trans (six_mul_sq_le_two_pow (by omega))
      have hmul : 3 ^ B * (2 ^ r * A2.card) ≤ 3 ^ B * X := by
        calc 3 ^ B * (2 ^ r * A2.card)
            = 2 ^ r * (3 ^ B * A2.card) := by ring
          _ ≤ 2 ^ r * (3 * t * 2 ^ B * X) := Nat.mul_le_mul_left _ hlow
          _ = (3 * t) * (2 ^ r * 2 ^ (4 * r)) * X := by dsimp [B]; ring
          _ ≤ 2 ^ r * (2 ^ r * 2 ^ (4 * r)) * X :=
              Nat.mul_le_mul_right X (Nat.mul_le_mul_right _ h3t)
          _ = (2 ^ 6) ^ r * X := by
              rw [show 2 ^ r * (2 ^ r * 2 ^ (4 * r)) = 2 ^ (6 * r) by
                rw [← pow_add, ← pow_add]; congr 1; omega, pow_mul]
          _ ≤ (3 ^ 4) ^ r * X := Nat.mul_le_mul_right X (Nat.pow_le_pow_left (by decide) r)
          _ = 3 ^ B * X := by dsimp [B]; rw [← pow_mul]
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide : 0 < 3) B)
    have hu := Finset.card_union_le A1 A2
    have hmul : 2 ^ r * (A1 ∪ A2).card ≤ 2 ^ r * A1.card + 2 ^ r * A2.card := by
      calc 2 ^ r * (A1 ∪ A2).card ≤ 2 ^ r * (A1.card + A2.card) := Nat.mul_le_mul_left _ hu
        _ = 2 ^ r * A1.card + 2 ^ r * A2.card := Nat.mul_add _ _ _
    have hLX : L * X + X ≤ 2 * L * X := by nlinarith
    omega
  · intro m hm hbad
    by_cases hdiv : ∃ i < L, p ^ K ∣ m + (L - i)
    · rcases hdiv with ⟨i, hi, hdi⟩
      exact Finset.mem_union_left A2 (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr hi, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hdi⟩⟩)
    · refine Finset.mem_union_right A1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, ?_⟩)
      refine ⟨by simp, ?_⟩
      simp only [pow_zero, Nat.div_one]
      have hz : ∀ i ∈ Finset.range L, m + L - i ≠ 0 := fun i hi => by
        have := Finset.mem_range.mp hi; omega
      have hdesc : ((m + L).descFactorial L).factorization p ≤ t := by
        rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hz]
        calc ∑ i ∈ Finset.range L, (m + L - i).factorization p
            ≤ ∑ _i ∈ Finset.range L, K := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiL : i < L := Finset.mem_range.mp hi
              have hnot : ¬ p ^ K ∣ m + L - i := by
                rw [show m + L - i = m + (L - i) by omega]
                exact fun hd => hdiv ⟨i, hiL, hd⟩
              have hlt : (m + L - i).factorization p < K := by
                by_contra hge
                exact hnot ((hp.pow_dvd_iff_le_factorization (hz i hi)).mpr (by omega))
              omega
          _ = t := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hcarry := carryCount_le_factorization hp (m + L) (t * B)
      omega

private lemma bound_rep_shift {L X r i : ℕ}
    (hL : 6 ≤ L) (hLX : L ≤ X) (hr : L + 4 ≤ r) (hscale : 2 ^ (32 * L * r ^ 3) ≤ X) (hi : i < L) :
    ∃ Ei : Finset ℕ, 2 ^ r * Ei.card ≤ 3 * X ∧
      ∀ m < X, (∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ 2 ≤ (m + L - i).factorization p ∧
        (m + L - i).centralBinom.factorization p < (m + L - i).factorization p) → m ∈ Ei := by
  let c : ℕ := L - i
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hcL : c ≤ L := by dsimp [c]; omega
  let M : ℕ := 2 ^ (r + 3)
  let S : ℕ := X / (2 * M)
  let t : ℕ := 2 * r + 6
  let B : ℕ := 8 * r
  let B1 : Finset ℕ := (Finset.Ioc M S).biUnion (fun k =>
    (Finset.range X).filter (fun m => k ^ 2 ∣ m + c))
  let B2 : Finset ℕ := (Finset.Icc 2 M).biUnion (fun p =>
    (Finset.range X).filter (fun m => p ^ (Nat.log p (2 ^ t) + 1) ∣ m + c))
  let B3 : Finset ℕ := ((Finset.Icc 2 M).filter Nat.Prime).biUnion (fun p =>
    (Finset.Icc 2 t).biUnion (fun e =>
      (Finset.range X).filter (fun m =>
        p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t)))
  have h2r11 : 2 ^ (2 * r + 11) ≤ X := by
    have hexp : 2 * r + 11 ≤ 32 * L * r ^ 3 := by nlinarith
    exact (Nat.pow_le_pow_right (by decide) hexp).trans hscale
  have h3r9 : 2 ^ (3 * r + 9) ≤ X := by
    have hexp : 3 * r + 9 ≤ 32 * L * r ^ 3 := by nlinarith
    exact (Nat.pow_le_pow_right (by decide) hexp).trans hscale
  have hXpos : 0 < X := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) h2r11
  have hS_sq : 2 * X ≤ S ^ 2 := by
    have h2M_eq : 2 * M = 2 ^ (r + 4) := by dsimp [M]; rw [pow_succ']; ring
    have h4 : 4 * (2 * M) ≤ X := by
      have h1 : 4 * (2 * M) = 2 ^ (r + 6) := by rw [h2M_eq]; rw [show r + 6 = 2 + (r + 4) by omega, pow_add]; ring
      rw [h1]
      exact (Nat.pow_le_pow_right (by decide) (by omega : r + 6 ≤ 2 * r + 11)).trans h2r11
    have hS4 : 4 ≤ S := by
      dsimp [S]
      have hdm := Nat.div_add_mod X (2 * M)
      have hml := Nat.mod_lt X (by dsimp [M]; positivity)
      by_contra hlt
      have hle : X / (2 * M) ≤ 3 := by omega
      have : (2 * M) * (X / (2 * M)) ≤ (2 * M) * 3 := Nat.mul_le_mul_left _ hle
      omega
    have hXlt : X < 4 * M * S := by
      have hdm := Nat.div_add_mod X (2 * M)
      have hml := Nat.mod_lt X (by dsimp [M]; positivity)
      have hS1 : S + 1 ≤ 2 * S := by omega
      have hmul : (2 * M) * (S + 1) ≤ (2 * M) * (2 * S) := Nat.mul_le_mul_left _ hS1
      have hlt : X < (2 * M) * (S + 1) := by rw [Nat.mul_add, Nat.mul_one]; dsimp [S] at *; omega
      have h4M : (2 * M) * (2 * S) = 4 * M * S := by ring
      omega
    have hsq : 2 * X ^ 2 ≤ X * S ^ 2 := by
      have hpow : 32 * M ^ 2 = 2 ^ (2 * r + 11) := by
        dsimp [M]
        rw [show 32 = 2 ^ 5 by decide, ← pow_mul, ← pow_add]
        congr 1; omega
      calc 2 * X ^ 2 ≤ 2 * (4 * M * S) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hXlt.le 2)
        _ = (32 * M ^ 2) * S ^ 2 := by ring
        _ = 2 ^ (2 * r + 11) * S ^ 2 := by rw [hpow]
        _ ≤ X * S ^ 2 := Nat.mul_le_mul_right _ h2r11
    have hmul' : X * (2 * X) ≤ X * S ^ 2 := by
      rw [show X * (2 * X) = 2 * X ^ 2 by ring]
      exact hsq
    exact Nat.le_of_mul_le_mul_left hmul' hXpos
  refine ⟨B1 ∪ B2 ∪ B3, ?_, ?_⟩
  · have hB1 : 2 ^ r * B1.card ≤ X := by
      have hcard : B1.card ≤ ∑ k ∈ Finset.Ioc M S,
          ((Finset.range X).filter (fun m => k ^ 2 ∣ m + c)).card :=
        Finset.card_biUnion_le
      have hsum_le : B1.card ≤ (∑ k ∈ Finset.Ioc M S, X / k ^ 2) + 2 * (Finset.Ioc M S).card := by
        calc B1.card ≤ ∑ k ∈ Finset.Ioc M S, (X / k ^ 2 + 2) := by
              refine hcard.trans (Finset.sum_le_sum fun k hk => ?_)
              have hk0 : 0 < k := by
                have := (Finset.mem_Ioc.mp hk).1
                have hMpos : 0 < M := by dsimp [M]; positivity
                omega
              exact card_dvd_shift (pow_pos hk0 2) X c
          _ = (∑ k ∈ Finset.Ioc M S, X / k ^ 2) + ∑ _k ∈ Finset.Ioc M S, 2 := Finset.sum_add_distrib
          _ = (∑ k ∈ Finset.Ioc M S, X / k ^ 2) + 2 * (Finset.Ioc M S).card := by
              rw [Finset.sum_const, smul_eq_mul]; ring
      have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
      have htel := sum_div_sq_le hM1 S X
      have hIoc : (Finset.Ioc M S).card ≤ S := by rw [Nat.card_Ioc]; omega
      have h2MS : M * (2 * (Finset.Ioc M S).card) ≤ X := by
        calc M * (2 * (Finset.Ioc M S).card) ≤ M * (2 * S) :=
              Nat.mul_le_mul_left M (Nat.mul_le_mul_left 2 hIoc)
          _ = (2 * M) * (X / (2 * M)) := by dsimp [S]; ring
          _ ≤ X := Nat.mul_div_le X (2 * M)
      have hMB1 : M * B1.card ≤ 2 * X := by
        calc M * B1.card ≤ M * ((∑ k ∈ Finset.Ioc M S, X / k ^ 2) + 2 * (Finset.Ioc M S).card) :=
              Nat.mul_le_mul_left M hsum_le
          _ = M * (∑ k ∈ Finset.Ioc M S, X / k ^ 2) + M * (2 * (Finset.Ioc M S).card) :=
              Nat.mul_add _ _ _
          _ ≤ X + X := Nat.add_le_add htel h2MS
          _ = 2 * X := by ring
      have hMeq : M = 8 * 2 ^ r := by dsimp [M]; rw [pow_add]; ring
      omega
    have hB2 : 2 ^ r * B2.card ≤ X := by
      have hcard : B2.card ≤ ∑ p ∈ Finset.Icc 2 M,
          ((Finset.range X).filter (fun m => p ^ (Nat.log p (2 ^ t) + 1) ∣ m + c)).card :=
        Finset.card_biUnion_le
      have h2tB2 : 2 ^ t * B2.card ≤ M * (3 * X) := by
        calc 2 ^ t * B2.card
            ≤ 2 ^ t * ∑ p ∈ Finset.Icc 2 M,
                ((Finset.range X).filter (fun m => p ^ (Nat.log p (2 ^ t) + 1) ∣ m + c)).card :=
              Nat.mul_le_mul_left _ hcard
          _ = ∑ p ∈ Finset.Icc 2 M,
                2 ^ t * ((Finset.range X).filter (fun m => p ^ (Nat.log p (2 ^ t) + 1) ∣ m + c)).card :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _p ∈ Finset.Icc 2 M, 3 * X := by
              refine Finset.sum_le_sum fun p hp => ?_
              rcases Finset.mem_Icc.mp hp with ⟨hp2, hpM⟩
              set e0 : ℕ := Nat.log p (2 ^ t) + 1
              have hpe_gt : 2 ^ t < p ^ e0 := Nat.lt_pow_succ_log_self (by omega) (2 ^ t)
              have hpe_le : p ^ e0 ≤ X := by
                have hlog : p ^ Nat.log p (2 ^ t) ≤ 2 ^ t :=
                  Nat.pow_log_le_self p (pow_pos (by decide : 0 < 2) t).ne'
                calc p ^ e0 = p ^ Nat.log p (2 ^ t) * p := pow_succ p _
                  _ ≤ 2 ^ t * M := Nat.mul_le_mul hlog hpM
                  _ = 2 ^ (3 * r + 9) := by dsimp [t, M]; rw [← pow_add]; congr 1; omega
                  _ ≤ X := h3r9
              have h1 := card_dvd_shift (pow_pos (by omega : 0 < p) e0) X c
              have hq1 : 1 ≤ X / p ^ e0 := one_le_div hpe_le (pow_pos (by omega : 0 < p) e0)
              have h3 : ((Finset.range X).filter (fun m => p ^ e0 ∣ m + c)).card ≤ 3 * (X / p ^ e0) := by
                omega
              calc 2 ^ t * ((Finset.range X).filter (fun m => p ^ e0 ∣ m + c)).card
                  ≤ p ^ e0 * (3 * (X / p ^ e0)) := Nat.mul_le_mul hpe_gt.le h3
                _ = 3 * (p ^ e0 * (X / p ^ e0)) := by ring
                _ ≤ 3 * X := Nat.mul_le_mul_left 3 (Nat.mul_div_le X (p ^ e0))
          _ = (Finset.Icc 2 M).card * (3 * X) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ M * (3 * X) := Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
      have h2t_eq : 2 ^ t = M * (8 * 2 ^ r) := by
        dsimp [t, M]
        rw [show 8 = 2 ^ 3 by decide, ← pow_add, ← pow_add]
        congr 1; omega
      have hMpos : 0 < M := by dsimp [M]; positivity
      have h8 : 8 * (2 ^ r * B2.card) ≤ 3 * X := by
        have h' : M * (8 * (2 ^ r * B2.card)) ≤ M * (3 * X) := by
          calc M * (8 * (2 ^ r * B2.card)) = (M * (8 * 2 ^ r)) * B2.card := by ring
            _ = 2 ^ t * B2.card := by rw [h2t_eq]
            _ ≤ M * (3 * X) := h2tB2
        exact Nat.le_of_mul_le_mul_left h' hMpos
      omega
    have hB3 : 2 ^ r * B3.card ≤ X := by
      have hcard1 : B3.card ≤ ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
          ((Finset.Icc 2 t).biUnion (fun e =>
            (Finset.range X).filter (fun m =>
              p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t))).card :=
        Finset.card_biUnion_le
      have h3B : 3 ^ B * B3.card ≤ M * (t * (3 * t * 2 ^ B * X)) := by
        calc 3 ^ B * B3.card
            ≤ 3 ^ B * ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
                ((Finset.Icc 2 t).biUnion (fun e =>
                  (Finset.range X).filter (fun m =>
                    p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t))).card :=
              Nat.mul_le_mul_left _ hcard1
          _ = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
                3 ^ B * ((Finset.Icc 2 t).biUnion (fun e =>
                  (Finset.range X).filter (fun m =>
                    p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t))).card :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _p ∈ (Finset.Icc 2 M).filter Nat.Prime, t * (3 * t * 2 ^ B * X) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpPr⟩
              have hpM : p ≤ M := (Finset.mem_Icc.mp hpIcc).2
              have hp2r : p ≤ 2 ^ (2 * r) :=
                hpM.trans (Nat.pow_le_pow_right (by decide) (by omega))
              calc 3 ^ B * ((Finset.Icc 2 t).biUnion (fun e =>
                      (Finset.range X).filter (fun m =>
                        p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t))).card
                  ≤ 3 ^ B * ∑ e ∈ Finset.Icc 2 t,
                      ((Finset.range X).filter (fun m =>
                        p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t)).card :=
                    Nat.mul_le_mul_left _ Finset.card_biUnion_le
                _ = ∑ e ∈ Finset.Icc 2 t,
                      3 ^ B * ((Finset.range X).filter (fun m =>
                        p ^ e ∣ m + c ∧ carryCount p ((m + c) / p ^ e) (t * B) < t)).card :=
                    Finset.mul_sum _ _ _
                _ ≤ ∑ _e ∈ Finset.Icc 2 t, 3 * t * 2 ^ B * X := by
                    refine Finset.sum_le_sum fun e he => ?_
                    have het : e ≤ t := (Finset.mem_Icc.mp he).2
                    have hpe_le : p ^ (e + t * B) ≤ X := by
                      have hexp1 : e + t * B ≤ 27 * r ^ 2 := by dsimp [t, B]; nlinarith
                      have hexp2 : 2 * r * (e + t * B) ≤ 32 * L * r ^ 3 := by
                        calc 2 * r * (e + t * B) ≤ 2 * r * (27 * r ^ 2) := Nat.mul_le_mul_left _ hexp1
                          _ = 54 * r ^ 3 := by ring
                          _ ≤ 32 * L * r ^ 3 := Nat.mul_le_mul_right _ (by omega)
                      calc p ^ (e + t * B) ≤ (2 ^ (2 * r)) ^ (e + t * B) :=
                            Nat.pow_le_pow_left hp2r _
                        _ = 2 ^ (2 * r * (e + t * B)) := (pow_mul 2 (2 * r) _).symm
                        _ ≤ 2 ^ (32 * L * r ^ 3) := Nat.pow_le_pow_right (by decide) hexp2
                        _ ≤ X := hscale
                    exact card_div_low_carry hpPr hpe_le
                _ = (Finset.Icc 2 t).card * (3 * t * 2 ^ B * X) := by
                    rw [Finset.sum_const, smul_eq_mul]
                _ ≤ t * (3 * t * 2 ^ B * X) :=
                    Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
          _ = ((Finset.Icc 2 M).filter Nat.Prime).card * (t * (3 * t * 2 ^ B * X)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ M * (t * (3 * t * 2 ^ B * X)) := by
              refine Nat.mul_le_mul_right _ ?_
              exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      have h24 : 24 * t ^ 2 ≤ 6 ^ r := by
        have h1 : 24 * t ^ 2 ≤ 216 * r ^ 2 := by dsimp [t]; nlinarith
        exact h1.trans (twoone6_mul_sq_le_six_pow (by omega))
      have hmul : 3 ^ B * (2 ^ r * B3.card) ≤ 3 ^ B * X := by
        have hM8 : M = 8 * 2 ^ r := by dsimp [M]; rw [pow_add]; ring
        calc 3 ^ B * (2 ^ r * B3.card)
            = 2 ^ r * (3 ^ B * B3.card) := by ring
          _ ≤ 2 ^ r * (M * (t * (3 * t * 2 ^ B * X))) := Nat.mul_le_mul_left _ h3B
          _ = (24 * t ^ 2) * (2 ^ r * 2 ^ r * 2 ^ (8 * r)) * X := by rw [hM8]; dsimp [B]; ring
          _ ≤ 6 ^ r * (2 ^ r * 2 ^ r * 2 ^ (8 * r)) * X :=
              Nat.mul_le_mul_right X (Nat.mul_le_mul_right _ h24)
          _ = (6 * 2 ^ 10) ^ r * X := by
              have h210 : 2 ^ r * 2 ^ r * 2 ^ (8 * r) = (2 ^ 10) ^ r := by
                rw [← pow_add, ← pow_add, ← pow_mul]
                congr 1; omega
              rw [h210, ← mul_pow]
          _ ≤ (3 ^ 8) ^ r * X := Nat.mul_le_mul_right X (Nat.pow_le_pow_left (by decide) r)
          _ = 3 ^ B * X := by dsimp [B]; rw [← pow_mul]
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide : 0 < 3) B)
    have hu1 := Finset.card_union_le (B1 ∪ B2) B3
    have hu2 := Finset.card_union_le B1 B2
    have hmul : 2 ^ r * (B1 ∪ B2 ∪ B3).card ≤ 2 ^ r * B1.card + 2 ^ r * B2.card + 2 ^ r * B3.card := by
      calc 2 ^ r * (B1 ∪ B2 ∪ B3).card
          ≤ 2 ^ r * (B1.card + B2.card + B3.card) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ r * B1.card + 2 ^ r * B2.card + 2 ^ r * B3.card := by ring
    omega
  · intro m hm hbad
    rcases hbad with ⟨p, hp, _, he2, hlt⟩
    have hmc_eq : m + L - i = m + c := by dsimp [c]; omega
    rw [hmc_eq] at he2 hlt
    set e : ℕ := (m + c).factorization p
    have hmc_pos : 0 < m + c := by omega
    have hpe_dvd : p ^ e ∣ m + c := (hp.pow_dvd_iff_le_factorization hmc_pos.ne').mpr le_rfl
    by_cases hpM : M < p
    · refine Finset.mem_union_left B3 (Finset.mem_union_left B2 ?_)
      have hp2_dvd : p ^ 2 ∣ m + c := (pow_dvd_pow_of_le p he2).trans hpe_dvd
      have hp_le_S : p ≤ S := by
        have hp2_le : p ^ 2 ≤ 2 * X := by
          have := Nat.le_of_dvd hmc_pos hp2_dvd
          omega
        nlinarith
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hpM, hp_le_S⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hp2_dvd⟩⟩
    · have hp_le_M : p ≤ M := by omega
      by_cases hbig : 2 ^ t < p ^ e
      · refine Finset.mem_union_left B3 (Finset.mem_union_right B1 ?_)
        have he0_le : Nat.log p (2 ^ t) + 1 ≤ e := by
          by_contra hlt_e
          have h1 : p ^ e ≤ p ^ Nat.log p (2 ^ t) := Nat.pow_le_pow_right hp.pos (by omega)
          have h2 : p ^ Nat.log p (2 ^ t) ≤ 2 ^ t :=
            Nat.pow_log_le_self p (pow_pos (by decide : 0 < 2) t).ne'
          omega
        have hdvd0 : p ^ (Nat.log p (2 ^ t) + 1) ∣ m + c := (pow_dvd_pow_of_le p he0_le).trans hpe_dvd
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_M⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hdvd0⟩⟩
      · refine Finset.mem_union_right (B1 ∪ B2) ?_
        have het : e ≤ t := by
          have h2e : 2 ^ e ≤ 2 ^ t := (Nat.pow_le_pow_left hp.two_le e).trans (by omega)
          exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2e
        have hcarry : carryCount p ((m + c) / p ^ e) (t * B) < t := by
          have hsh := carryCount_shift hp ((m + c) / p ^ e) e (t * B)
          rw [Nat.mul_div_cancel' hpe_dvd] at hsh
          omega
        exact Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_M⟩, hp⟩,
            Finset.mem_biUnion.mpr ⟨e, Finset.mem_Icc.mpr ⟨he2, het⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hpe_dvd, hcarry⟩⟩⟩

end OMA.Erdos396R1H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2_H2_R1.H2 := by
  classical
  intro L hL X r hLX hr hscale
  let Pset : Finset ℕ := (Finset.Icc 2 (2 * L)).filter Nat.Prime
  have hsmall : ∀ p ∈ Pset, ∃ Ep : Finset ℕ, 2 ^ r * Ep.card ≤ 2 * L * X ∧
      ∀ m < X, (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p →
        m ∈ Ep := fun p hp =>
    OMA.Erdos396R1H2.bound_small_prime hL hr hscale (Finset.mem_filter.mp hp).2
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hrep : ∀ i ∈ Finset.range L, ∃ Ei : Finset ℕ, 2 ^ r * Ei.card ≤ 3 * X ∧
      ∀ m < X, (∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ 2 ≤ (m + L - i).factorization p ∧
        (m + L - i).centralBinom.factorization p < (m + L - i).factorization p) → m ∈ Ei :=
    fun i hi => OMA.Erdos396R1H2.bound_rep_shift hL hLX hr hscale (Finset.mem_range.mp hi)
  choose Ep hEp_card hEp_mem using hsmall
  choose Ei hEi_card hEi_mem using hrep
  let E1 : Finset ℕ := Pset.biUnion (fun p => if hp : p ∈ Pset then Ep p hp else ∅)
  let E2 : Finset ℕ := (Finset.range L).biUnion (fun i => if hi : i ∈ Finset.range L then Ei i hi else ∅)
  refine ⟨E1 ∪ E2, ?_, ?_⟩
  · have hE1 : 2 ^ r * E1.card ≤ 4 * L * L * X := by
      calc 2 ^ r * E1.card
          ≤ 2 ^ r * ∑ p ∈ Pset, (if hp : p ∈ Pset then Ep p hp else ∅).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ p ∈ Pset, 2 ^ r * (if hp : p ∈ Pset then Ep p hp else ∅).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ Pset, 2 * L * X := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [dif_pos hp]
            exact hEp_card p hp
        _ = Pset.card * (2 * L * X) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * L) * (2 * L * X) := by
            refine Nat.mul_le_mul_right _ ?_
            exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
        _ = 4 * L * L * X := by ring
    have hE2 : 2 ^ r * E2.card ≤ 4 * L * X := by
      calc 2 ^ r * E2.card
          ≤ 2 ^ r * ∑ i ∈ Finset.range L, (if hi : i ∈ Finset.range L then Ei i hi else ∅).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ i ∈ Finset.range L, 2 ^ r * (if hi : i ∈ Finset.range L then Ei i hi else ∅).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ Finset.range L, 3 * X := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [dif_pos hi]
            exact hEi_card i hi
        _ = L * (3 * X) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ 4 * L * X := by nlinarith
    have hu := Finset.card_union_le E1 E2
    have hmul : 2 ^ r * (E1 ∪ E2).card ≤ 2 ^ r * E1.card + 2 ^ r * E2.card := by
      calc 2 ^ r * (E1 ∪ E2).card ≤ 2 ^ r * (E1.card + E2.card) := Nat.mul_le_mul_left _ hu
        _ = 2 ^ r * E1.card + 2 ^ r * E2.card := Nat.mul_add _ _ _
    have htot : 4 * L * L * X + 4 * L * X = (4 * L * L + 4 * L) * X := by ring
    omega
  · intro m hm hcase
    rcases hcase with ⟨p, hp, hpL, hlt⟩ | ⟨i, hi, p, hp, hpL, he2, hlt⟩
    · have hpP : p ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpL⟩, hp⟩
      refine Finset.mem_union_left E2 (Finset.mem_biUnion.mpr ⟨p, hpP, ?_⟩)
      simp only [dif_pos hpP]
      exact hEp_mem p hpP m hm hlt
    · have hiR : i ∈ Finset.range L := Finset.mem_range.mpr hi
      refine Finset.mem_union_right E1 (Finset.mem_biUnion.mpr ⟨i, hiR, ?_⟩)
      simp only [dif_pos hiR]
      exact hEi_mem i hiR m hm ⟨p, hp, hpL, he2, hlt⟩
