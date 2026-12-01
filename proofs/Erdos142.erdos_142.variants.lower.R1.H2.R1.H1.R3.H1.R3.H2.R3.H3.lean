import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R3_H2_R3

namespace OMA.Erdos142_H3_Proof
open Finset
open scoped Classical

private lemma isAPOfLengthFree_three_of_no_3ap (B : Finset ℕ)
    (hno : ∀ a d : ℕ, 0 < d → a ∈ B → a + d ∈ B → a + 2 * d ∉ B) :
    ((B : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  intro t ht hAP
  obtain ⟨a, d, hcard, hteq⟩ := hAP
  by_cases hd0 : d = 0
  · subst hd0
    have ht1 : t = {a} := by
      ext x
      rw [hteq]
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, smul_zero, add_zero]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (by decide : (0 : ℕ) < 3), rfl⟩
    have h1 : t.IsAPOfLength 1 := Set.IsAPOfLength.one.mpr ⟨a, ht1⟩
    have h31 : (3 : ℕ∞) = 1 := Set.IsAPOfLength.congr ⟨a, 0, hcard, hteq⟩ h1
    exact le_of_eq h31
  · exfalso
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hmem : ∀ n : ℕ, n < 3 → a + n * d ∈ B := by
      intro n hn
      have hxt : a + n • d ∈ t := by
        rw [hteq]
        exact ⟨n, by exact_mod_cast hn, rfl⟩
      have hxb : a + n • d ∈ (B : Set ℕ) := ht hxt
      simpa [smul_eq_mul] using hxb
    have h0 : a ∈ B := by simpa using hmem 0 (by decide)
    have h1 : a + d ∈ B := by simpa using hmem 1 (by decide)
    have h2 : a + 2 * d ∈ B := hmem 2 (by decide)
    exact hno a d hd h0 h1 h2

private lemma card_sdiff_add (S A : Finset ℕ) (hAS : A ⊆ S) :
    (S \ A).card + A.card = S.card := by
  have hun : S \ A ∪ A = S := Finset.sdiff_union_of_subset hAS
  rw [← hun, Finset.card_union_of_disjoint Finset.sdiff_disjoint]

private lemma card_mono_colorings (S A : Finset ℕ) (hAS : A ⊆ S) (hA3 : A.card = 3)
    (k : ℕ) :
    ((Finset.univ : Finset (S → Fin k)).filter
      (fun f => ∃ i : Fin k, ∀ x ∈ A, ∀ hx : x ∈ S, f ⟨x, hx⟩ = i)).card * k ^ 2 = k ^ S.card := by
  let F := (Finset.univ : Finset (S → Fin k)).filter
    (fun f => ∃ i : Fin k, ∀ x ∈ A, ∀ hx : x ∈ S, f ⟨x, hx⟩ = i)
  have hFcard : F.card =
      (Finset.univ : Finset (Fin k × ((S \ A : Finset ℕ) → Fin k))).card := by
    symm
    refine Finset.card_bij
      (fun p _ => fun z : S =>
        if hz : z.1 ∈ A then p.1 else p.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩)
      ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, p.1, ?_⟩
      intro x hxA hxS
      simp [hxA]
    · intro p₁ _ p₂ _ heq
      have hApos : 0 < A.card := by omega
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hApos
      have hi : p₁.1 = p₂.1 := by
        have h := congrFun heq ⟨a0, hAS ha0⟩
        simpa [ha0] using h
      have hg : p₁.2 = p₂.2 := by
        funext y
        have hyS : y.1 ∈ S := (Finset.mem_sdiff.mp y.2).1
        have hyA : y.1 ∉ A := (Finset.mem_sdiff.mp y.2).2
        have h := congrFun heq ⟨y.1, hyS⟩
        simpa [hyA] using h
      exact Prod.ext hi hg
    · intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨_, i, hi⟩ := hf
      let g : (S \ A : Finset ℕ) → Fin k := fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      refine ⟨(i, g), Finset.mem_univ _, ?_⟩
      funext z
      by_cases hz : z.1 ∈ A
      · simp [hz, hi z.1 hz z.2]
      · simp [hz, g]
  have huniv_card :
      (Finset.univ : Finset (Fin k × ((S \ A : Finset ℕ) → Fin k))).card =
      k * k ^ (S \ A).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hsplit : (S \ A).card + 3 = S.card := by
    have := card_sdiff_add S A hAS
    omega
  change F.card * k ^ 2 = k ^ S.card
  rw [hFcard, huniv_card, ← hsplit]
  calc (k * k ^ (S \ A).card) * k ^ 2
      = k ^ (S \ A).card * (k * k ^ 2) := by ring
    _ = k ^ (S \ A).card * k ^ 3 := by ring
    _ = k ^ ((S \ A).card + 3) := (pow_add k (S \ A).card 3).symm

private def greedy3AP (L : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    let B := greedy3AP L n
    if n ∈ L ∧ ¬ ∃ b1 ∈ B, ∃ b2 ∈ B, b1 < b2 ∧ b1 + n = 2 * b2 then
      insert n B
    else
      B

private lemma greedy3AP_sub_lt (L : Finset ℕ) (n : ℕ) :
    greedy3AP L n ⊆ L ∧ ∀ b ∈ greedy3AP L n, b < n := by
  induction n with
  | zero =>
    exact ⟨Finset.empty_subset L, fun b hb => by simp [greedy3AP] at hb⟩
  | succ n ih =>
    simp only [greedy3AP]
    split_ifs with hcond
    · refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact hcond.1
        · exact ih.1 hxB
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · omega
        · have := ih.2 b hbB; omega
    · exact ⟨ih.1, fun b hb => by have := ih.2 b hb; omega⟩

private lemma greedy3AP_step_sub (L : Finset ℕ) (n : ℕ) :
    greedy3AP L n ⊆ greedy3AP L (n + 1) := by
  simp only [greedy3AP]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private lemma greedy3AP_free (L : Finset ℕ) (n : ℕ) :
    ∀ a d : ℕ, 0 < d → a ∈ greedy3AP L n → a + d ∈ greedy3AP L n → a + 2 * d ∉ greedy3AP L n := by
  induction n with
  | zero =>
    intro a _ _ ha
    simp [greedy3AP] at ha
  | succ n ih =>
    simp only [greedy3AP]
    split_ifs with hcond
    · intro a d hd ha had ha2d
      have hlt : ∀ b ∈ greedy3AP L n, b < n := (greedy3AP_sub_lt L n).2
      have hle : ∀ b ∈ insert n (greedy3AP L n), b ≤ n := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · exact le_rfl
        · exact le_of_lt (hlt b hbB)
      have ha2_le : a + 2 * d ≤ n := hle _ ha2d
      have ha_B : a ∈ greedy3AP L n := by
        rcases Finset.mem_insert.mp ha with h | h
        · omega
        · exact h
      have had_B : a + d ∈ greedy3AP L n := by
        rcases Finset.mem_insert.mp had with h | h
        · omega
        · exact h
      rcases Finset.mem_insert.mp ha2d with heq | ha2_B
      · exact hcond.2 ⟨a, ha_B, a + d, had_B, by omega, by omega⟩
      · exact ih a d hd ha_B had_B ha2_B
    · exact ih

private lemma greedy3AP_skipped (L : Finset ℕ) (n : ℕ) :
    ∀ x ∈ L, x < n → x ∉ greedy3AP L n →
      ∃ b1 ∈ greedy3AP L n, ∃ b2 ∈ greedy3AP L n, b1 < b2 ∧ b1 + x = 2 * b2 := by
  induction n with
  | zero =>
    intro x _ hx
    omega
  | succ n ih =>
    intro x hxL hxlt hxnot
    have hstep := greedy3AP_step_sub L n
    by_cases hxn : x < n
    · have hxnot' : x ∉ greedy3AP L n := fun h => hxnot (hstep h)
      obtain ⟨b1, hb1, b2, hb2, hlt, heq⟩ := ih x hxL hxn hxnot'
      exact ⟨b1, hstep hb1, b2, hstep hb2, hlt, heq⟩
    · have hxeq : x = n := by omega
      subst hxeq
      have hfail : ¬ (x ∈ L ∧ ¬ ∃ b1 ∈ greedy3AP L x, ∃ b2 ∈ greedy3AP L x,
          b1 < b2 ∧ b1 + x = 2 * b2) := by
        intro hcond
        apply hxnot
        simp only [greedy3AP, if_pos hcond]
        exact Finset.mem_insert_self x _
      have hex : ∃ b1 ∈ greedy3AP L x, ∃ b2 ∈ greedy3AP L x, b1 < b2 ∧ b1 + x = 2 * b2 := by
        by_contra hno
        exact hfail ⟨hxL, hno⟩
      obtain ⟨b1, hb1, b2, hb2, hlt, heq⟩ := hex
      exact ⟨b1, hstep hb1, b2, hstep hb2, hlt, heq⟩

private lemma card_lt_pairs (B : Finset ℕ) :
    2 * ((B ×ˢ B).filter (fun p => p.1 < p.2)).card ≤ B.card * (B.card - 1) := by
  let P₁ := (B ×ˢ B).filter (fun p => p.1 < p.2)
  let P₂ := (B ×ˢ B).filter (fun p => p.2 < p.1)
  let D := (B ×ˢ B).filter (fun p => p.1 = p.2)
  have hP12 : P₁.card = P₂.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hDB : D.card = B.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    · intro x hx
      refine ⟨(x, x), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hx⟩, rfl⟩
  have hd12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hd12D : Disjoint (P₁ ∪ P₂) D := by
    rw [Finset.disjoint_left]
    intro p hp12 hpD
    have hD := (Finset.mem_filter.mp hpD).2
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · have h1 := (Finset.mem_filter.mp hp1).2; omega
    · have h2 := (Finset.mem_filter.mp hp2).2; omega
  have hsub : (P₁ ∪ P₂) ∪ D ⊆ B ×ˢ B := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp12 | hpD
    · rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · exact (Finset.mem_filter.mp hp1).1
      · exact (Finset.mem_filter.mp hp2).1
    · exact (Finset.mem_filter.mp hpD).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd12D, Finset.card_union_of_disjoint hd12,
    Finset.card_product, ← hP12, hDB] at hle
  cases hBc : B.card with
  | zero =>
    rw [hBc] at hle
    change 2 * P₁.card ≤ 0 * (0 - 1)
    omega
  | succ m =>
    rw [hBc] at hle
    change 2 * P₁.card ≤ (m + 1) * m
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private lemma cover_of_small_card :
    ∀ (m : ℕ) (L : Finset ℕ), 2 * L.card ≤ m * (m + 1) →
      ∃ C : Fin m → Finset ℕ, L ⊆ Finset.univ.biUnion C ∧
        ∀ i : Fin m, C i ⊆ L ∧ ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3
  | 0, L, hL => by
    have hL0 : L.card = 0 := by omega
    have hLe : L = ∅ := Finset.card_eq_zero.mp hL0
    refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i⟩
    rw [hLe]
    exact Finset.empty_subset _
  | m + 1, L, hL => by
    let N : ℕ := L.sup id + 1
    let B : Finset ℕ := greedy3AP L N
    have hBL : B ⊆ L := (greedy3AP_sub_lt L N).1
    have hBfree : ((B : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 :=
      isAPOfLengthFree_three_of_no_3ap B (greedy3AP_free L N)
    have hsub_img : L \ B ⊆ ((B ×ˢ B).filter (fun p => p.1 < p.2)).image
        (fun p => 2 * p.2 - p.1) := by
      intro x hx
      obtain ⟨hxL, hxnotB⟩ := Finset.mem_sdiff.mp hx
      have hxlt : x < N := by
        have hle : x ≤ L.sup id := Finset.le_sup (f := id) hxL
        dsimp only [N]
        omega
      obtain ⟨b1, hb1, b2, hb2, hlt, heq⟩ := greedy3AP_skipped L N x hxL hxlt hxnotB
      rw [Finset.mem_image]
      refine ⟨(b1, b2), ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hb1, hb2⟩, hlt⟩
    have hskip : 2 * (L \ B).card ≤ B.card * (B.card - 1) := by
      have h1 : (L \ B).card ≤ ((B ×ˢ B).filter (fun p => p.1 < p.2)).card :=
        (Finset.card_le_card hsub_img).trans Finset.card_image_le
      have h2 := card_lt_pairs B
      omega
    have hsplit : (L \ B).card + B.card = L.card := card_sdiff_add L B hBL
    have hrem : 2 * (L \ B).card ≤ m * (m + 1) := by
      by_cases hBm : m + 1 ≤ B.card
      · have hmul : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
        omega
      · have hBm' : B.card ≤ m := by omega
        have hmul : B.card * (B.card - 1) ≤ m * (m + 1) :=
          Nat.mul_le_mul hBm' (by omega)
        omega
    obtain ⟨C', hC'cov, hC'prop⟩ := cover_of_small_card m (L \ B) hrem
    let C : Fin (m + 1) → Finset ℕ := fun i =>
      if h : i.val = 0 then B else C' ⟨i.val - 1, by omega⟩
    refine ⟨C, ?_, ?_⟩
    · intro x hxL
      rw [Finset.mem_biUnion]
      by_cases hxB : x ∈ B
      · refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [C]
        rw [dif_pos rfl]
        exact hxB
      · have hxrem : x ∈ L \ B := Finset.mem_sdiff.mpr ⟨hxL, hxB⟩
        obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hC'cov hxrem)
        refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        have hne : j.val + 1 ≠ 0 := by omega
        dsimp only [C]
        rw [dif_neg hne]
        have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin m) = j := Fin.ext (by omega)
        rw [hj]
        exact hxj
    · intro i
      dsimp only [C]
      split_ifs with h0
      · exact ⟨hBL, hBfree⟩
      · have hp := hC'prop ⟨i.val - 1, by omega⟩
        exact ⟨hp.1.trans Finset.sdiff_subset, hp.2⟩

private theorem main_H3 :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R3_H2_R3.H3 := by
  intro S k hk hTbound
  let T : Finset (Finset ℕ) :=
    (S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})
  let mono : (S → Fin k) → Finset (Finset ℕ) := fun f =>
    T.filter (fun A => ∃ i : Fin k, ∀ x ∈ A, ∀ hx : x ∈ S, f ⟨x, hx⟩ = i)
  have hdouble : (∑ f : S → Fin k, (mono f).card) * k ^ 2 = T.card * k ^ S.card := by
    calc (∑ f : S → Fin k, (mono f).card) * k ^ 2
        = ∑ f : S → Fin k, (mono f).card * k ^ 2 := Finset.sum_mul ..
      _ = (∑ A ∈ T, ((Finset.univ : Finset (S → Fin k)).filter
            (fun f => ∃ i : Fin k, ∀ x ∈ A, ∀ hx : x ∈ S, f ⟨x, hx⟩ = i)).card) * k ^ 2 := by
          rw [← Finset.sum_mul]
          congr 1
          dsimp only [mono]
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ A ∈ T, ((Finset.univ : Finset (S → Fin k)).filter
            (fun f => ∃ i : Fin k, ∀ x ∈ A, ∀ hx : x ∈ S, f ⟨x, hx⟩ = i)).card * k ^ 2 :=
          Finset.sum_mul ..
      _ = ∑ _A ∈ T, k ^ S.card := by
          refine Finset.sum_congr rfl fun A hA => ?_
          have hAp : A ∈ S.powersetCard 3 := (Finset.mem_filter.mp hA).1
          obtain ⟨hAS, hA3⟩ := Finset.mem_powersetCard.mp hAp
          exact card_mono_colorings S A hAS hA3 k
      _ = T.card * k ^ S.card := by
          rw [Finset.sum_const, smul_eq_mul]
  have hex_f : ∃ f : S → Fin k, (mono f).card * k ^ 2 ≤ T.card := by
    by_contra hno
    have hgt : ∀ f : S → Fin k, T.card + 1 ≤ (mono f).card * k ^ 2 := by
      intro f
      have : ¬ (mono f).card * k ^ 2 ≤ T.card := fun h => hno ⟨f, h⟩
      omega
    have hsum_ge : ∑ _f : S → Fin k, (T.card + 1) ≤ ∑ f : S → Fin k, (mono f).card * k ^ 2 :=
      Finset.sum_le_sum fun f _ => hgt f
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      smul_eq_mul, ← Finset.sum_mul, hdouble] at hsum_ge
    rw [Nat.mul_comm (k ^ S.card) (T.card + 1)] at hsum_ge
    have hkpow : 0 < k ^ S.card := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    have hle : T.card + 1 ≤ T.card := Nat.le_of_mul_le_mul_right hsum_ge hkpow
    omega
  obtain ⟨f, hf_bound⟩ := hex_f
  have hmono_le : 2 * (mono f).card ≤ k * (k + 1) := by
    have h1 : (2 * (mono f).card) * k ^ 2 ≤ (k * (k + 1)) * k ^ 2 := by
      have h2 : 2 * ((mono f).card * k ^ 2) ≤ 2 * T.card := Nat.mul_le_mul_left 2 hf_bound
      have h3 : (k * (k + 1)) * k ^ 2 = k ^ 3 * (k + 1) := by ring
      have h4 : (2 * (mono f).card) * k ^ 2 = 2 * ((mono f).card * k ^ 2) := by ring
      change 2 * T.card ≤ k ^ 3 * (k + 1) at hTbound
      omega
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos hk 2)
  let pick : Finset ℕ → ℕ := fun A => if h : A.Nonempty then A.min' h else 0
  let L : Finset ℕ := (mono f).image pick
  have hLS : L ⊆ S := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
    have hAT : A ∈ T := (Finset.mem_filter.mp hA).1
    obtain ⟨hAS, hA3⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAT).1
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [pick]
    rw [dif_pos hAne]
    exact hAS (Finset.min'_mem A hAne)
  have hLcard : 2 * L.card ≤ k * (k + 1) := by
    have h1 : L.card ≤ (mono f).card := Finset.card_image_le
    omega
  obtain ⟨C, hCcov, hCprop⟩ := cover_of_small_card k L hLcard
  let B₁ : Fin k → Finset ℕ := fun i =>
    (S \ L).filter (fun x => ∃ hx : x ∈ S, f ⟨x, hx⟩ = i)
  have hB1_free : ∀ i : Fin k, ((B₁ i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    intro i
    refine isAPOfLengthFree_three_of_no_3ap (B₁ i) ?_
    intro a d hd ha had ha2d
    obtain ⟨haSL, haS, haf⟩ := Finset.mem_filter.mp ha
    obtain ⟨hadSL, hadS, hadf⟩ := Finset.mem_filter.mp had
    obtain ⟨ha2SL, ha2S, ha2f⟩ := Finset.mem_filter.mp ha2d
    let A : Finset ℕ := {a, a + d, a + 2 * d}
    have hAS : A ⊆ S := by
      intro x hx
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haS
      · exact hadS
      · exact ha2S
    have hA3 : A.card = 3 := by
      have hne1 : a ≠ a + d := by omega
      have hne2 : a ≠ a + 2 * d := by omega
      have hne3 : a + d ≠ a + 2 * d := by omega
      dsimp only [A]
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
    have hAT : A ∈ T := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨hAS, hA3⟩, a, d, hd, rfl⟩
    have hAmono : A ∈ mono f := by
      rw [Finset.mem_filter]
      refine ⟨hAT, i, ?_⟩
      intro x hx hxS
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haf
      · exact hadf
      · exact ha2f
    have hAne : A.Nonempty := ⟨a, by simp [A]⟩
    have hpickL : pick A ∈ L := Finset.mem_image.mpr ⟨A, hAmono, rfl⟩
    have hpickA : pick A ∈ A := by
      dsimp only [pick]
      rw [dif_pos hAne]
      exact Finset.min'_mem A hAne
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hpickA
    rcases hpickA with heq | heq | heq
    · exact (Finset.mem_sdiff.mp haSL).2 (heq ▸ hpickL)
    · exact (Finset.mem_sdiff.mp hadSL).2 (heq ▸ hpickL)
    · exact (Finset.mem_sdiff.mp ha2SL).2 (heq ▸ hpickL)
  let B : Fin (k + k) → Finset ℕ := fun i =>
    if h : i.val < k then B₁ ⟨i.val, h⟩ else C ⟨i.val - k, by omega⟩
  refine ⟨B, ?_, ?_⟩
  · intro x hxS
    rw [Finset.mem_biUnion]
    by_cases hxL : x ∈ L
    · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hCcov hxL)
      refine ⟨⟨j.val + k, by omega⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ (j.val + k < k) := by omega
      dsimp only [B]
      rw [dif_neg hnot]
      have hsub : (⟨j.val + k - k, by omega⟩ : Fin k) = j := Fin.ext (by omega)
      rw [hsub]
      exact hxj
    · let j : Fin k := f ⟨x, hxS⟩
      refine ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      have hlt : j.val < k := j.isLt
      dsimp only [B]
      rw [dif_pos hlt]
      have hj : (⟨j.val, hlt⟩ : Fin k) = j := Fin.ext rfl
      rw [hj, Finset.mem_filter]
      exact ⟨Finset.mem_sdiff.mpr ⟨hxS, hxL⟩, hxS, rfl⟩
  · intro i
    dsimp only [B]
    split_ifs with hlt
    · exact ⟨(Finset.filter_subset _ _).trans Finset.sdiff_subset, hB1_free ⟨i.val, hlt⟩⟩
    · have hp := hCprop ⟨i.val - k, by omega⟩
      exact ⟨hp.1.trans hLS, hp.2⟩

end OMA.Erdos142_H3_Proof

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R3_H2_R3.H3 :=
  OMA.Erdos142_H3_Proof.main_H3
