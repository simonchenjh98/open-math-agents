import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1
import Mathlib

open SimpleGraph Finset
open scoped BigOperators Classical

private lemma dominationNumber_le_of_le {α : Type} [Fintype α] [DecidableEq α]
    {G G' : SimpleGraph α} (hle : G ≤ G') :
    G'.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber G
  refine le_trans (dominationNumber_le_of_isDominating G' D ?_) hcard.le
  intro v
  rcases hD v with hv | ⟨w, hw, hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨w, hw, hle hadj⟩

private lemma boxProd_le_left {α β : Type} {G G' : SimpleGraph α} {H : SimpleGraph β}
    (hle : G ≤ G') : G □ H ≤ G' □ H := by
  intro p q hpq
  rw [boxProd_adj] at hpq ⊢
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hle h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

private lemma nonempty_of_dom_ne_zero {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h : G.dominationNumber ≠ 0) : Nonempty α := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h0 := dominationNumber_le_of_isDominating G ∅ (fun v => isEmptyElim v)
  rw [Finset.card_empty] at h0
  exact h (Nat.le_zero.mp h0)

private lemma dom_ne_zero_of_nonempty {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] (G : SimpleGraph α) : G.dominationNumber ≠ 0 := by
  intro h0
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber G
  rw [h0, Finset.card_eq_zero] at hcard
  subst hcard
  obtain ⟨v⟩ := ‹Nonempty α›
  rcases hD v with hv | ⟨w, hw, _⟩
  · simp at hv
  · simp at hw

private def addEdge {α : Type} (G : SimpleGraph α) (u v : α) (huv : u ≠ v) : SimpleGraph α where
  Adj a b := G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm a b h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless a h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact G.loopless a h
    · exact huv rfl
    · exact huv rfl

private lemma exists_maximal_dom2 {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.dominationNumber = 2) :
    ∃ G' : SimpleGraph α, G ≤ G' ∧ G'.dominationNumber = 2 ∧
      ∀ u v : α, u ≠ v → ¬ G'.Adj u v →
        (∀ x : α, x ≠ v → x = u ∨ G'.Adj u x) ∨
        (∀ x : α, x ≠ u → x = v ∨ G'.Adj v x) := by
  classical
  have haux : ∀ m : ℕ, ∀ K : SimpleGraph α, K.dominationNumber = 2 →
      ((Finset.univ : Finset (α × α)).filter (fun p => ¬ K.Adj p.1 p.2)).card = m →
      ∃ G' : SimpleGraph α, K ≤ G' ∧ G'.dominationNumber = 2 ∧
        ∀ u v : α, ∀ huv : u ≠ v, ¬ G'.Adj u v → (addEdge G' u v huv).dominationNumber ≠ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro K hK hm
      by_cases hex : ∃ u v : α, ∃ huv : u ≠ v, ¬ K.Adj u v ∧ (addEdge K u v huv).dominationNumber = 2
      · obtain ⟨u, v, huv, hna, hdom2⟩ := hex
        let K' := addEdge K u v huv
        have hle : K ≤ K' := fun _ _ h => Or.inl h
        have hsub : (Finset.univ.filter (fun p : α × α => ¬ K'.Adj p.1 p.2)) ⊂
            (Finset.univ.filter (fun p : α × α => ¬ K.Adj p.1 p.2)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, fun h => hp.2 (hle h)⟩
          · intro heq
            have hmem : (u, v) ∈ Finset.univ.filter (fun p : α × α => ¬ K.Adj p.1 p.2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact hmem.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hlt : (Finset.univ.filter (fun p : α × α => ¬ K'.Adj p.1 p.2)).card < m := by
          rw [← hm]
          exact Finset.card_lt_card hsub
        obtain ⟨G', hK'G', hG'2, hmax⟩ := ih _ hlt K' hdom2 rfl
        exact ⟨G', le_trans hle hK'G', hG'2, hmax⟩
      · refine ⟨K, le_rfl, hK, ?_⟩
        intro u v huv hna hdom2
        exact hex ⟨u, v, huv, hna, hdom2⟩
  obtain ⟨G', hGG', hG'2, hmax⟩ := haux _ G hG rfl
  haveI : Nonempty α := nonempty_of_dom_ne_zero G' (by omega)
  refine ⟨G', hGG', hG'2, ?_⟩
  intro u v huv hna
  let G'' := addEdge G' u v huv
  have hle : G' ≤ G'' := fun _ _ h => Or.inl h
  have hdom_le : G''.dominationNumber ≤ 2 := hG'2 ▸ dominationNumber_le_of_le hle
  have hdom_ne2 : G''.dominationNumber ≠ 2 := hmax u v huv hna
  have hdom_ne0 : G''.dominationNumber ≠ 0 := dom_ne_zero_of_nonempty G''
  have hdom1 : G''.dominationNumber = 1 := by omega
  obtain ⟨D, hD, hDcard⟩ := exists_isNDominatingSet_dominationNumber G''
  rw [hdom1] at hDcard
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hDcard
  have hnotdom : ¬ G'.IsDominating (({w} : Finset α) : Set α) := by
    intro hdom
    have h1 := dominationNumber_le_of_isDominating G' {w} hdom
    rw [Finset.card_singleton] at h1
    omega
  have hexz : ∃ z : α, z ≠ w ∧ ¬ G'.Adj z w := by
    by_contra hall
    push_neg at hall
    apply hnotdom
    intro z
    by_cases hzw : z = w
    · exact Or.inl (by simp [hzw])
    · exact Or.inr ⟨w, by simp, hall z hzw⟩
  obtain ⟨z, hzw, hzna⟩ := hexz
  have hDz : z = w ∨ G''.Adj z w := by
    rcases hD z with hmem | ⟨y, hy, hadj⟩
    · exact Or.inl (by simpa using hmem)
    · have hyw : y = w := by simpa using hy
      subst hyw
      exact Or.inr hadj
  have hG''zw : G''.Adj z w := hDz.resolve_left hzw
  have hpair : (z = u ∧ w = v) ∨ (z = v ∧ w = u) := by
    rcases hG''zw with h | h | h
    · exact absurd h hzna
    · exact Or.inl h
    · exact Or.inr h
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right
    intro x hxu
    rcases hD x with hmem | ⟨y, hy, hadj⟩
    · exact Or.inl (by simpa using hmem)
    · have hyv : y = v := by simpa using hy
      subst hyv
      rcases hadj with h | ⟨hx1, _⟩ | ⟨_, hv1⟩
      · exact Or.inr (G'.symm h)
      · exact absurd hx1 hxu
      · exact absurd hv1.symm huv
  · left
    intro x hxv
    rcases hD x with hmem | ⟨y, hy, hadj⟩
    · exact Or.inl (by simpa using hmem)
    · have hyu : y = u := by simpa using hy
      subst hyu
      rcases hadj with h | ⟨_, hu1⟩ | ⟨hx1, _⟩
      · exact Or.inr (G'.symm h)
      · exact absurd hu1 huv
      · exact absurd hx1 hxv

private lemma clique_partition_of_dom2 {α : Type} [Fintype α] [DecidableEq α]
    (G' : SimpleGraph α) (hG'2 : G'.dominationNumber = 2)
    (hstar : ∀ u v : α, u ≠ v → ¬ G'.Adj u v →
      (∀ x : α, x ≠ v → x = u ∨ G'.Adj u x) ∨
      (∀ x : α, x ≠ u → x = v ∨ G'.Adj v x)) :
    ∃ A B : Finset α,
      A.Nonempty ∧ B.Nonempty ∧
      (∀ x : α, x ∈ A ↔ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G'.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G'.Adj x y) := by
  classical
  let nonNbr : α → Finset α := fun x => Finset.univ.filter (fun y => y ≠ x ∧ ¬ G'.Adj x y)
  have hnn_pos : ∀ x : α, 1 ≤ (nonNbr x).card := by
    intro x
    by_contra h0
    have hempty : nonNbr x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hdom : G'.IsDominating (({x} : Finset α) : Set α) := by
      intro y
      by_cases hyx : y = x
      · exact Or.inl (by simp [hyx])
      · refine Or.inr ⟨x, by simp, ?_⟩
        by_contra hna
        have hmem : y ∈ nonNbr x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, fun h => hna (G'.symm h)⟩
        rw [hempty] at hmem
        simp at hmem
    have h1 := dominationNumber_le_of_isDominating G' {x} hdom
    rw [Finset.card_singleton] at h1
    omega
  have hnn_edge : ∀ u v : α, u ≠ v → ¬ G'.Adj u v → (nonNbr u).card = 1 ∨ (nonNbr v).card = 1 := by
    intro u v huv hna
    rcases hstar u v huv hna with hu | hv
    · left
      have heq : nonNbr u = {v} := by
        ext x
        simp only [nonNbr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxu, hxna⟩
          by_contra hxv
          rcases hu x hxv with rfl | hadj
          · exact hxu rfl
          · exact hxna hadj
        · rintro rfl
          exact ⟨huv.symm, hna⟩
      rw [heq, Finset.card_singleton]
    · right
      have heq : nonNbr v = {u} := by
        ext x
        simp only [nonNbr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxv, hxna⟩
          by_contra hxu
          rcases hv x hxu with rfl | hadj
          · exact hxv rfl
          · exact hxna hadj
        · rintro rfl
          exact ⟨huv, fun h => hna (G'.symm h)⟩
      rw [heq, Finset.card_singleton]
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let inA : α → Prop := fun x =>
    2 ≤ (nonNbr x).card ∨ ((nonNbr x).card = 1 ∧ ∀ y ∈ nonNbr x, (nonNbr y).card = 1 ∧ e x < e y)
  let A : Finset α := Finset.univ.filter inA
  let B : Finset α := Finset.univ.filter (fun x => ¬ inA x)
  have hpart : ∀ x : α, x ∈ A ↔ x ∉ B := by
    intro x
    simp [A, B]
  have hA_clique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G'.Adj x y := by
    intro x hx y hy hxy
    by_contra hna
    have hxA : inA x := (Finset.mem_filter.mp hx).2
    have hyA : inA y := (Finset.mem_filter.mp hy).2
    have hy_in : y ∈ nonNbr x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, hna⟩
    have hx_in : x ∈ nonNbr y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, fun h => hna (G'.symm h)⟩
    rcases hnn_edge x y hxy hna with hx1 | hy1
    · rcases hxA with hx2 | ⟨_, hxf⟩
      · omega
      · obtain ⟨hy1', hlt⟩ := hxf y hy_in
        rcases hyA with hy2 | ⟨_, hyf⟩
        · omega
        · obtain ⟨_, hgt⟩ := hyf x hx_in
          exact lt_asymm hlt hgt
    · rcases hyA with hy2 | ⟨_, hyf⟩
      · omega
      · obtain ⟨hx1', hgt⟩ := hyf x hx_in
        rcases hxA with hx2 | ⟨_, hxf⟩
        · omega
        · obtain ⟨_, hlt⟩ := hxf y hy_in
          exact lt_asymm hlt hgt
  have hB_clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G'.Adj x y := by
    intro x hx y hy hxy
    by_contra hna
    have hxB : ¬ inA x := (Finset.mem_filter.mp hx).2
    have hyB : ¬ inA y := (Finset.mem_filter.mp hy).2
    have hx_lt2 : (nonNbr x).card < 2 := by
      by_contra hge
      push_neg at hge
      exact hxB (Or.inl hge)
    have hy_lt2 : (nonNbr y).card < 2 := by
      by_contra hge
      push_neg at hge
      exact hyB (Or.inl hge)
    have hx1 : (nonNbr x).card = 1 := by have := hnn_pos x; omega
    have hy1 : (nonNbr y).card = 1 := by have := hnn_pos y; omega
    have hy_in : y ∈ nonNbr x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, hna⟩
    have hx_in : x ∈ nonNbr y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, fun h => hna (G'.symm h)⟩
    have hx_eq : nonNbr x = {y} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hx1
      rw [hz] at hy_in
      have hyz : y = z := Finset.mem_singleton.mp hy_in
      rw [hz, hyz]
    have hy_eq : nonNbr y = {x} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hy1
      rw [hz] at hx_in
      have hxz : x = z := Finset.mem_singleton.mp hx_in
      rw [hz, hxz]
    have hene : e x ≠ e y := fun h => hxy (e.injective h)
    rcases lt_or_gt_of_ne hene with hlt | hgt
    · apply hxB
      right
      refine ⟨hx1, fun z hz => ?_⟩
      rw [hx_eq, Finset.mem_singleton] at hz
      subst hz
      exact ⟨hy1, hlt⟩
    · apply hyB
      right
      refine ⟨hy1, fun z hz => ?_⟩
      rw [hy_eq, Finset.mem_singleton] at hz
      subst hz
      exact ⟨hx1, hgt⟩
  haveI : Nonempty α := nonempty_of_dom_ne_zero G' (by omega)
  obtain ⟨x₀⟩ := ‹Nonempty α›
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by have := hnn_pos x₀; omega)
  obtain ⟨hy₀ne, hy₀na⟩ := (Finset.mem_filter.mp hy₀).2
  have hABne : A.Nonempty ∧ B.Nonempty := by
    by_cases hx₀A : x₀ ∈ A
    · refine ⟨⟨x₀, hx₀A⟩, ⟨y₀, ?_⟩⟩
      by_contra hy₀B
      have hy₀A : y₀ ∈ A := (hpart y₀).mpr hy₀B
      exact hy₀na (hA_clique x₀ hx₀A y₀ hy₀A hy₀ne.symm)
    · have hx₀B : x₀ ∈ B := by
        by_contra h
        exact hx₀A ((hpart x₀).mpr h)
      refine ⟨⟨y₀, ?_⟩, ⟨x₀, hx₀B⟩⟩
      by_contra hy₀A
      have hy₀B : y₀ ∈ B := by
        by_contra h
        exact hy₀A ((hpart y₀).mpr h)
      exact hy₀na (hB_clique x₀ hx₀B y₀ hy₀B hy₀ne.symm)
  exact ⟨A, B, hABne.1, hABne.2, hpart, hA_clique, hB_clique⟩

private noncomputable def halfD {α β : Type} (D : Finset (α × β)) (S : Finset α) : Finset (α × β) :=
  D.filter (fun p => p.1 ∈ S)

private noncomputable def projSnd {α β : Type} (D : Finset (α × β)) (S : Finset α) : Finset β :=
  (halfD D S).image Prod.snd

private noncomputable def undomSet {α β : Type} [Fintype β]
    (H : SimpleGraph β) (D : Finset (α × β)) (S : Finset α) : Finset β :=
  Finset.univ.filter (fun y : β => y ∉ projSnd D S ∧ ∀ z ∈ projSnd D S, ¬ H.Adj y z)

private lemma clique_half_bound {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G' : SimpleGraph α) (H : SimpleGraph β) (hG'2 : G'.dominationNumber = 2)
    (A B : Finset α) (hAne : A.Nonempty)
    (hpart : ∀ x : α, x ∈ A ↔ x ∉ B)
    (hB_clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G'.Adj x y)
    (D : Finset (α × β)) (hD : (G' □ H).IsDominating (D : Set (α × β))) :
    H.dominationNumber ≤ (projSnd D A).card + (undomSet H D A).card ∧
    (projSnd D B).card + (undomSet H D A).card ≤ (halfD D B).card := by
  let DA := halfD D A
  let DB := halfD D B
  let πA := projSnd D A
  let πB := projSnd D B
  let UA := undomSet H D A
  change H.dominationNumber ≤ πA.card + UA.card ∧ πB.card + UA.card ≤ DB.card
  constructor
  · have hdomH : H.IsDominating ((πA ∪ UA : Finset β) : Set β) := by
      intro y
      by_cases hy : y ∈ πA
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hy))
      · by_cases hadj : ∃ z ∈ πA, H.Adj y z
        · obtain ⟨z, hz, hzy⟩ := hadj
          exact Or.inr ⟨z, Finset.mem_coe.mpr (Finset.mem_union_left _ hz), hzy⟩
        · push_neg at hadj
          have hyUA : y ∈ UA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hadj⟩
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ hyUA))
    exact le_trans (dominationNumber_le_of_isDominating H (πA ∪ UA) hdomH) (Finset.card_union_le πA UA)
  · let fiberB : β → Finset (α × β) := fun y => DB.filter (fun p => p.2 = y)
    have hDB_eq : DB = πB.biUnion fiberB := by
      ext p
      simp only [Finset.mem_biUnion, fiberB, Finset.mem_filter, πB, projSnd, Finset.mem_image]
      constructor
      · intro hp
        exact ⟨p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    have hdisj : Set.PairwiseDisjoint (πB : Set β) fiberB := by
      intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact hne (h1.symm.trans h2)
    have hDB_card : DB.card = ∑ y ∈ πB, (fiberB y).card := by
      conv_lhs => rw [hDB_eq]
      exact Finset.card_biUnion hdisj
    have hge1 : ∀ y ∈ πB, 1 ≤ (fiberB y).card := by
      intro y hy
      obtain ⟨p, hpDB, hpy⟩ := Finset.mem_image.mp hy
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpDB, hpy⟩⟩
    have hUA_step : ∀ y ∈ UA, ∀ x ∈ A, ∃ b ∈ B, (b, y) ∈ DB ∧ G'.Adj x b := by
      intro y hyUA x hxA
      obtain ⟨hy_notA, hy_nadj⟩ := (Finset.mem_filter.mp hyUA).2
      rcases hD (x, y) with hmem | ⟨⟨a, b⟩, hab, hadj⟩
      · exfalso
        have hDA : (x, y) ∈ DA := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, hxA⟩
        exact hy_notA (Finset.mem_image.mpr ⟨(x, y), hDA, rfl⟩)
      · have habD : (a, b) ∈ D := Finset.mem_coe.mp hab
        rw [boxProd_adj] at hadj
        rcases hadj with ⟨hGxa, hyb⟩ | ⟨hHyb, hxa⟩
        · subst hyb
          by_cases haA : a ∈ A
          · exfalso
            have hDA : (a, y) ∈ DA := Finset.mem_filter.mpr ⟨habD, haA⟩
            exact hy_notA (Finset.mem_image.mpr ⟨(a, y), hDA, rfl⟩)
          · have haB : a ∈ B := by
              by_contra h
              exact haA ((hpart a).mpr h)
            exact ⟨a, haB, Finset.mem_filter.mpr ⟨habD, haB⟩, hGxa⟩
        · subst hxa
          exfalso
          have hDA : (x, b) ∈ DA := Finset.mem_filter.mpr ⟨habD, hxA⟩
          have hbπA : b ∈ πA := Finset.mem_image.mpr ⟨(x, b), hDA, rfl⟩
          exact hy_nadj b hbπA hHyb
    have hUA_sub : UA ⊆ πB := by
      intro y hyUA
      obtain ⟨x₀, hx₀A⟩ := hAne
      obtain ⟨b₀, _, hb₀DB, _⟩ := hUA_step y hyUA x₀ hx₀A
      exact Finset.mem_image.mpr ⟨(b₀, y), hb₀DB, rfl⟩
    have hUA_ge2 : ∀ y ∈ UA, 2 ≤ (fiberB y).card := by
      intro y hyUA
      obtain ⟨x₀, hx₀A⟩ := hAne
      obtain ⟨b₀, hb₀B, hb₀DB, _⟩ := hUA_step y hyUA x₀ hx₀A
      have hb₀_fib : (b₀, y) ∈ fiberB y := Finset.mem_filter.mpr ⟨hb₀DB, rfl⟩
      by_contra hlt2
      have hcard1 : (fiberB y).card = 1 := by
        have hpos : 1 ≤ (fiberB y).card := Finset.card_pos.mpr ⟨(b₀, y), hb₀_fib⟩
        omega
      obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hcard1
      have hq₀_eq : (b₀, y) = q₀ := by
        rw [hq₀] at hb₀_fib
        exact Finset.mem_singleton.mp hb₀_fib
      have hdom_b₀ : G'.IsDominating (({b₀} : Finset α) : Set α) := by
        intro x
        by_cases hxA : x ∈ A
        · obtain ⟨b, _, hbDB, hGxb⟩ := hUA_step y hyUA x hxA
          have hb_fib : (b, y) ∈ fiberB y := Finset.mem_filter.mpr ⟨hbDB, rfl⟩
          rw [hq₀, Finset.mem_singleton] at hb_fib
          have hbeq : b = b₀ := congrArg Prod.fst (hb_fib.trans hq₀_eq.symm)
          subst hbeq
          exact Or.inr ⟨b, by simp, hGxb⟩
        · have hxB : x ∈ B := by
            by_contra h
            exact hxA ((hpart x).mpr h)
          by_cases hxb₀ : x = b₀
          · exact Or.inl (by simp [hxb₀])
          · exact Or.inr ⟨b₀, by simp, hB_clique x hxB b₀ hb₀B hxb₀⟩
      have h1 := dominationNumber_le_of_isDominating G' {b₀} hdom_b₀
      rw [Finset.card_singleton] at h1
      omega
    have hsplit : ∑ y ∈ πB \ UA, (fiberB y).card + ∑ y ∈ UA, (fiberB y).card =
        ∑ y ∈ πB, (fiberB y).card := Finset.sum_sdiff hUA_sub
    have hsum1 : (πB \ UA).card ≤ ∑ y ∈ πB \ UA, (fiberB y).card := by
      calc (πB \ UA).card = ∑ _y ∈ πB \ UA, 1 := by simp
        _ ≤ ∑ y ∈ πB \ UA, (fiberB y).card :=
            Finset.sum_le_sum fun y hy => hge1 y (Finset.sdiff_subset hy)
    have hsum2 : 2 * UA.card ≤ ∑ y ∈ UA, (fiberB y).card := by
      calc 2 * UA.card = ∑ _y ∈ UA, 2 := by simp [mul_comm]
        _ ≤ ∑ y ∈ UA, (fiberB y).card := Finset.sum_le_sum hUA_ge2
    have hcard_sdiff : (πB \ UA).card + UA.card = πB.card := Finset.card_sdiff_add_card_eq_card hUA_sub
    omega

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.H1 := by
  intro α β _ _ _ _ G H hG2
  obtain ⟨G', hGG', hG'2, hstar⟩ := exists_maximal_dom2 G hG2
  obtain ⟨A, B, hAne, hBne, hpart, hA_clique, hB_clique⟩ := clique_partition_of_dom2 G' hG'2 hstar
  obtain ⟨D, hD, hDcard⟩ := exists_isNDominatingSet_dominationNumber (G' □ H)
  have hprod_le : (G' □ H).dominationNumber ≤ (G □ H).dominationNumber :=
    dominationNumber_le_of_le (boxProd_le_left hGG')
  have hpart' : ∀ x : α, x ∈ B ↔ x ∉ A := by
    intro x
    have := hpart x
    tauto
  obtain ⟨hH1, hDB1⟩ := clique_half_bound G' H hG'2 A B hAne hpart hB_clique D hD
  obtain ⟨hH2, hDA1⟩ := clique_half_bound G' H hG'2 B A hBne hpart' hA_clique D hD
  have hdisj_AB : Disjoint (halfD D A) (halfD D B) := by
    refine Finset.disjoint_left.mpr fun p hpA hpB => ?_
    exact (hpart p.1).mp (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
  have hunion_AB : halfD D A ∪ halfD D B = D := by
    ext p
    simp only [Finset.mem_union, halfD, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases hA : p.1 ∈ A
      · exact Or.inl ⟨hp, hA⟩
      · exact Or.inr ⟨hp, (hpart' p.1).mpr hA⟩
  have hD_split : (halfD D A).card + (halfD D B).card = D.card := by
    rw [← Finset.card_union_of_disjoint hdisj_AB, hunion_AB]
  rw [hG2]
  omega
