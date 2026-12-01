import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1_H2_R1

open LinearArboricityConjecture

namespace OMA.LinearArboricityConjecture_R1_H2_R1_H2_R1_H1

open scoped Classical

private lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V]
    (H : SimpleGraph V) (v : V) :
    (H.neighborSet v).ncard = (Finset.univ.filter (fun w => H.Adj v w)).card := by
  have hs : H.neighborSet v = ((Finset.univ.filter (fun w => H.Adj v w) : Finset V) : Set V) := by
    ext w
    simp [SimpleGraph.mem_neighborSet]
  rw [hs, Set.ncard_coe_finset]

private lemma ncard_neighborSet_mono {V : Type} [Fintype V]
    {F G : SimpleGraph V} (hFG : F ≤ G) (v : V) :
    (F.neighborSet v).ncard ≤ (G.neighborSet v).ncard := by
  rw [ncard_neighborSet_eq_card_filter, ncard_neighborSet_eq_card_filter]
  refine Finset.card_le_card (fun w hw => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact hFG hw

private lemma ncard_neighborSet_sdiff_add {V : Type} [Fintype V]
    {F G : SimpleGraph V} (hFG : F ≤ G) (v : V) :
    ((G \ F).neighborSet v).ncard + (F.neighborSet v).ncard = (G.neighborSet v).ncard := by
  rw [ncard_neighborSet_eq_card_filter, ncard_neighborSet_eq_card_filter,
    ncard_neighborSet_eq_card_filter]
  have h1 : Finset.univ.filter (fun w => (G \ F).Adj v w) =
      (Finset.univ.filter (fun w => G.Adj v w)).filter (fun w => ¬F.Adj v w) := by
    ext w
    simp [SimpleGraph.sdiff_adj]
  have h2 : Finset.univ.filter (fun w => F.Adj v w) =
      (Finset.univ.filter (fun w => G.Adj v w)).filter (fun w => F.Adj v w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
    exact fun h => hFG h
  rw [h1, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun w => F.Adj v w)

private lemma ncard_neighborSet_sup_edge_of_ne {V : Type} [Fintype V]
    (F : SimpleGraph V) {a b x : V} (hxa : x ≠ a) (hxb : x ≠ b) :
    ((F ⊔ SimpleGraph.edge a b).neighborSet x).ncard = (F.neighborSet x).ncard := by
  have hs : (F ⊔ SimpleGraph.edge a b).neighborSet x = F.neighborSet x := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · intro h
      rcases h with hF | ⟨⟨h1, _⟩ | ⟨h2, _⟩, _⟩
      · exact hF
      · exact (hxa h1).elim
      · exact (hxb h2).elim
    · exact Or.inl
  rw [hs]

private lemma ncard_neighborSet_sup_edge_left {V : Type} [Fintype V]
    (F : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    ((F ⊔ SimpleGraph.edge a b).neighborSet a).ncard ≤ (F.neighborSet a).ncard + 1 := by
  rw [ncard_neighborSet_eq_card_filter, ncard_neighborSet_eq_card_filter]
  have hsub : Finset.univ.filter (fun w => (F ⊔ SimpleGraph.edge a b).Adj a w) ⊆
      insert b (Finset.univ.filter (fun w => F.Adj a w)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.sup_adj,
      SimpleGraph.edge_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with hF | ⟨⟨_, rfl⟩ | ⟨h1, _⟩, _⟩
    · exact Or.inr hF
    · exact Or.inl rfl
    · exact (hab h1).elim
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma ncard_neighborSet_sup_edge_right {V : Type} [Fintype V]
    (F : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    ((F ⊔ SimpleGraph.edge a b).neighborSet b).ncard ≤ (F.neighborSet b).ncard + 1 := by
  rw [ncard_neighborSet_eq_card_filter, ncard_neighborSet_eq_card_filter]
  have hsub : Finset.univ.filter (fun w => (F ⊔ SimpleGraph.edge a b).Adj b w) ⊆
      insert a (Finset.univ.filter (fun w => F.Adj b w)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.sup_adj,
      SimpleGraph.edge_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with hF | ⟨⟨h1, _⟩ | ⟨_, rfl⟩, _⟩
    · exact Or.inr hF
    · exact (hab h1.symm).elim
    · exact Or.inl rfl
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma eq_of_card_le_one {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card ≤ 1) {a b : α} (ha : a ∈ s) (hb : b ∈ s) : a = b :=
  Finset.card_le_one.mp hs a ha b hb

private lemma eq_of_card_le_two {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card ≤ 2) {x a b : α} (hx : x ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hxa : x ≠ a) (hxb : x ≠ b) : a = b := by
  by_contra hab
  have hsub : ({x, a, b} : Finset α) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hx
    · exact ha
    · exact hb
  have hnot : x ∉ ({a, b} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxa, hxb⟩
  have h3 : ({x, a, b} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hab]
  have hle := Finset.card_le_card hsub
  omega

/-- Part A: Any graph of maximum degree at most 5 contains a linear forest meeting every
vertex of degree 5. -/
private lemma exists_linear_forest_meeting_deg5 {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).ncard ≤ 5) :
    ∃ F : SimpleGraph V, F ≤ G ∧ IsLinearForest F ∧
      ∀ v, (G.neighborSet v).ncard = 5 → 1 ≤ (F.neighborSet v).ncard := by
  let V5 : Finset V := Finset.univ.filter (fun v => (G.neighborSet v).ncard = 5)
  let t : {v : V // v ∈ V5} → Finset V := fun v => Finset.univ.filter (fun w => G.Adj v.val w)
  have hhall : ∀ s : Finset {v : V // v ∈ V5}, s.card ≤ (s.biUnion t).card := by
    intro s
    have hlow : 5 * s.card = ∑ v ∈ s, (t v).card := by
      have h5 : ∀ v ∈ s, (t v).card = 5 := by
        intro v _
        have hv : (G.neighborSet v.val).ncard = 5 := (Finset.mem_filter.mp v.prop).2
        rw [ncard_neighborSet_eq_card_filter] at hv
        exact hv
      rw [Finset.sum_congr rfl h5, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdouble :
        ∑ v ∈ s, (t v).card =
          ∑ w ∈ s.biUnion t, (s.filter (fun v => G.Adj v.val w)).card := by
      have h1 : ∀ v ∈ s, (t v).card =
          ∑ w ∈ s.biUnion t, (if G.Adj v.val w then 1 else 0) := by
        intro v hv
        have heq : t v = (s.biUnion t).filter (fun w => G.Adj v.val w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, t]
          constructor
          · intro hadj
            exact ⟨⟨v, hv, hadj⟩, hadj⟩
          · intro h
            exact h.2
        rw [heq, Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Finset.card_filter]
    have hup : ∑ w ∈ s.biUnion t, (s.filter (fun v => G.Adj v.val w)).card ≤
        (s.biUnion t).card * 5 := by
      have hbound : ∀ w ∈ s.biUnion t, (s.filter (fun v => G.Adj v.val w)).card ≤ 5 := by
        intro w _
        have himg : ((s.filter (fun v => G.Adj v.val w)).image Subtype.val) ⊆
            Finset.univ.filter (fun u => G.Adj w u) := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv.2.symm
        calc (s.filter (fun v => G.Adj v.val w)).card
            = ((s.filter (fun v => G.Adj v.val w)).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (Finset.univ.filter (fun u => G.Adj w u)).card := Finset.card_le_card himg
          _ = (G.neighborSet w).ncard := (ncard_neighborSet_eq_card_filter G w).symm
          _ ≤ 5 := hG w
      calc ∑ w ∈ s.biUnion t, (s.filter (fun v => G.Adj v.val w)).card
          ≤ ∑ _w ∈ s.biUnion t, 5 := Finset.sum_le_sum hbound
        _ = (s.biUnion t).card * 5 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  let H0 : SimpleGraph V :=
    SimpleGraph.fromRel (fun x y => ∃ hx : x ∈ V5, f ⟨x, hx⟩ = y)
  have hH0_le : H0 ≤ G := by
    intro x y hxy
    rcases hxy.2 with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact (Finset.mem_filter.mp (hf_mem ⟨x, hx⟩)).2
    · exact ((Finset.mem_filter.mp (hf_mem ⟨y, hy⟩)).2).symm
  have hH0_deg : ∀ x, (H0.neighborSet x).ncard ≤ 2 := by
    intro x
    rw [ncard_neighborSet_eq_card_filter]
    let S1 : Finset V := Finset.univ.filter (fun y => ∃ hx : x ∈ V5, f ⟨x, hx⟩ = y)
    let S2 : Finset V := Finset.univ.filter (fun y => ∃ hy : y ∈ V5, f ⟨y, hy⟩ = x)
    have hsub : Finset.univ.filter (fun y => H0.Adj x y) ⊆ S1 ∪ S2 := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H0, SimpleGraph.fromRel_adj] at hy
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
      exact hy.2
    have hS1 : S1.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun y1 hy1 y2 hy2 => ?_)
      rcases (Finset.mem_filter.mp hy1).2 with ⟨hx1, rfl⟩
      rcases (Finset.mem_filter.mp hy2).2 with ⟨hx2, rfl⟩
      rfl
    have hS2 : S2.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun y1 hy1 y2 hy2 => ?_)
      rcases (Finset.mem_filter.mp hy1).2 with ⟨hy1', h1⟩
      rcases (Finset.mem_filter.mp hy2).2 with ⟨hy2', h2⟩
      have heq : (⟨y1, hy1'⟩ : {v : V // v ∈ V5}) = ⟨y2, hy2'⟩ :=
        hf_inj (h1.trans h2.symm)
      exact congrArg Subtype.val heq
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
    omega
  obtain ⟨F0, hF0_le, hF0_acyc, hF0_reach⟩ := H0.exists_isAcyclic_reachable_eq_le
  refine ⟨F0, hF0_le.trans hH0_le, ⟨hF0_acyc, fun v =>
    (ncard_neighborSet_mono hF0_le v).trans (hH0_deg v)⟩, ?_⟩
  intro v hv5
  have hvV5 : v ∈ V5 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv5⟩
  have hGadj : G.Adj v (f ⟨v, hvV5⟩) := (Finset.mem_filter.mp (hf_mem ⟨v, hvV5⟩)).2
  have hne : v ≠ f ⟨v, hvV5⟩ := G.ne_of_adj hGadj
  have hH0adj : H0.Adj v (f ⟨v, hvV5⟩) := ⟨hne, Or.inl ⟨hvV5, rfl⟩⟩
  have hF0reach : F0.Reachable v (f ⟨v, hvV5⟩) := by
    rw [hF0_reach]
    exact hH0adj.reachable
  obtain ⟨p⟩ := hF0reach
  cases p with
  | nil => exact (hne rfl).elim
  | cons hadj _ =>
    rw [ncard_neighborSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩

/-- In a graph of maximum degree at most 2, two paths starting from the same degree-<=1 vertex
(or continuing from the same previous vertex) that both end at degree-<=1 vertices must share
the same endpoint. -/
private lemma path_end_eq_of_deg_le_two {V : Type} [Fintype V]
    (F : SimpleGraph V) (hF2 : ∀ x, (F.neighborSet x).ncard ≤ 2) :
    ∀ {u w₁ w₂ : V} (p₁ : F.Walk u w₁) (p₂ : F.Walk u w₂),
      p₁.IsPath → p₂.IsPath →
      (F.neighborSet w₁).ncard ≤ 1 → (F.neighborSet w₂).ncard ≤ 1 →
      ∀ (prev : Option V),
        (match prev with
          | none => (F.neighborSet u).ncard ≤ 1 ∧ u ≠ w₁ ∧ u ≠ w₂
          | some x => F.Adj x u ∧ x ∉ p₁.support ∧ x ∉ p₂.support) →
        w₁ = w₂
  | _, _, _, .nil, .nil, _, _, _, _, _, _ => rfl
  | _, _, _, .nil, .cons _ _, _, _, _, _, none, hprev => (hprev.2.1 rfl).elim
  | _, _, _, .nil, .cons (v := y) h₂ q₂, _, _, hw₁, _, some x, hprev => by
      rcases hprev with ⟨hxu, _, hxnot⟩
      rw [SimpleGraph.Walk.support_cons] at hxnot
      have hxq₂ : x ∉ q₂.support := fun hx => hxnot (List.mem_cons_of_mem _ hx)
      have hxy : x ≠ y := fun heq => hxq₂ (by rw [heq]; exact q₂.start_mem_support)
      rw [ncard_neighborSet_eq_card_filter] at hw₁
      have heq := eq_of_card_le_one hw₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu.symm⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩)
      exact (hxy heq).elim
  | _, _, _, .cons _ _, .nil, _, _, _, _, none, hprev => (hprev.2.2 rfl).elim
  | _, _, _, .cons (v := y₁) h₁ q₁, .nil, _, _, _, hw₂, some x, hprev => by
      rcases hprev with ⟨hxu, hxnot, _⟩
      rw [SimpleGraph.Walk.support_cons] at hxnot
      have hxq₁ : x ∉ q₁.support := fun hx => hxnot (List.mem_cons_of_mem _ hx)
      have hxy : x ≠ y₁ := fun heq => hxq₁ (by rw [heq]; exact q₁.start_mem_support)
      rw [ncard_neighborSet_eq_card_filter] at hw₂
      have heq := eq_of_card_le_one hw₂
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu.symm⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)
      exact (hxy heq).elim
  | u, _, _, .cons (v := y₁) h₁ q₁, .cons (v := y₂) h₂ q₂, hp₁, hp₂, hw₁, hw₂, prev, hprev => by
      have hy : y₁ = y₂ := by
        cases prev with
        | none =>
          have hFu := hprev.1
          rw [ncard_neighborSet_eq_card_filter] at hFu
          exact eq_of_card_le_one hFu
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩)
        | some x =>
          rcases hprev with ⟨hxu, hx1, hx2⟩
          rw [SimpleGraph.Walk.support_cons] at hx1 hx2
          have hxq₁ : x ∉ q₁.support := fun hx => hx1 (List.mem_cons_of_mem _ hx)
          have hxq₂ : x ∉ q₂.support := fun hx => hx2 (List.mem_cons_of_mem _ hx)
          have hxy₁ : x ≠ y₁ := fun heq => hxq₁ (by rw [heq]; exact q₁.start_mem_support)
          have hxy₂ : x ≠ y₂ := fun heq => hxq₂ (by rw [heq]; exact q₂.start_mem_support)
          have hFu2 := hF2 u
          rw [ncard_neighborSet_eq_card_filter] at hFu2
          exact eq_of_card_le_two hFu2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu.symm⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩)
            hxy₁ hxy₂
      subst y₂
      have hq₁ := (SimpleGraph.Walk.cons_isPath_iff h₁ q₁).mp hp₁
      have hq₂ := (SimpleGraph.Walk.cons_isPath_iff h₂ q₂).mp hp₂
      exact path_end_eq_of_deg_le_two F hF2 q₁ q₂ hq₁.1 hq₂.1 hw₁ hw₂ (some u) ⟨h₁, hq₁.2, hq₂.2⟩

private lemma h1_proof :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro V _ G hG
  obtain ⟨F0, hF0_le, hF0_lin, hF0_deg5⟩ := exists_linear_forest_meeting_deg5 G hG
  let edgeCard : SimpleGraph V → ℕ :=
    fun H => ((Finset.univ : Finset (V × V)).filter (fun p => H.Adj p.1 p.2)).card
  let C : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun H =>
      H ≤ G ∧ IsLinearForest H ∧
        ∀ v, (G.neighborSet v).ncard = 5 → 1 ≤ (H.neighborSet v).ncard)
  have hC_ne : C.Nonempty :=
    ⟨F0, Finset.mem_filter.mpr ⟨Finset.mem_univ F0, hF0_le, hF0_lin, hF0_deg5⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image C edgeCard hC_ne
  obtain ⟨hFG, hF_lin, hF_deg5⟩ := (Finset.mem_filter.mp hF_mem).2
  refine ⟨F, hFG, hF_lin, ?_, ?_⟩
  · intro v
    have hsum := ncard_neighborSet_sdiff_add hFG v
    have hGv := hG v
    by_cases hv5 : (G.neighborSet v).ncard = 5
    · have h1 := hF_deg5 v hv5
      omega
    · omega
  · intro v w₁ w₂ hv4 hw1 hw2 hw1_4 hw2_4
    have hFv : (F.neighborSet v).ncard ≤ 1 := by
      have hsum := ncard_neighborSet_sdiff_add hFG v
      have hGv := hG v
      omega
    have hFw₁ : (F.neighborSet w₁).ncard ≤ 1 := by
      have hsum := ncard_neighborSet_sdiff_add hFG w₁
      have hGw := hG w₁
      omega
    have hFw₂ : (F.neighborSet w₂).ncard ≤ 1 := by
      have hsum := ncard_neighborSet_sdiff_add hFG w₂
      have hGw := hG w₂
      omega
    have hreach_of_sdiff : ∀ {a b : V}, (G \ F).Adj a b →
        (F.neighborSet a).ncard ≤ 1 → (F.neighborSet b).ncard ≤ 1 → F.Reachable a b := by
      intro a b hab ha1 hb1
      by_contra hnr
      have hab_G : G.Adj a b := hab.1
      have hab_nF : ¬F.Adj a b := hab.2
      have hab_ne : a ≠ b := G.ne_of_adj hab_G
      let F' : SimpleGraph V := F ⊔ SimpleGraph.edge a b
      have hF'_le : F' ≤ G := sup_le hFG (SimpleGraph.edge_le_iff.mpr (Or.inr hab_G))
      have hF'_acyc : F'.IsAcyclic := hF_lin.1.sup_edge_of_not_reachable hnr
      have hF'_deg : ∀ x, (F'.neighborSet x).ncard ≤ 2 := by
        intro x
        by_cases hxa : x = a
        · subst hxa
          have hle := ncard_neighborSet_sup_edge_left F hab_ne
          omega
        · by_cases hxb : x = b
          · subst hxb
            have hle := ncard_neighborSet_sup_edge_right F hab_ne
            omega
          · rw [ncard_neighborSet_sup_edge_of_ne F hxa hxb]
            exact hF_lin.2 x
      have hF'_deg5 : ∀ x, (G.neighborSet x).ncard = 5 → 1 ≤ (F'.neighborSet x).ncard :=
        fun x hx => (hF_deg5 x hx).trans (ncard_neighborSet_mono le_sup_left x)
      have hF'_mem : F' ∈ C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ F', hF'_le, ⟨hF'_acyc, hF'_deg⟩, hF'_deg5⟩
      have hsub : (Finset.univ : Finset (V × V)).filter (fun p => F.Adj p.1 p.2) ⊆
          (Finset.univ : Finset (V × V)).filter (fun p => F'.Adj p.1 p.2) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Or.inl hp
      have hmem_ab : (a, b) ∈ (Finset.univ : Finset (V × V)).filter (fun p => F'.Adj p.1 p.2) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F', SimpleGraph.sup_adj,
          SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab_ne⟩
      have hnmem_ab : (a, b) ∉ (Finset.univ : Finset (V × V)).filter (fun p => F.Adj p.1 p.2) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hab_nF
      have hins_sub : insert (a, b) ((Finset.univ : Finset (V × V)).filter (fun p => F.Adj p.1 p.2)) ⊆
          (Finset.univ : Finset (V × V)).filter (fun p => F'.Adj p.1 p.2) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hmem_ab
        · exact hsub hp'
      have hcard_ins :
          (insert (a, b) ((Finset.univ : Finset (V × V)).filter (fun p => F.Adj p.1 p.2))).card =
            edgeCard F + 1 := Finset.card_insert_of_notMem hnmem_ab
      have hle_ins : edgeCard F + 1 ≤ edgeCard F' := by
        have hle' := Finset.card_le_card hins_sub
        rw [hcard_ins] at hle'
        exact hle'
      have hle : edgeCard F' ≤ edgeCard F := hF_max F' hF'_mem
      omega
    have hreach₁ : F.Reachable v w₁ := hreach_of_sdiff hw1 hFv hFw₁
    have hreach₂ : F.Reachable v w₂ := hreach_of_sdiff hw2 hFv hFw₂
    obtain ⟨p₁, hp₁⟩ := hreach₁.exists_isPath
    obtain ⟨p₂, hp₂⟩ := hreach₂.exists_isPath
    exact path_end_eq_of_deg_le_two F hF_lin.2 p₁ p₂ hp₁ hp₂ hFw₁ hFw₂ none
      ⟨hFv, G.ne_of_adj hw1.1, G.ne_of_adj hw2.1⟩

end OMA.LinearArboricityConjecture_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1_H2_R1.H1 :=
  OMA.LinearArboricityConjecture_R1_H2_R1_H2_R1_H1.h1_proof
