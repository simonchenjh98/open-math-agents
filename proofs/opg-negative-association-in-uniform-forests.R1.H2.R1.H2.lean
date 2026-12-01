import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1

-- Step opg-negative-association-in-uniform-forests.R1.H2.R1.H2: hypothesis H2 of reduction opg-negative-association-in-uniform-forests.R1.H2.R1
-- Credit: @simonchenjh98

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

private def SameBlock {V : Type*} (G : SimpleGraph V) (g₁ g₂ : Sym2 V) : Prop :=
  g₁ = g₂ ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ g₁ ∈ p.edges ∧ g₂ ∈ p.edges

private lemma start_notMem_support_tail {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) : x ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ _ => exact (List.nodup_cons.mp hp.support_nodup).1

private lemma exists_mem_edges_of_isCycle {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) : ∃ g : Sym2 V, g ∈ p.edges := by
  cases p with
  | nil => exact absurd hp Walk.not_isCycle_nil
  | @cons _ w _ _ _ => exact ⟨s(v, w), by simp [Walk.edges_cons]⟩

private lemma exists_cons_of_first_edge {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u w) (hp : p.IsPath) (he : s(u, v) ∈ p.edges) :
    ∃ (h1 : G.Adj u v) (r1 : G.Walk v w), p = Walk.cons h1 r1 := by
  cases p with
  | nil =>
    rw [Walk.edges_nil] at he
    exact absurd he (by simp)
  | @cons _ z _ h1 r1 =>
    have hr1p : r1.IsPath ∧ u ∉ r1.support := (Walk.cons_isPath_iff h1 r1).mp hp
    have hzv : z = v := by
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with hsym | hmem
      · rcases Sym2.eq_iff.mp hsym with ⟨_, hz⟩ | ⟨h2, _⟩
        · exact hz.symm
        · exact absurd h2 h1.ne
      · exact absurd (r1.fst_mem_support_of_mem_edges hmem) hr1p.2
    subst hzv
    exact ⟨h1, r1, rfl⟩

private lemma isCycle_split_edge_at_start {V : Type*} {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (he : s(u, v) ∈ c.edges) :
    ∃ (p : G.Walk v u), p.IsPath ∧
      (∀ g : Sym2 V, g ∈ c.edges ↔ g = s(u, v) ∨ g ∈ p.edges) ∧
      (∀ w : V, w ∈ c.support ↔ w ∈ p.support) := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | @cons _ w _ hadj q =>
    have hqp : q.IsPath := ((Walk.cons_isCycle_iff q hadj).mp hc).1
    by_cases hwv : w = v
    · subst hwv
      refine ⟨q, hqp, ?_, ?_⟩
      · intro g
        simp [Walk.edges_cons]
      · intro x
        simp only [Walk.support_cons, List.mem_cons]
        exact ⟨fun hx => hx.elim (fun h => h ▸ q.end_mem_support) id, Or.inr⟩
    · have heq : s(u, v) ∈ q.edges := by
        rw [Walk.edges_cons, List.mem_cons] at he
        refine he.resolve_left ?_
        intro hsym
        rcases Sym2.eq_iff.mp hsym with ⟨_, hv⟩ | ⟨h1, _⟩
        · exact hwv hv.symm
        · exact hadj.ne h1
      have hrev_cyc : (Walk.cons hadj q).reverse.IsCycle := hc.reverse
      have he_qrev : s(u, v) ∈ q.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse]
        exact heq
      obtain ⟨h1, r1, hqr⟩ := exists_cons_of_first_edge q.reverse hqp.reverse he_qrev
      have hrev_eq :
          (Walk.cons hadj q).reverse = Walk.cons h1 (r1.append (Walk.cons hadj.symm Walk.nil)) := by
        rw [Walk.reverse_cons, hqr]
        rfl
      have hcyc2 : (Walk.cons h1 (r1.append (Walk.cons hadj.symm Walk.nil))).IsCycle :=
        hrev_eq ▸ hrev_cyc
      let p : G.Walk v u := r1.append (Walk.cons hadj.symm Walk.nil)
      refine ⟨p, ((Walk.cons_isCycle_iff p h1).mp hcyc2).1, ?_, ?_⟩
      · intro g
        have h1g : g ∈ (Walk.cons hadj q).edges ↔ g ∈ (Walk.cons hadj q).reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]
        rw [h1g, hrev_eq, Walk.edges_cons, List.mem_cons]
      · intro x
        have h1s : x ∈ (Walk.cons hadj q).support ↔ x ∈ (Walk.cons hadj q).reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]
        rw [h1s, hrev_eq, Walk.support_cons, List.mem_cons]
        exact ⟨fun hx => hx.elim (fun h => h ▸ p.end_mem_support) id, Or.inr⟩

private lemma isCycle_split_edge {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) {u v : V} (he : s(u, v) ∈ c.edges) :
    ∃ (p : G.Walk v u), p.IsPath ∧
      (∀ g : Sym2 V, g ∈ c.edges ↔ g = s(u, v) ∨ g ∈ p.edges) ∧
      (∀ w : V, w ∈ c.support ↔ w ∈ p.support) := by
  have hu : u ∈ c.support := c.fst_mem_support_of_mem_edges he
  have hc₁ : (c.rotate u hu).IsCycle := (Walk.isCycle_rotate hu).mpr hc
  have he₁ : s(u, v) ∈ (c.rotate u hu).edges := (c.rotate_edges u hu).mem_iff.mpr he
  obtain ⟨p, hp, hedg, hsup⟩ := isCycle_split_edge_at_start hc₁ he₁
  refine ⟨p, hp, ?_, ?_⟩
  · intro g
    exact ((c.rotate_edges u hu).mem_iff.symm).trans (hedg g)
  · intro w
    exact (c.mem_support_rotate_iff u hu).symm.trans (hsup w)

private lemma path_minimal_bridge {V : Type*} {G : SimpleGraph V}
    (S : List V) (g : Sym2 V) :
    ∀ (n : ℕ) (a b : V) (p : G.Walk a b), p.length = n → p.IsPath →
      a ∈ S → b ∈ S → g ∈ p.edges →
      ∃ (x y : V) (q : G.Walk x y), q.IsPath ∧ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ g ∈ q.edges ∧
        ∀ w : V, w ∈ q.support → w ∈ S → w = x ∨ w = y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b p hlen hp ha hb hg
    by_cases hint : ∃ w : V, w ∈ p.support ∧ w ∈ S ∧ w ≠ a ∧ w ≠ b
    · rcases hint with ⟨w, hw, hwS, hwa, hwb⟩
      have hspec : (p.takeUntil w hw).append (p.dropUntil w hw) = p := p.take_spec hw
      have hedg : g ∈ (p.takeUntil w hw).edges ∨ g ∈ (p.dropUntil w hw).edges := by
        rw [← List.mem_append, ← Walk.edges_append, hspec]
        exact hg
      rcases hedg with hg1 | hg2
      · have hlt : (p.takeUntil w hw).length < n := hlen ▸ p.length_takeUntil_lt_length hw hwb
        have hp1 : (p.takeUntil w hw).IsPath := hp.takeUntil hw
        exact ih _ hlt a w (p.takeUntil w hw) rfl hp1 ha hwS hg1
      · have hlt : (p.dropUntil w hw).length < n := hlen ▸ p.length_dropUntil_lt_length hw hwa
        have hp2 : (p.dropUntil w hw).IsPath := hp.dropUntil hw
        exact ih _ hlt w b (p.dropUntil w hw) rfl hp2 hwS hb hg2
    · refine ⟨a, b, p, hp, ha, hb, ?_, hg, ?_⟩
      · intro hab
        subst hab
        have hnil : p = Walk.nil := Walk.isPath_iff_eq_nil.mp hp
        rw [hnil, Walk.edges_nil] at hg
        exact absurd hg (by simp)
      · intro w hw hwS
        by_contra hne
        exact hint ⟨w, hw, hwS, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩

private lemma eq_edge_of_length_le_one {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hab : a ≠ b) (hl : p.length ≤ 1) {g : Sym2 V} (hg : g ∈ p.edges) :
    g = s(a, b) := by
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ c _ _ p' =>
    cases p' with
    | nil => simpa [Walk.edges_cons, Walk.edges_nil] using hg
    | cons _ _ => simp [Walk.length_cons] at hl

private lemma sameBlock_trans {V : Type*} {G : SimpleGraph V} {g₁ g₂ g₃ : Sym2 V}
    (h12 : SameBlock G g₁ g₂) (h23 : SameBlock G g₂ g₃) : SameBlock G g₁ g₃ := by
  by_cases hg13 : g₁ = g₃
  · exact Or.inl hg13
  rcases h12 with rfl | ⟨v₁, c₁, hc₁, hg1_1, hg2_1⟩
  · exact h23
  rcases h23 with rfl | ⟨v₂, c₂, hc₂, hg2_2, hg3_2⟩
  · exact Or.inr ⟨v₁, c₁, hc₁, hg1_1, hg2_1⟩
  by_cases hg12 : g₁ = g₂
  · subst hg12
    exact Or.inr ⟨v₂, c₂, hc₂, hg2_2, hg3_2⟩
  revert hg12 hg2_1 hg2_2
  refine Sym2.ind (fun u v hg12 hg2_1 hg2_2 => ?_) g₂
  obtain ⟨p₁, hp₁, hedg₁, _⟩ := isCycle_split_edge hc₁ hg2_1
  have hg1_p₁ : g₁ ∈ p₁.edges := ((hedg₁ g₁).mp hg1_1).resolve_left hg12
  have hv₂ : v ∈ c₂.support := c₂.snd_mem_support_of_mem_edges hg2_2
  have hu₂ : u ∈ c₂.support := c₂.fst_mem_support_of_mem_edges hg2_2
  obtain ⟨x, y, Q, hQ, hx₂, hy₂, hxy, hg1Q, hQint⟩ :=
    path_minimal_bridge c₂.support g₁ p₁.length v u p₁ rfl hp₁ hv₂ hu₂ hg1_p₁
  let c₃ : G.Walk y y := c₂.rotate y hy₂
  have hc₃ : c₃.IsCycle := (Walk.isCycle_rotate hy₂).mpr hc₂
  have hx₃ : x ∈ c₃.support := (c₂.mem_support_rotate_iff y hy₂).mpr hx₂
  have hg3₃ : g₃ ∈ c₃.edges := (c₂.rotate_edges y hy₂).mem_iff.mpr hg3_2
  let r₁ : G.Walk y x := c₃.takeUntil x hx₃
  let r₂ : G.Walk x y := c₃.dropUntil x hx₃
  have hspec : r₁.append r₂ = c₃ := c₃.take_spec hx₃
  have hr₁_nnil : ¬ r₁.Nil := Walk.not_nil_of_ne hxy.symm
  have hr₂_nnil : ¬ r₂.Nil := Walk.not_nil_of_ne hxy
  have hr₁p : r₁.IsPath := Walk.IsCycle.isPath_of_append_left hr₂_nnil (hspec.symm ▸ hc₃)
  have hr₂p : r₂.IsPath := Walk.IsCycle.isPath_of_append_right hr₁_nnil (hspec.symm ▸ hc₃)
  have hg3_split : g₃ ∈ r₁.edges ∨ g₃ ∈ r₂.edges := by
    rw [← List.mem_append, ← Walk.edges_append, hspec]
    exact hg3₃
  have hexR : ∃ R : G.Walk y x, R.IsPath ∧ g₃ ∈ R.edges ∧
      ∀ w : V, w ∈ R.support → w ∈ c₂.support := by
    rcases hg3_split with hg3_1 | hg3_2'
    · refine ⟨r₁, hr₁p, hg3_1, ?_⟩
      intro w hw
      exact (c₂.mem_support_rotate_iff y hy₂).mp (c₃.support_takeUntil_subset_support hx₃ hw)
    · refine ⟨r₂.reverse, hr₂p.reverse, ?_, ?_⟩
      · rw [Walk.edges_reverse, List.mem_reverse]
        exact hg3_2'
      · intro w hw
        rw [Walk.support_reverse, List.mem_reverse] at hw
        exact (c₂.mem_support_rotate_iff y hy₂).mp (c₃.support_dropUntil_subset_support hx₃ hw)
  obtain ⟨R, hR, hg3R, hRsup⟩ := hexR
  have hdisj : Q.support.tail.Disjoint R.support.tail := by
    intro w hwQ hwR
    have hwQ' : w ∈ Q.support := List.mem_of_mem_tail hwQ
    have hwR' : w ∈ R.support := List.mem_of_mem_tail hwR
    rcases hQint w hwQ' (hRsup w hwR') with rfl | rfl
    · exact start_notMem_support_tail Q hQ hwQ
    · exact start_notMem_support_tail R hR hwR
  have hlen : 1 < Q.length ∨ 1 < R.length := by
    by_contra hle
    have hQ1 : Q.length ≤ 1 := by omega
    have hR1 : R.length ≤ 1 := by omega
    have h1 : g₁ = s(x, y) := eq_edge_of_length_le_one Q hxy hQ1 hg1Q
    have h3 : g₃ = s(y, x) := eq_edge_of_length_le_one R hxy.symm hR1 hg3R
    exact hg13 (h1.trans (Sym2.eq_swap.trans h3.symm))
  refine Or.inr ⟨x, Q.append R, hQ.isCycle_append hR hdisj hlen, ?_, ?_⟩
  · rw [Walk.edges_append]
    exact List.mem_append_left _ hg1Q
  · rw [Walk.edges_append]
    exact List.mem_append_right _ hg3R

theorem OMA.solution : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1.H2 := by
  classical
  intro V _ G e f he hf hne _ _ hsep
  let E₁ : Set (Sym2 V) := {g : Sym2 V | g ∈ G.edgeSet ∧ SameBlock G e g}
  let E₂ : Set (Sym2 V) := {g : Sym2 V | g ∈ G.edgeSet ∧ ¬ SameBlock G e g}
  have hE₁G : E₁ ⊆ G.edgeSet := fun _ h => h.1
  have hE₂G : E₂ ⊆ G.edgeSet := fun _ h => h.1
  have hdisjE : Disjoint E₁ E₂ := Set.disjoint_left.mpr (fun _ h1 h2 => h2.2 h1.2)
  have heE₁ : e ∈ E₁ := ⟨he, Or.inl rfl⟩
  have hfE₂ : f ∈ E₂ := ⟨hf, fun h => by
    rcases h with rfl | ⟨v, p, hp, h1, h2⟩
    · exact hne rfl
    · exact hsep ⟨v, p, hp, h1, h2⟩⟩
  have hacyclic : ∀ (F₁ F₂ : Set (Sym2 V)), F₁ ⊆ E₁ → F₂ ⊆ E₂ →
      ((fromEdgeSet (F₁ ∪ F₂)).IsAcyclic ↔
        (fromEdgeSet F₁).IsAcyclic ∧ (fromEdgeSet F₂).IsAcyclic) := by
    intro F₁ F₂ hF₁ hF₂
    refine ⟨fun h => ⟨h.anti (fromEdgeSet_mono Set.subset_union_left),
      h.anti (fromEdgeSet_mono Set.subset_union_right)⟩, ?_⟩
    rintro ⟨h1, h2⟩ v p hp
    have hsubG : ∀ x : Sym2 V, x ∈ p.edges → x ∈ G.edgeSet := by
      intro x hx
      have hm := p.edges_subset_edgeSet hx
      rw [edgeSet_fromEdgeSet] at hm
      exact (Set.union_subset (hF₁.trans hE₁G) (hF₂.trans hE₂G)) hm.1
    have hpG : (p.transfer G hsubG).IsCycle := (Walk.isCycle_transfer hsubG).mpr hp
    obtain ⟨g₀, hg₀⟩ := exists_mem_edges_of_isCycle hp
    have hg₀G : g₀ ∈ (p.transfer G hsubG).edges := by
      rw [Walk.edges_transfer]
      exact hg₀
    by_cases hsb0 : SameBlock G e g₀
    · have hsub1 : ∀ x : Sym2 V, x ∈ p.edges → x ∈ (fromEdgeSet F₁).edgeSet := by
        intro x hx
        have hm := p.edges_subset_edgeSet hx
        rw [edgeSet_fromEdgeSet] at hm ⊢
        have hxG : x ∈ (p.transfer G hsubG).edges := by
          rw [Walk.edges_transfer]
          exact hx
        have hsbx : SameBlock G e x :=
          sameBlock_trans hsb0 (Or.inr ⟨v, p.transfer G hsubG, hpG, hg₀G, hxG⟩)
        exact ⟨hm.1.resolve_right (fun hx2 => (hF₂ hx2).2 hsbx), hm.2⟩
      exact h1 (p.transfer (fromEdgeSet F₁) hsub1) ((Walk.isCycle_transfer hsub1).mpr hp)
    · have hsub2 : ∀ x : Sym2 V, x ∈ p.edges → x ∈ (fromEdgeSet F₂).edgeSet := by
        intro x hx
        have hm := p.edges_subset_edgeSet hx
        rw [edgeSet_fromEdgeSet] at hm ⊢
        have hxG : x ∈ (p.transfer G hsubG).edges := by
          rw [Walk.edges_transfer]
          exact hx
        have hnsbx : ¬ SameBlock G e x := fun hsbx =>
          hsb0 (sameBlock_trans hsbx (Or.inr ⟨v, p.transfer G hsubG, hpG, hxG, hg₀G⟩))
        exact ⟨hm.1.resolve_left (fun hx1 => hnsbx (hF₁ hx1).2), hm.2⟩
      exact h2 (p.transfer (fromEdgeSet F₂) hsub2) ((Walk.isCycle_transfer hsub2).mpr hp)
  let A₁ : Set (Sym2 V) → Set (Set (Sym2 V)) :=
    fun S₁ => {F₁ : Set (Sym2 V) | F₁ ⊆ E₁ ∧ (fromEdgeSet F₁).IsAcyclic ∧ S₁ ⊆ F₁}
  let A₂ : Set (Sym2 V) → Set (Set (Sym2 V)) :=
    fun S₂ => {F₂ : Set (Sym2 V) | F₂ ⊆ E₂ ∧ (fromEdgeSet F₂).IsAcyclic ∧ S₂ ⊆ F₂}
  have hfactor : ∀ (S₁ S₂ : Set (Sym2 V)), S₁ ⊆ E₁ → S₂ ⊆ E₂ →
      numForests G (S₁ ∪ S₂) = (A₁ S₁).ncard * (A₂ S₂).ncard := by
    intro S₁ S₂ hS₁ hS₂
    rw [← Set.ncard_prod]
    symm
    unfold numForests
    apply Set.ncard_congr (fun (P : Set (Sym2 V) × Set (Sym2 V)) _ => P.1 ∪ P.2)
    · rintro ⟨F₁, F₂⟩ ⟨⟨hF₁E, hF₁A, hS₁F₁⟩, ⟨hF₂E, hF₂A, hS₂F₂⟩⟩
      exact ⟨Set.union_subset (hF₁E.trans hE₁G) (hF₂E.trans hE₂G),
        (hacyclic F₁ F₂ hF₁E hF₂E).mpr ⟨hF₁A, hF₂A⟩,
        Set.union_subset_union hS₁F₁ hS₂F₂⟩
    · rintro ⟨F₁, F₂⟩ ⟨F₁', F₂'⟩ ⟨⟨hF₁E, _, _⟩, ⟨hF₂E, _, _⟩⟩ ⟨⟨hF₁'E, _, _⟩, ⟨hF₂'E, _, _⟩⟩ heq
      change F₁ ∪ F₂ = F₁' ∪ F₂' at heq
      refine Prod.ext ?_ ?_
      · ext x
        constructor
        · intro hx
          have hmem : x ∈ F₁' ∪ F₂' := heq ▸ Or.inl hx
          exact hmem.resolve_right (fun hx2 => Set.disjoint_left.mp hdisjE (hF₁E hx) (hF₂'E hx2))
        · intro hx
          have hmem : x ∈ F₁ ∪ F₂ := heq.symm ▸ Or.inl hx
          exact hmem.resolve_right (fun hx2 => Set.disjoint_left.mp hdisjE (hF₁'E hx) (hF₂E hx2))
      · ext x
        constructor
        · intro hx
          have hmem : x ∈ F₁' ∪ F₂' := heq ▸ Or.inr hx
          exact hmem.resolve_left (fun hx1 => Set.disjoint_left.mp hdisjE (hF₁'E hx1) (hF₂E hx))
        · intro hx
          have hmem : x ∈ F₁ ∪ F₂ := heq.symm ▸ Or.inr hx
          exact hmem.resolve_left (fun hx1 => Set.disjoint_left.mp hdisjE (hF₁E hx1) (hF₂'E hx))
    · rintro F ⟨hFG, hFA, hSF⟩
      refine ⟨(F ∩ E₁, F ∩ E₂), ⟨⟨Set.inter_subset_right,
        hFA.anti (fromEdgeSet_mono Set.inter_subset_left),
        Set.subset_inter (Set.subset_union_left.trans hSF) hS₁⟩,
        ⟨Set.inter_subset_right,
        hFA.anti (fromEdgeSet_mono Set.inter_subset_left),
        Set.subset_inter (Set.subset_union_right.trans hSF) hS₂⟩⟩, ?_⟩
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hsb : SameBlock G e x
        · exact Or.inl ⟨hx, hFG hx, hsb⟩
        · exact Or.inr ⟨hx, hFG hx, hsb⟩
  have h00 : numForests G ∅ = (A₁ ∅).ncard * (A₂ ∅).ncard := by
    simpa [Set.empty_union] using hfactor ∅ ∅ (Set.empty_subset _) (Set.empty_subset _)
  have h10 : numForests G {e} = (A₁ {e}).ncard * (A₂ ∅).ncard := by
    simpa [Set.union_empty] using
      hfactor {e} ∅ (Set.singleton_subset_iff.mpr heE₁) (Set.empty_subset _)
  have h01 : numForests G {f} = (A₁ ∅).ncard * (A₂ {f}).ncard := by
    simpa [Set.empty_union] using
      hfactor ∅ {f} (Set.empty_subset _) (Set.singleton_subset_iff.mpr hfE₂)
  have h11 : numForests G {e, f} = (A₁ {e}).ncard * (A₂ {f}).ncard := by
    have hun : ({e} : Set (Sym2 V)) ∪ {f} = {e, f} := by
      ext x
      simp
    simpa [hun] using
      hfactor {e} {f} (Set.singleton_subset_iff.mpr heE₁) (Set.singleton_subset_iff.mpr hfE₂)
  rw [h11, h00, h10, h01]
  exact (show ((A₁ {e}).ncard * (A₂ {f}).ncard) * ((A₁ ∅).ncard * (A₂ ∅).ncard) =
      ((A₁ {e}).ncard * (A₂ ∅).ncard) * ((A₁ ∅).ncard * (A₂ {f}).ncard) by ring).le
