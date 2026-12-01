import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1

namespace OMA.Erdos101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1_H1

open EuclideanGeometry Finset Function
open scoped Classical

private lemma card_triple_le {α : Type*} [DecidableEq α] {s : Finset α}
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ s.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ s := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hna : a ∉ ({b, c} : Finset α) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hab, hac⟩
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem hna, card_pair hbc]
  rw [← h3]
  exact card_le_card hsub

/-- Every capacity-2 family of 2-element sets over a finite subset `W` admits two injective
selectors picking distinct elements from each pair. Proved by peeling degree-1 vertices
and applying Hall's marriage theorem on the 2-regular core. -/
private lemma orient_pairs_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : α → Finset β) :
    ∀ (W : Finset α),
      (∀ p ∈ W, (E p).card = 2) →
      (∀ b : β, (W.filter (fun p => b ∈ E p)).card ≤ 2) →
      ∃ f g : ↥W → β, Injective f ∧ Injective g ∧
        ∀ p : ↥W, f p ∈ E p.val ∧ g p ∈ E p.val ∧ f p ≠ g p := by
  intro W
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | h k ih =>
    intro htwo hcap
    by_cases hdeg1 : ∃ b₀ : β, (W.filter (fun p => b₀ ∈ E p)).card = 1
    · obtain ⟨b₀, hb₀_card⟩ := hdeg1
      obtain ⟨p₀, hp₀_eq⟩ := card_eq_one.mp hb₀_card
      have hp₀_mem_f : p₀ ∈ W.filter (fun p => b₀ ∈ E p) := by
        rw [hp₀_eq]; exact mem_singleton_self p₀
      have hp₀W : p₀ ∈ W := (mem_filter.mp hp₀_mem_f).1
      have hb₀_E : b₀ ∈ E p₀ := (mem_filter.mp hp₀_mem_f).2
      have huniq_b₀ : ∀ p ∈ W, b₀ ∈ E p → p = p₀ := by
        intro p hpW hbp
        have hm : p ∈ W.filter (fun q => b₀ ∈ E q) := mem_filter.mpr ⟨hpW, hbp⟩
        rw [hp₀_eq] at hm
        exact mem_singleton.mp hm
      have herase_pos : 0 < ((E p₀).erase b₀).card := by
        rw [card_erase_of_mem hb₀_E, htwo p₀ hp₀W]; omega
      obtain ⟨b₁, hb₁_er⟩ := card_pos.mp herase_pos
      have hb₁_ne : b₁ ≠ b₀ := (mem_erase.mp hb₁_er).1
      have hb₁_E : b₁ ∈ E p₀ := (mem_erase.mp hb₁_er).2
      let W' : Finset α := W.erase p₀
      have hW'_lt : W'.card < k := by
        rw [← hcard]; exact card_erase_lt_of_mem hp₀W
      have hW'_two : ∀ p ∈ W', (E p).card = 2 :=
        fun p hp => htwo p (mem_of_mem_erase hp)
      have hW'_cap : ∀ b : β, (W'.filter (fun p => b ∈ E p)).card ≤ 2 := by
        intro b
        refine (card_le_card ?_).trans (hcap b)
        intro p hp
        exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
      obtain ⟨f', g', hf', hg', hfg'⟩ := ih W'.card hW'_lt W' rfl hW'_two hW'_cap
      have hb₀_not_f' : ∀ q : ↥W', f' q ≠ b₀ := by
        intro q hq
        have hmem : b₀ ∈ E q.val := hq ▸ (hfg' q).1
        have heq := huniq_b₀ q.val (mem_of_mem_erase q.prop) hmem
        exact (mem_erase.mp q.prop).1 heq
      have hb₀_not_g' : ∀ q : ↥W', g' q ≠ b₀ := by
        intro q hq
        have hmem : b₀ ∈ E q.val := hq ▸ (hfg' q).2.1
        have heq := huniq_b₀ q.val (mem_of_mem_erase q.prop) hmem
        exact (mem_erase.mp q.prop).1 heq
      have hb₁_not_both : ¬ ((∃ q₁ : ↥W', f' q₁ = b₁) ∧ (∃ q₂ : ↥W', g' q₂ = b₁)) := by
        rintro ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
        have hne12 : q₁.val ≠ q₂.val := by
          intro he
          have heq : q₁ = q₂ := Subtype.ext he
          exact (hfg' q₁).2.2 (hq₁.trans (heq ▸ hq₂.symm))
        have h3 : 3 ≤ (W.filter (fun p => b₁ ∈ E p)).card :=
          card_triple_le
            (mem_filter.mpr ⟨hp₀W, hb₁_E⟩)
            (mem_filter.mpr ⟨mem_of_mem_erase q₁.prop, hq₁ ▸ (hfg' q₁).1⟩)
            (mem_filter.mpr ⟨mem_of_mem_erase q₂.prop, hq₂ ▸ (hfg' q₂).2.1⟩)
            (Ne.symm (mem_erase.mp q₁.prop).1)
            (Ne.symm (mem_erase.mp q₂.prop).1)
            hne12
        have := hcap b₁
        omega
      by_cases hg1 : ∃ q : ↥W', g' q = b₁
      · have hb₁_not_f' : ∀ q : ↥W', f' q ≠ b₁ := fun q hq => hb₁_not_both ⟨⟨q, hq⟩, hg1⟩
        let f : ↥W → β := fun p =>
          if h : p.val = p₀ then b₁ else f' ⟨p.val, mem_erase.mpr ⟨h, p.prop⟩⟩
        let g : ↥W → β := fun p =>
          if h : p.val = p₀ then b₀ else g' ⟨p.val, mem_erase.mpr ⟨h, p.prop⟩⟩
        refine ⟨f, g, ?_, ?_, ?_⟩
        · intro x y hxy
          dsimp only [f] at hxy
          by_cases hx : x.val = p₀ <;> by_cases hy : y.val = p₀
          · exact Subtype.ext (hx.trans hy.symm)
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hb₁_not_f' ⟨y.val, mem_erase.mpr ⟨hy, y.prop⟩⟩ hxy.symm).elim
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hb₁_not_f' ⟨x.val, mem_erase.mpr ⟨hx, x.prop⟩⟩ hxy).elim
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Subtype.ext (congrArg Subtype.val (hf' hxy))
        · intro x y hxy
          dsimp only [g] at hxy
          by_cases hx : x.val = p₀ <;> by_cases hy : y.val = p₀
          · exact Subtype.ext (hx.trans hy.symm)
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hb₀_not_g' ⟨y.val, mem_erase.mpr ⟨hy, y.prop⟩⟩ hxy.symm).elim
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hb₀_not_g' ⟨x.val, mem_erase.mpr ⟨hx, x.prop⟩⟩ hxy).elim
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Subtype.ext (congrArg Subtype.val (hg' hxy))
        · intro p
          dsimp only [f, g]
          by_cases hp : p.val = p₀
          · simp only [hp, ↓reduceDIte]
            exact ⟨hb₁_E, hb₀_E, hb₁_ne⟩
          · simp only [hp, ↓reduceDIte]
            exact hfg' ⟨p.val, mem_erase.mpr ⟨hp, p.prop⟩⟩
      · have hb₁_not_g' : ∀ q : ↥W', g' q ≠ b₁ := fun q hq => hg1 ⟨q, hq⟩
        let f : ↥W → β := fun p =>
          if h : p.val = p₀ then b₀ else f' ⟨p.val, mem_erase.mpr ⟨h, p.prop⟩⟩
        let g : ↥W → β := fun p =>
          if h : p.val = p₀ then b₁ else g' ⟨p.val, mem_erase.mpr ⟨h, p.prop⟩⟩
        refine ⟨f, g, ?_, ?_, ?_⟩
        · intro x y hxy
          dsimp only [f] at hxy
          by_cases hx : x.val = p₀ <;> by_cases hy : y.val = p₀
          · exact Subtype.ext (hx.trans hy.symm)
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hb₀_not_f' ⟨y.val, mem_erase.mpr ⟨hy, y.prop⟩⟩ hxy.symm).elim
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hb₀_not_f' ⟨x.val, mem_erase.mpr ⟨hx, x.prop⟩⟩ hxy).elim
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Subtype.ext (congrArg Subtype.val (hf' hxy))
        · intro x y hxy
          dsimp only [g] at hxy
          by_cases hx : x.val = p₀ <;> by_cases hy : y.val = p₀
          · exact Subtype.ext (hx.trans hy.symm)
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hb₁_not_g' ⟨y.val, mem_erase.mpr ⟨hy, y.prop⟩⟩ hxy.symm).elim
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hb₁_not_g' ⟨x.val, mem_erase.mpr ⟨hx, x.prop⟩⟩ hxy).elim
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Subtype.ext (congrArg Subtype.val (hg' hxy))
        · intro p
          dsimp only [f, g]
          by_cases hp : p.val = p₀
          · simp only [hp, ↓reduceDIte]
            exact ⟨hb₀_E, hb₁_E, hb₁_ne.symm⟩
          · simp only [hp, ↓reduceDIte]
            exact hfg' ⟨p.val, mem_erase.mpr ⟨hp, p.prop⟩⟩
    · -- Case 2: Every vertex in `U = W.biUnion E` has degree exactly 2 in `W`.
      let U : Finset β := W.biUnion E
      have hU_deg2 : ∀ b ∈ U, (W.filter (fun p => b ∈ E p)).card = 2 := by
        intro b hb
        obtain ⟨p, hpW, hbp⟩ := mem_biUnion.mp hb
        have hpos : 1 ≤ (W.filter (fun q => b ∈ E q)).card :=
          card_pos.mpr ⟨p, mem_filter.mpr ⟨hpW, hbp⟩⟩
        have hne1 : (W.filter (fun q => b ∈ E q)).card ≠ 1 := fun h => hdeg1 ⟨b, h⟩
        have hle2 := hcap b
        omega
      let t : ↥W → Finset β := fun p => E p.val
      have hhall : ∀ A : Finset ↥W, A.card ≤ (A.biUnion t).card := by
        intro A
        have hlow : 2 * A.card = ∑ p ∈ A, (t p).card := by
          have h2 : ∀ p ∈ A, (t p).card = 2 := fun p _ => htwo p.val p.prop
          rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
        have hdouble :
            ∑ p ∈ A, (t p).card =
              ∑ b ∈ A.biUnion t, (A.filter (fun p => b ∈ t p)).card := by
          have h1 : ∀ p ∈ A, (t p).card =
              ∑ b ∈ A.biUnion t, (if b ∈ t p then 1 else 0) := by
            intro p hp
            have heq : t p = (A.biUnion t).filter (fun b => b ∈ t p) := by
              ext b
              simp only [mem_filter, mem_biUnion]
              exact ⟨fun hb => ⟨⟨p, hp, hb⟩, hb⟩, fun h => h.2⟩
            rw [heq, card_filter]
          rw [sum_congr rfl h1, sum_comm]
          refine sum_congr rfl (fun b _ => ?_)
          rw [card_filter]
        have hup : ∑ b ∈ A.biUnion t, (A.filter (fun p => b ∈ t p)).card ≤
            (A.biUnion t).card * 2 := by
          have hbound : ∀ b ∈ A.biUnion t, (A.filter (fun p => b ∈ t p)).card ≤ 2 := by
            intro b _
            have himg : (A.filter (fun p => b ∈ t p)).image Subtype.val ⊆
                W.filter (fun q => b ∈ E q) := by
              intro q hq
              rcases mem_image.mp hq with ⟨p, hp, rfl⟩
              exact mem_filter.mpr ⟨p.prop, (mem_filter.mp hp).2⟩
            calc (A.filter (fun p => b ∈ t p)).card
                = ((A.filter (fun p => b ∈ t p)).image Subtype.val).card :=
                    (card_image_of_injective _ Subtype.val_injective).symm
              _ ≤ (W.filter (fun q => b ∈ E q)).card := card_le_card himg
              _ ≤ 2 := hcap b
          calc ∑ b ∈ A.biUnion t, (A.filter (fun p => b ∈ t p)).card
              ≤ ∑ _b ∈ A.biUnion t, 2 := sum_le_sum hbound
            _ = (A.biUnion t).card * 2 := by rw [sum_const, smul_eq_mul]
        omega
      obtain ⟨f, hf_inj, hf_mem⟩ :=
        (all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
      have hW_eq_U : W.card = U.card := by
        have hlow : 2 * W.card = ∑ p ∈ W, (E p).card := by
          rw [sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]
        have hdouble :
            ∑ p ∈ W, (E p).card =
              ∑ b ∈ U, (W.filter (fun p => b ∈ E p)).card := by
          have h1 : ∀ p ∈ W, (E p).card = ∑ b ∈ U, (if b ∈ E p then 1 else 0) := by
            intro p hp
            have heq : E p = U.filter (fun b => b ∈ E p) := by
              ext b
              simp only [mem_filter, U, mem_biUnion]
              exact ⟨fun hb => ⟨⟨p, hp, hb⟩, hb⟩, fun h => h.2⟩
            rw [heq, card_filter]
          rw [sum_congr rfl h1, sum_comm]
          refine sum_congr rfl (fun b _ => ?_)
          rw [card_filter]
        have hright : ∑ b ∈ U, (W.filter (fun p => b ∈ E p)).card = U.card * 2 := by
          rw [sum_congr rfl hU_deg2, sum_const, smul_eq_mul]
        omega
      have hf_img_eq : (univ : Finset ↥W).image f = U := by
        apply eq_of_subset_of_card_le
        · intro b hb
          rcases mem_image.mp hb with ⟨p, _, rfl⟩
          exact mem_biUnion.mpr ⟨p.val, p.prop, hf_mem p⟩
        · rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_coe, hW_eq_U]
      have hf_surj : ∀ b ∈ U, ∃ p : ↥W, f p = b := by
        intro b hb
        rw [← hf_img_eq] at hb
        rcases mem_image.mp hb with ⟨p, _, rfl⟩
        exact ⟨p, rfl⟩
      have hother : ∀ p : ↥W, ∃ b : β, b ∈ E p.val ∧ b ≠ f p := by
        intro p
        have hpos : 0 < ((E p.val).erase (f p)).card := by
          rw [card_erase_of_mem (hf_mem p), htwo p.val p.prop]; omega
        obtain ⟨b, hb⟩ := card_pos.mp hpos
        exact ⟨b, (mem_erase.mp hb).2, (mem_erase.mp hb).1⟩
      choose g hg_mem hg_ne using hother
      refine ⟨f, g, hf_inj, ?_, fun p => ⟨hf_mem p, hg_mem p, (hg_ne p).symm⟩⟩
      intro p₁ p₂ hgp
      by_contra hne
      have hbU : g p₁ ∈ U := mem_biUnion.mpr ⟨p₁.val, p₁.prop, hg_mem p₁⟩
      obtain ⟨p₃, hp₃⟩ := hf_surj (g p₁) hbU
      have hp13 : p₁.val ≠ p₃.val := by
        intro he
        have hsub : p₁ = p₃ := Subtype.ext he
        rw [← hsub] at hp₃
        exact hg_ne p₁ hp₃.symm
      have hp23 : p₂.val ≠ p₃.val := by
        intro he
        have hsub : p₂ = p₃ := Subtype.ext he
        rw [← hsub] at hp₃
        exact hg_ne p₂ (hgp.symm.trans hp₃.symm)
      have hp12 : p₁.val ≠ p₂.val := fun he => hne (Subtype.ext he)
      have h3 : 3 ≤ (W.filter (fun p => g p₁ ∈ E p)).card :=
        card_triple_le
          (mem_filter.mpr ⟨p₁.prop, hg_mem p₁⟩)
          (mem_filter.mpr ⟨p₂.prop, by rw [← hgp]; exact hg_mem p₂⟩)
          (mem_filter.mpr ⟨p₃.prop, by rw [← hp₃]; exact hf_mem p₃⟩)
          hp12 hp13 hp23
      have := hcap (g p₁)
      omega

private lemma h1_proof :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1.H1 := by
  intro V B hcap hgen
  let S : Finset (AffineSubspace ℝ ℝ²) :=
    (B.powersetCard 2).image (fun ab : Finset ℝ² => affineSpan ℝ (ab : Set ℝ²))
  have hsec : ∀ {a b : ℝ²}, a ∈ B → b ∈ B → a ≠ b → line[ℝ, a, b] ∈ S := by
    intro a b ha hb hab
    refine mem_image.mpr ⟨{a, b}, mem_powersetCard.mpr ⟨?_, card_pair hab⟩, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · rw [coe_insert, coe_singleton]
  have hcapS : ∀ L : ↥S, (V.filter (fun p => p ∈ L.val)).card ≤ 2 := by
    intro L
    obtain ⟨ab, hab, hEq⟩ := mem_image.mp L.prop
    obtain ⟨hsub, hcard2⟩ := mem_powersetCard.mp hab
    obtain ⟨a, b, hab_ne, rfl⟩ := card_eq_two.mp hcard2
    rw [← hEq, coe_insert, coe_singleton]
    exact hcap a (hsub (mem_insert_self a {b})) b
      (hsub (mem_insert_of_mem (mem_singleton_self b))) hab_ne
  have hwit : ∀ p : ℝ², p ∈ V → ∃ E : Finset ↥S, E.card = 2 ∧ ∀ L ∈ E, p ∈ L.val := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hneL, hp1, hp2⟩ := hgen p hp
    let L₁ : ↥S := ⟨line[ℝ, a, b], hsec ha hb hab⟩
    let L₂ : ↥S := ⟨line[ℝ, c, d], hsec hc hd hcd⟩
    have hLne : L₁ ≠ L₂ := fun he => hneL (congrArg Subtype.val he)
    refine ⟨{L₁, L₂}, card_pair hLne, ?_⟩
    intro L hL
    simp only [mem_insert, mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact hp1
    · exact hp2
  let E : ℝ² → Finset ↥S := fun p =>
    if hp : p ∈ V then Classical.choose (hwit p hp) else ∅
  have hE_two : ∀ p ∈ V, (E p).card = 2 := by
    intro p hp
    dsimp only [E]
    rw [dif_pos hp]
    exact (Classical.choose_spec (hwit p hp)).1
  have hE_inc : ∀ p ∈ V, ∀ L ∈ E p, p ∈ L.val := by
    intro p hp L hL
    dsimp only [E] at hL
    rw [dif_pos hp] at hL
    exact (Classical.choose_spec (hwit p hp)).2 L hL
  have hE_cap : ∀ L : ↥S, (V.filter (fun p => L ∈ E p)).card ≤ 2 := by
    intro L
    refine (card_le_card ?_).trans (hcapS L)
    intro p hp
    obtain ⟨hpV, hLE⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpV, hE_inc p hpV L hLE⟩
  obtain ⟨f0, g0, hf0_inj, hg0_inj, hfg0⟩ := orient_pairs_subset E V hE_two hE_cap
  let f : ↥V ↪ ↥S := ⟨f0, hf0_inj⟩
  let g : ↥V ↪ ↥S := ⟨g0, hg0_inj⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  have hmeet : ∀ p : ↥V, f p ≠ σ (f p) ∧ p.val ∈ (f p).val ∧ p.val ∈ (σ (f p)).val := by
    intro p
    rw [hσ p]
    have hp := hfg0 p
    exact ⟨hp.2.2, hE_inc p.val p.prop (f0 p) hp.1, hE_inc p.val p.prop (g0 p) hp.2.1⟩
  let D : Finset ↥S := univ.map f
  let I : Finset ↥S := D ∩ D.map σ.toEmbedding
  have hS_le : S.card ≤ B.card.choose 2 := by
    calc S.card ≤ (B.powersetCard 2).card := card_image_le
      _ = B.card.choose 2 := card_powersetCard 2 B
  have hchoose : 2 * B.card.choose 2 + B.card = B.card ^ 2 := by
    have hgen_c : ∀ n : ℕ, 2 * n.choose 2 + n = n ^ 2 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        nlinarith
    exact hgen_c B.card
  have hoverlap : 4 * V.card + B.card ≤ B.card ^ 2 + 2 * I.card := by
    have hD_card : D.card = V.card := by simp [D]
    have hD'_card : (D.map σ.toEmbedding).card = V.card := by simp [D]
    have hunion_le : (D ∪ D.map σ.toEmbedding).card ≤ S.card := by
      simpa only [Fintype.card_coe] using card_le_univ (D ∪ D.map σ.toEmbedding)
    have hie := card_union_add_card_inter D (D.map σ.toEmbedding)
    change (D ∪ D.map σ.toEmbedding).card + I.card = D.card + (D.map σ.toEmbedding).card at hie
    omega
  have hfull : ∀ L ∈ I, (V.filter (fun p => p ∈ L.val)).card = 2 := by
    intro L hL
    obtain ⟨hLD, hLD'⟩ := mem_inter.mp hL
    obtain ⟨p₁, _, hp₁⟩ := mem_map.mp hLD
    obtain ⟨M, hMD, hML⟩ := mem_map.mp hLD'
    obtain ⟨p₂, _, hp₂⟩ := mem_map.mp hMD
    have hσp₂ : σ (f p₂) = L := (congrArg σ hp₂).trans hML
    have hp12 : p₁.val ≠ p₂.val := by
      intro he
      have hsub : p₁ = p₂ := Subtype.ext he
      rw [← hsub] at hσp₂
      exact (hmeet p₁).1 (hp₁.trans hσp₂.symm)
    have hpair_sub : ({p₁.val, p₂.val} : Finset ℝ²) ⊆ V.filter (fun x => x ∈ L.val) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨p₁.prop, by rw [← hp₁]; exact (hmeet p₁).2.1⟩
      · exact mem_filter.mpr ⟨p₂.prop, by rw [← hσp₂]; exact (hmeet p₂).2.2⟩
    have hge2 : 2 ≤ (V.filter (fun x => x ∈ L.val)).card := by
      rw [← card_pair hp12]
      exact card_le_card hpair_sub
    have hle2 := hcapS L
    omega
  exact ⟨f, σ, hmeet, hoverlap, hfull⟩

end OMA.Erdos101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1.H1 :=
  OMA.Erdos101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1_H1.h1_proof
