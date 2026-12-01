import OMAReductions.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1
import Mathlib

open scoped Classical BigOperators Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1.H1 := by
  intro η hη P L hL4 hLcard
  have hpeel : ∀ (m : ℕ) (U A : Finset (ℝ × ℝ)),
      U.card = m → U ⊆ P → A ⊆ L →
      (∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      ((L \ A).card : ℝ) ≤ ((P \ U).card : ℝ) * ((η / 2) * (P.card : ℝ)) →
      ∃ U' A' : Finset (ℝ × ℝ),
        U' ⊆ P ∧ A' ⊆ L ∧
        (η / 2) * (P.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ∧
        (∀ l ∈ A', (U'.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
        (∀ p ∈ U', (η / 2) * (P.card : ℝ) ≤ ((A'.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro U A hUcard hUsub hAsub hA4 hloss
      by_cases hgood : ∀ p ∈ U, (η / 2) * (P.card : ℝ) ≤ ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)
      · refine ⟨U, A, hUsub, hAsub, ?_, hA4, hgood⟩
        have hPU : ((P \ U).card : ℝ) ≤ (P.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have hloss_le : ((L \ A).card : ℝ) ≤ (η / 2) * (P.card : ℝ) ^ 2 := by
          calc ((L \ A).card : ℝ)
              ≤ ((P \ U).card : ℝ) * ((η / 2) * (P.card : ℝ)) := hloss
            _ ≤ (P.card : ℝ) * ((η / 2) * (P.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hPU (by positivity)
            _ = (η / 2) * (P.card : ℝ) ^ 2 := by ring
        have hadd : (L \ A).card + A.card = L.card := Finset.card_sdiff_add_card_eq_card hAsub
        have haddR : ((L \ A).card : ℝ) + (A.card : ℝ) = (L.card : ℝ) := by exact_mod_cast hadd
        have hhalf : η * (P.card : ℝ) ^ 2 = 2 * ((η / 2) * (P.card : ℝ) ^ 2) := by ring
        linarith
      · have hex : ∃ p ∈ U, ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ) < (η / 2) * (P.card : ℝ) := by
          by_contra hall
          apply hgood
          intro p hp
          by_contra hlt
          exact hall ⟨p, hp, lt_of_not_ge hlt⟩
        obtain ⟨p, hpU, hpdeg⟩ := hex
        let U1 : Finset (ℝ × ℝ) := U.erase p
        let R : Finset (ℝ × ℝ) := A.filter (fun l => p.2 = l.1 * p.1 + l.2)
        let A1 : Finset (ℝ × ℝ) := A.filter (fun l => p.2 ≠ l.1 * p.1 + l.2)
        have hU1_lt : U1.card < m := by
          have hpos : 0 < U.card := Finset.card_pos.mpr ⟨p, hpU⟩
          have her := Finset.card_erase_of_mem hpU
          omega
        have hU1_sub : U1 ⊆ P := Finset.Subset.trans (Finset.erase_subset p U) hUsub
        have hA1_sub : A1 ⊆ L := Finset.Subset.trans (Finset.filter_subset _ A) hAsub
        have hA1_4 : ∀ l ∈ A1, (U1.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4 := by
          intro l hl
          have hlA : l ∈ A := (Finset.mem_filter.mp hl).1
          have hlne : p.2 ≠ l.1 * p.1 + l.2 := (Finset.mem_filter.mp hl).2
          have hfilt_eq : U1.filter (fun q => q.2 = l.1 * q.1 + l.2) =
              U.filter (fun q => q.2 = l.1 * q.1 + l.2) := by
            ext q
            simp only [U1, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hqU⟩, hqeq⟩; exact ⟨hqU, hqeq⟩
            · rintro ⟨hqU, hqeq⟩
              refine ⟨⟨?_, hqU⟩, hqeq⟩
              intro hqp
              subst hqp
              exact hlne hqeq
          rw [hfilt_eq]
          exact hA4 l hlA
        have hPU1 : P \ U1 = insert p (P \ U) := by
          ext q
          simp only [U1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          by_cases hqp : q = p
          · subst hqp
            have hpP : p ∈ P := hUsub hpU
            simp [hpP]
          · simp [hqp]
        have hp_notPU : p ∉ P \ U := fun h => (Finset.mem_sdiff.mp h).2 hpU
        have hPU1_card : (P \ U1).card = (P \ U).card + 1 := by
          rw [hPU1, Finset.card_insert_of_notMem hp_notPU]
        have hLA1 : L \ A1 = (L \ A) ∪ R := by
          ext l
          simp only [A1, R, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
          by_cases hl : l ∈ A
          · constructor
            · rintro ⟨_, hnl⟩
              right
              refine ⟨hl, ?_⟩
              by_contra hne
              exact hnl ⟨hl, hne⟩
            · rintro (⟨_, hnl⟩ | ⟨_, heq⟩)
              · exact absurd hl hnl
              · exact ⟨hAsub hl, fun h => h.2 heq⟩
          · constructor
            · rintro ⟨hlL, _⟩; exact Or.inl ⟨hlL, hl⟩
            · rintro (⟨hlL, _⟩ | ⟨hlA, _⟩)
              · exact ⟨hlL, fun h => hl h.1⟩
              · exact absurd hlA hl
        have hdisj_R : Disjoint (L \ A) R := by
          rw [Finset.disjoint_left]
          intro l hl1 hl2
          exact (Finset.mem_sdiff.mp hl1).2 (Finset.mem_filter.mp hl2).1
        have hLA1_card : (L \ A1).card = (L \ A).card + R.card := by
          rw [hLA1, Finset.card_union_of_disjoint hdisj_R]
        have hloss1 : ((L \ A1).card : ℝ) ≤ ((P \ U1).card : ℝ) * ((η / 2) * (P.card : ℝ)) := by
          have h1R : ((L \ A1).card : ℝ) = ((L \ A).card : ℝ) + (R.card : ℝ) := by
            exact_mod_cast hLA1_card
          have h2R : ((P \ U1).card : ℝ) = ((P \ U).card : ℝ) + 1 := by
            exact_mod_cast hPU1_card
          rw [h1R, h2R, add_mul, one_mul]
          linarith
        exact ih U1.card hU1_lt U1 A1 rfl hU1_sub hA1_sub hA1_4 hloss1
  exact hpeel P.card P L rfl (Finset.Subset.refl P) (Finset.Subset.refl L) hL4 (by simp)
