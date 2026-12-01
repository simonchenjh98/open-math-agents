import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1.H1 := by
  have haux : ∀ n : ℕ, ∀ F : Finset (ℕ × ℕ), F.card = n → (∀ e ∈ F, e.1 ≤ e.2) →
      ∃ D ⊆ F, ∃ T : Finset ℕ,
        (∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.2 < f.1 ∨ f.2 < e.1) ∧
        T.card ≤ D.card ∧ ∀ e ∈ F, ∃ t ∈ T, e.1 ≤ t ∧ t ≤ e.2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hcard hvalid
      rcases F.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, Finset.Subset.refl _, ∅, by simp, by simp, by simp⟩
      · obtain ⟨e₀, he₀F, he₀min⟩ := Finset.exists_min_image F Prod.snd hne
        let F' : Finset (ℕ × ℕ) := F.filter (fun e => e₀.2 < e.1)
        have he₀_notF' : e₀ ∉ F' := by
          intro hmem
          have hlt := (Finset.mem_filter.mp hmem).2
          have hle := hvalid e₀ he₀F
          omega
        have hF'_lt : F'.card < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ F, ?_⟩
          intro heq
          exact he₀_notF' (heq ▸ he₀F)
        have hvalid' : ∀ e ∈ F', e.1 ≤ e.2 := fun e he => hvalid e (Finset.filter_subset _ F he)
        obtain ⟨D', hD'sub, T', hD'disj, hTD', hT'hit⟩ := ih F'.card hF'_lt F' rfl hvalid'
        have he₀_notD' : e₀ ∉ D' := fun h => he₀_notF' (hD'sub h)
        refine ⟨insert e₀ D', Finset.insert_subset he₀F (Finset.Subset.trans hD'sub (Finset.filter_subset _ F)),
          insert e₀.2 T', ?_, ?_, ?_⟩
        · intro e he f hf hne_ef
          rcases Finset.mem_insert.mp he with rfl | heD' <;>
            rcases Finset.mem_insert.mp hf with rfl | hfD'
          · exact absurd rfl hne_ef
          · exact Or.inl (Finset.mem_filter.mp (hD'sub hfD')).2
          · exact Or.inr (Finset.mem_filter.mp (hD'sub heD')).2
          · exact hD'disj e heD' f hfD' hne_ef
        · have hTcard : (insert e₀.2 T').card ≤ T'.card + 1 := Finset.card_insert_le e₀.2 T'
          have hDcard : (insert e₀ D').card = D'.card + 1 := Finset.card_insert_of_notMem he₀_notD'
          omega
        · intro e heF
          by_cases hgt : e₀.2 < e.1
          · have heF' : e ∈ F' := Finset.mem_filter.mpr ⟨heF, hgt⟩
            obtain ⟨t, htT', h1, h2⟩ := hT'hit e heF'
            exact ⟨t, Finset.mem_insert_of_mem htT', h1, h2⟩
          · exact ⟨e₀.2, Finset.mem_insert_self _ _, by omega, he₀min e heF⟩
  intro F hvalid
  exact haux F.card F rfl hvalid
