import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3
import Mathlib

open EuclideanGeometry Finset
open scoped BigOperators Classical EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3.H3 := by
  intro η hη n S hSn T hTcard
  have hpeel : ∀ (m : ℕ) (T' : Finset (S × S × S)) (D1 D2 D3 : Finset S),
      T'.card = m →
      T' ⊆ T →
      (∀ t ∈ T', t.1 ∉ D1 ∧ t.2.1 ∉ D2 ∧ t.2.2 ∉ D3) →
      ((T \ T').card : ℝ) ≤ ((D1.card + D2.card + D3.card : ℕ) : ℝ) * ((η / 6) * (n : ℝ)) →
      ∃ T'' ⊆ T, (η / 2) * (n : ℝ) ^ 2 ≤ (T''.card : ℝ) ∧
        ∀ t ∈ T'',
          (η / 6) * (n : ℝ) ≤ ((T''.filter (fun u => u.1 = t.1)).card : ℝ) ∧
          (η / 6) * (n : ℝ) ≤ ((T''.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
          (η / 6) * (n : ℝ) ≤ ((T''.filter (fun u => u.2.2 = t.2.2)).card : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro T' D1 D2 D3 hcard hsub havoid hloss
      by_cases hgood : ∀ t ∈ T',
          (η / 6) * (n : ℝ) ≤ ((T'.filter (fun u => u.1 = t.1)).card : ℝ) ∧
          (η / 6) * (n : ℝ) ≤ ((T'.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
          (η / 6) * (n : ℝ) ≤ ((T'.filter (fun u => u.2.2 = t.2.2)).card : ℝ)
      · refine ⟨T', hsub, ?_, hgood⟩
        have hD1 : D1.card ≤ n := by
          have h := Finset.card_le_univ D1
          simp only [Fintype.card_coe] at h
          exact le_trans h hSn
        have hD2 : D2.card ≤ n := by
          have h := Finset.card_le_univ D2
          simp only [Fintype.card_coe] at h
          exact le_trans h hSn
        have hD3 : D3.card ≤ n := by
          have h := Finset.card_le_univ D3
          simp only [Fintype.card_coe] at h
          exact le_trans h hSn
        have hDsum : ((D1.card + D2.card + D3.card : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
          have h : D1.card + D2.card + D3.card ≤ 3 * n := by omega
          exact_mod_cast h
        have hloss_le : ((T \ T').card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
          calc ((T \ T').card : ℝ)
              ≤ ((D1.card + D2.card + D3.card : ℕ) : ℝ) * ((η / 6) * (n : ℝ)) := hloss
            _ ≤ (3 * (n : ℝ)) * ((η / 6) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hDsum (by positivity)
            _ = (η / 2) * (n : ℝ) ^ 2 := by ring
        have hadd : (T \ T').card + T'.card = T.card := Finset.card_sdiff_add_card_eq_card hsub
        have haddR : ((T \ T').card : ℝ) + (T'.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hadd
        have hhalf : η * (n : ℝ) ^ 2 = 2 * ((η / 2) * (n : ℝ) ^ 2) := by ring
        linarith
      · have hex : ∃ t ∈ T',
            ((T'.filter (fun u => u.1 = t.1)).card : ℝ) < (η / 6) * (n : ℝ) ∨
            ((T'.filter (fun u => u.2.1 = t.2.1)).card : ℝ) < (η / 6) * (n : ℝ) ∨
            ((T'.filter (fun u => u.2.2 = t.2.2)).card : ℝ) < (η / 6) * (n : ℝ) := by
          by_contra hall
          apply hgood
          intro t ht
          refine ⟨by by_contra h; exact hall ⟨t, ht, Or.inl (lt_of_not_ge h)⟩,
            by by_contra h; exact hall ⟨t, ht, Or.inr (Or.inl (lt_of_not_ge h))⟩,
            by by_contra h; exact hall ⟨t, ht, Or.inr (Or.inr (lt_of_not_ge h))⟩⟩
        obtain ⟨t, htT', h1 | h2 | h3⟩ := hex
        · let R := T'.filter (fun u => u.1 = t.1)
          let T1 := T'.filter (fun u => u.1 ≠ t.1)
          have hsplit := Finset.card_filter_add_card_filter_not T' (fun u => u.1 = t.1)
          have htR : t ∈ R := Finset.mem_filter.mpr ⟨htT', rfl⟩
          have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨t, htR⟩
          have hT1_lt : T1.card < m := by
            have hT1_eq : T1 = T'.filter (fun u => ¬ (u.1 = t.1)) := rfl
            rw [← hT1_eq] at hsplit
            omega
          have hT1_sub : T1 ⊆ T := Finset.Subset.trans (Finset.filter_subset _ T') hsub
          have hsdiff_eq : T \ T1 = (T \ T') ∪ R := by
            ext u
            simp only [T1, R, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
            by_cases hu : u ∈ T'
            · constructor
              · rintro ⟨_, hnu⟩
                right
                refine ⟨hu, ?_⟩
                by_contra hne
                exact hnu ⟨hu, hne⟩
              · rintro (⟨_, hnu⟩ | ⟨_, heq⟩)
                · exact absurd hu hnu
                · exact ⟨hsub hu, fun h => h.2 heq⟩
            · constructor
              · rintro ⟨huT, _⟩; exact Or.inl ⟨huT, hu⟩
              · rintro (⟨huT, _⟩ | ⟨hu', _⟩)
                · exact ⟨huT, fun h => hu h.1⟩
                · exact absurd hu' hu
          have hdisj_R : Disjoint (T \ T') R := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_filter.mp hu2).1
          have hcard_sdiff : (T \ T1).card = (T \ T').card + R.card := by
            rw [hsdiff_eq, Finset.card_union_of_disjoint hdisj_R]
          have hD1_card : (insert t.1 D1).card = D1.card + 1 :=
            Finset.card_insert_of_notMem (havoid t htT').1
          have hloss1 : ((T \ T1).card : ℝ) ≤
              (((insert t.1 D1).card + D2.card + D3.card : ℕ) : ℝ) * ((η / 6) * (n : ℝ)) := by
            have h1R : ((T \ T1).card : ℝ) = ((T \ T').card : ℝ) + (R.card : ℝ) := by
              exact_mod_cast hcard_sdiff
            have h2R : (((insert t.1 D1).card + D2.card + D3.card : ℕ) : ℝ) =
                ((D1.card + D2.card + D3.card : ℕ) : ℝ) + 1 := by
              rw [hD1_card]
              push_cast
              ring
            rw [h1R, h2R, add_mul, one_mul]
            linarith
          refine ih T1.card hT1_lt T1 (insert t.1 D1) D2 D3 rfl hT1_sub ?_ hloss1
          intro u hu
          have huT' := (Finset.mem_filter.mp hu).1
          have hune := (Finset.mem_filter.mp hu).2
          refine ⟨?_, (havoid u huT').2.1, (havoid u huT').2.2⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hmemD1
          · exact hune heq
          · exact (havoid u huT').1 hmemD1
        · let R := T'.filter (fun u => u.2.1 = t.2.1)
          let T1 := T'.filter (fun u => u.2.1 ≠ t.2.1)
          have hsplit := Finset.card_filter_add_card_filter_not T' (fun u => u.2.1 = t.2.1)
          have htR : t ∈ R := Finset.mem_filter.mpr ⟨htT', rfl⟩
          have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨t, htR⟩
          have hT1_lt : T1.card < m := by
            have hT1_eq : T1 = T'.filter (fun u => ¬ (u.2.1 = t.2.1)) := rfl
            rw [← hT1_eq] at hsplit
            omega
          have hT1_sub : T1 ⊆ T := Finset.Subset.trans (Finset.filter_subset _ T') hsub
          have hsdiff_eq : T \ T1 = (T \ T') ∪ R := by
            ext u
            simp only [T1, R, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
            by_cases hu : u ∈ T'
            · constructor
              · rintro ⟨_, hnu⟩
                right
                refine ⟨hu, ?_⟩
                by_contra hne
                exact hnu ⟨hu, hne⟩
              · rintro (⟨_, hnu⟩ | ⟨_, heq⟩)
                · exact absurd hu hnu
                · exact ⟨hsub hu, fun h => h.2 heq⟩
            · constructor
              · rintro ⟨huT, _⟩; exact Or.inl ⟨huT, hu⟩
              · rintro (⟨huT, _⟩ | ⟨hu', _⟩)
                · exact ⟨huT, fun h => hu h.1⟩
                · exact absurd hu' hu
          have hdisj_R : Disjoint (T \ T') R := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_filter.mp hu2).1
          have hcard_sdiff : (T \ T1).card = (T \ T').card + R.card := by
            rw [hsdiff_eq, Finset.card_union_of_disjoint hdisj_R]
          have hD2_card : (insert t.2.1 D2).card = D2.card + 1 :=
            Finset.card_insert_of_notMem (havoid t htT').2.1
          have hloss1 : ((T \ T1).card : ℝ) ≤
              ((D1.card + (insert t.2.1 D2).card + D3.card : ℕ) : ℝ) * ((η / 6) * (n : ℝ)) := by
            have h1R : ((T \ T1).card : ℝ) = ((T \ T').card : ℝ) + (R.card : ℝ) := by
              exact_mod_cast hcard_sdiff
            have h2R : ((D1.card + (insert t.2.1 D2).card + D3.card : ℕ) : ℝ) =
                ((D1.card + D2.card + D3.card : ℕ) : ℝ) + 1 := by
              rw [hD2_card]
              push_cast
              ring
            rw [h1R, h2R, add_mul, one_mul]
            linarith
          refine ih T1.card hT1_lt T1 D1 (insert t.2.1 D2) D3 rfl hT1_sub ?_ hloss1
          intro u hu
          have huT' := (Finset.mem_filter.mp hu).1
          have hune := (Finset.mem_filter.mp hu).2
          refine ⟨(havoid u huT').1, ?_, (havoid u huT').2.2⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hmemD2
          · exact hune heq
          · exact (havoid u huT').2.1 hmemD2
        · let R := T'.filter (fun u => u.2.2 = t.2.2)
          let T1 := T'.filter (fun u => u.2.2 ≠ t.2.2)
          have hsplit := Finset.card_filter_add_card_filter_not T' (fun u => u.2.2 = t.2.2)
          have htR : t ∈ R := Finset.mem_filter.mpr ⟨htT', rfl⟩
          have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨t, htR⟩
          have hT1_lt : T1.card < m := by
            have hT1_eq : T1 = T'.filter (fun u => ¬ (u.2.2 = t.2.2)) := rfl
            rw [← hT1_eq] at hsplit
            omega
          have hT1_sub : T1 ⊆ T := Finset.Subset.trans (Finset.filter_subset _ T') hsub
          have hsdiff_eq : T \ T1 = (T \ T') ∪ R := by
            ext u
            simp only [T1, R, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
            by_cases hu : u ∈ T'
            · constructor
              · rintro ⟨_, hnu⟩
                right
                refine ⟨hu, ?_⟩
                by_contra hne
                exact hnu ⟨hu, hne⟩
              · rintro (⟨_, hnu⟩ | ⟨_, heq⟩)
                · exact absurd hu hnu
                · exact ⟨hsub hu, fun h => h.2 heq⟩
            · constructor
              · rintro ⟨huT, _⟩; exact Or.inl ⟨huT, hu⟩
              · rintro (⟨huT, _⟩ | ⟨hu', _⟩)
                · exact ⟨huT, fun h => hu h.1⟩
                · exact absurd hu' hu
          have hdisj_R : Disjoint (T \ T') R := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_filter.mp hu2).1
          have hcard_sdiff : (T \ T1).card = (T \ T').card + R.card := by
            rw [hsdiff_eq, Finset.card_union_of_disjoint hdisj_R]
          have hD3_card : (insert t.2.2 D3).card = D3.card + 1 :=
            Finset.card_insert_of_notMem (havoid t htT').2.2
          have hloss1 : ((T \ T1).card : ℝ) ≤
              ((D1.card + D2.card + (insert t.2.2 D3).card : ℕ) : ℝ) * ((η / 6) * (n : ℝ)) := by
            have h1R : ((T \ T1).card : ℝ) = ((T \ T').card : ℝ) + (R.card : ℝ) := by
              exact_mod_cast hcard_sdiff
            have h2R : ((D1.card + D2.card + (insert t.2.2 D3).card : ℕ) : ℝ) =
                ((D1.card + D2.card + D3.card : ℕ) : ℝ) + 1 := by
              rw [hD3_card]
              push_cast
              ring
            rw [h1R, h2R, add_mul, one_mul]
            linarith
          refine ih T1.card hT1_lt T1 D1 D2 (insert t.2.2 D3) rfl hT1_sub ?_ hloss1
          intro u hu
          have huT' := (Finset.mem_filter.mp hu).1
          have hune := (Finset.mem_filter.mp hu).2
          refine ⟨(havoid u huT').1, (havoid u huT').2.1, ?_⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hmemD3
          · exact hune heq
          · exact (havoid u huT').2.2 hmemD3
  exact hpeel T.card T ∅ ∅ ∅ rfl (Finset.Subset.refl T) (by simp) (by simp)
