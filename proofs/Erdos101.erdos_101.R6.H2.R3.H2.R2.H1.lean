import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R2
import Mathlib

namespace Erdos101R6H2R3H2R2H1

open EuclideanGeometry
open scoped Classical

private lemma greedy_matching :
    ∀ (n : ℕ) (B : Finset ℝ²) (f1 f2 : ℝ² → ℝ²),
      B.card = n →
      (∀ q : ℝ², (B.filter (fun b => f1 b = q)).card ≤ 3) →
      (∀ q : ℝ², (B.filter (fun b => f2 b = q)).card ≤ 3) →
      ∃ M : Finset ℝ², M ⊆ B ∧ B.card ≤ 5 * M.card ∧
        Set.InjOn f1 (M : Set ℝ²) ∧ Set.InjOn f2 (M : Set ℝ²) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B f1 f2 hcard hf1 hf2
    by_cases hemp : B = ∅
    · subst hemp
      refine ⟨∅, Finset.Subset.refl _, by simp, ?_, ?_⟩
      · intro x hx; simp at hx
      · intro x hx; simp at hx
    · obtain ⟨b0, hb0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let K1 : Finset ℝ² := B.filter (fun b => f1 b = f1 b0)
      let K2 : Finset ℝ² := B.filter (fun b => f2 b = f2 b0)
      let K : Finset ℝ² := K1 ∪ K2
      let B' : Finset ℝ² := B \ K
      have hb0_K1 : b0 ∈ K1 := Finset.mem_filter.mpr ⟨hb0, rfl⟩
      have hb0_K2 : b0 ∈ K2 := Finset.mem_filter.mpr ⟨hb0, rfl⟩
      have hb0_inter : b0 ∈ K1 ∩ K2 := Finset.mem_inter.mpr ⟨hb0_K1, hb0_K2⟩
      have hb0_K : b0 ∈ K := Finset.mem_union_left K2 hb0_K1
      have hK_sub : K ⊆ B :=
        Finset.union_subset (Finset.filter_subset _ B) (Finset.filter_subset _ B)
      have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨b0, hb0_K⟩
      have hK_le : K.card ≤ 5 := by
        have hunion := Finset.card_union_add_card_inter K1 K2
        have hinter : 1 ≤ (K1 ∩ K2).card := Finset.card_pos.mpr ⟨b0, hb0_inter⟩
        have h1 : K1.card ≤ 3 := hf1 (f1 b0)
        have h2 : K2.card ≤ 3 := hf2 (f2 b0)
        dsimp only [K]
        omega
      have hsplit : B'.card + K.card = B.card := Finset.card_sdiff_add_card_eq_card hK_sub
      have hlt : B'.card < n := by omega
      have hf1' : ∀ q : ℝ², (B'.filter (fun b => f1 b = q)).card ≤ 3 := fun q =>
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hf1 q)
      have hf2' : ∀ q : ℝ², (B'.filter (fun b => f2 b = q)).card ≤ 3 := fun q =>
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hf2 q)
      obtain ⟨M', hM'sub, hM'card, hM'inj1, hM'inj2⟩ := ih B'.card hlt B' f1 f2 rfl hf1' hf2'
      have hb0_not_B' : b0 ∉ B' := fun hm => (Finset.mem_sdiff.mp hm).2 hb0_K
      have hb0_not_M' : b0 ∉ M' := fun hm => hb0_not_B' (hM'sub hm)
      refine ⟨insert b0 M', ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hb0
        · exact Finset.sdiff_subset (hM'sub hx)
      · have hcardM : (insert b0 M').card = M'.card + 1 := by simp [hb0_not_M']
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exfalso
          have hyB' : y ∈ B' := hM'sub hy
          have hyB : y ∈ B := (Finset.mem_sdiff.mp hyB').1
          have hyK : y ∈ K := Finset.mem_union_left K2 (Finset.mem_filter.mpr ⟨hyB, hxy.symm⟩)
          exact (Finset.mem_sdiff.mp hyB').2 hyK
        · exfalso
          have hxB' : x ∈ B' := hM'sub hx
          have hxB : x ∈ B := (Finset.mem_sdiff.mp hxB').1
          have hxK : x ∈ K := Finset.mem_union_left K2 (Finset.mem_filter.mpr ⟨hxB, hxy⟩)
          exact (Finset.mem_sdiff.mp hxB').2 hxK
        · exact hM'inj1 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exfalso
          have hyB' : y ∈ B' := hM'sub hy
          have hyB : y ∈ B := (Finset.mem_sdiff.mp hyB').1
          have hyK : y ∈ K := Finset.mem_union_right K1 (Finset.mem_filter.mpr ⟨hyB, hxy.symm⟩)
          exact (Finset.mem_sdiff.mp hyB').2 hyK
        · exfalso
          have hxB' : x ∈ B' := hM'sub hx
          have hxB : x ∈ B := (Finset.mem_sdiff.mp hxB').1
          have hxK : x ∈ K := Finset.mem_union_right K1 (Finset.mem_filter.mpr ⟨hxB, hxy⟩)
          exact (Finset.mem_sdiff.mp hxB').2 hxK
        · exact hM'inj2 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy

private theorem main_H1 :
    OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2.H1 :=
  fun B f1 f2 hf1 hf2 => greedy_matching B.card B f1 f2 rfl hf1 hf2

end Erdos101R6H2R3H2R2H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2.H1 :=
  Erdos101R6H2R3H2R2H1.main_H1
