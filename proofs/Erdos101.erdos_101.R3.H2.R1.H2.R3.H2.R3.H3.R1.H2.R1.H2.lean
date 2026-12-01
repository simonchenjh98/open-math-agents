import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma line_eq_of_mem_mem {p q x y : ℝ²} (hx : x ∈ line[ℝ, p, q])
    (hy : y ∈ line[ℝ, p, q]) (hxy : x ≠ y) : line[ℝ, x, y] = line[ℝ, p, q] := by
  have hle1 : line[ℝ, x, y] ≤ line[ℝ, p, q] := by
    apply affineSpan_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  have hrs : r ≠ s := by
    intro heq
    apply hxy
    rw [← hr, ← hs, heq]
  have hrsub : r - s ≠ 0 := sub_ne_zero.mpr hrs
  have hxp : x = r • (q - p) + p := by
    simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using hr.symm
  have hyp : y = s • (q - p) + p := by
    simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using hs.symm
  have hyx : y - x = (s - r) • (q - p) := by
    rw [hxp, hyp, sub_smul]
    abel
  have hp_mem : p ∈ line[ℝ, x, y] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨r / (r - s), ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hyx, smul_smul, hxp, ← add_assoc, ← add_smul]
    have hcoeff : r / (r - s) * (s - r) + r = 0 := by
      field_simp [hrsub]
      ring
    rw [hcoeff, zero_smul, zero_add]
  have hq_mem : q ∈ line[ℝ, x, y] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(r - 1) / (r - s), ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hyx, smul_smul, hxp, ← add_assoc, ← add_smul]
    have hcoeff : (r - 1) / (r - s) * (s - r) + r = 1 := by
      field_simp [hrsub]
      ring
    rw [hcoeff, one_smul, sub_add_cancel]
  have hle2 : line[ℝ, p, q] ≤ line[ℝ, x, y] := by
    apply affineSpan_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hp_mem
    · exact hq_mem
  exact le_antisymm hle1 hle2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1.H2 := by
  intro V X Y G hdisj hG
  have hpair : ∀ L ∈ G, ∃ z ∈ (X ×ˢ Y).filter (fun z => line[ℝ, z.1, z.2] ∈ G), line[ℝ, z.1, z.2] = L := by
    intro L hL
    obtain ⟨hrich, ⟨x, hxX, hxL⟩, ⟨y, hyY, hyL⟩⟩ := hG L hL
    obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hrich
    have hxy : x ≠ y := by
      intro h
      subst h
      exact Finset.disjoint_left.mp hdisj hxX hyY
    have hline : line[ℝ, x, y] = line[ℝ, p, q] := line_eq_of_mem_mem hxL hyL hxy
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, ?_⟩, hline⟩
    rw [hline]
    exact hL
  let φ : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if hL : L ∈ G then Classical.choose (hpair L hL) else (0, 0)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro L hL
    have hL' : L ∈ G := hL
    simp only [φ, dif_pos hL']
    exact (Classical.choose_spec (hpair L hL')).1
  · intro L₁ hL₁ L₂ hL₂ heq
    have h1 : L₁ ∈ G := hL₁
    have h2 : L₂ ∈ G := hL₂
    simp only [φ, dif_pos h1, dif_pos h2] at heq
    have hs1 := (Classical.choose_spec (hpair L₁ h1)).2
    have hs2 := (Classical.choose_spec (hpair L₂ h2)).2
    rw [← hs1, heq, hs2]
