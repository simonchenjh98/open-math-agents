import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R1.H2.R1.H2.R1.H1`

Iterative peeling of low-degree points by strong induction on `U.card`: if some point
`p ∈ U` lies on fewer than `d` four-point lines of `U`, deleting `p` removes fewer than
`d` four-point lines while decreasing `d * U.card` by `d`, preserving the strict inequality
`d * (U.erase p).card < (linesWithPointsFor 4 (U.erase p)).ncard`.
-/

namespace Erdos101PeelH1Proof

open EuclideanGeometry
open scoped Classical

private lemma linesWithPointsFor_finite (U : Finset ℝ²) :
    (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  apply Set.Finite.subset
    (Finset.finite_toSet (U.offDiag.image fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}))
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)

private lemma linesWithPointsFor_empty :
    linesWithPointsFor 4 ((∅ : Finset ℝ²) : Set ℝ²) = ∅ := by
  ext L
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨p, hp, _⟩, _⟩
  simp at hp

private lemma linesWithPointsFor_erase_subset (U : Finset ℝ²) (p : ℝ²) :
    linesWithPointsFor 4 (U : Set ℝ²) \ {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L} ⊆
      linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²) := by
  intro L hL
  rcases hL with ⟨hLU, hnotP⟩
  have hpL : p ∉ L := fun hp => hnotP ⟨hLU, hp⟩
  rcases hLU with ⟨⟨a, ha, b, hb, hab, hLeq⟩, hcard⟩
  have haL : a ∈ L := hLeq ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := by
    rw [← hLeq, Set.pair_comm]
    exact left_mem_affineSpan_pair ℝ b a
  have hap : a ≠ p := fun h => hpL (h ▸ haL)
  have hbp : b ≠ p := fun h => hpL (h ▸ hbL)
  have ha' : a ∈ ((U.erase p : Finset ℝ²) : Set ℝ²) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, Finset.mem_coe.mp ha⟩)
  have hb' : b ∈ ((U.erase p : Finset ℝ²) : Set ℝ²) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, Finset.mem_coe.mp hb⟩)
  have hinter :
      (L : Set ℝ²) ∩ ((U.erase p : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨hxL, _, hxU⟩
      exact ⟨hxL, hxU⟩
    · rintro ⟨hxL, hxU⟩
      exact ⟨hxL, fun hxp => hpL (hxp ▸ hxL), hxU⟩
  refine ⟨⟨a, ha', b, hb', hab, hLeq⟩, ?_⟩
  rw [hinter]
  exact hcard

private lemma peel_aux (d : ℕ) :
    ∀ (n : ℕ) (U : Finset ℝ²), U.card = n →
      d * U.card < (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
      ∃ V ⊆ U, V.Nonempty ∧ ∀ p ∈ V,
        d ≤ ({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}).ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn hrich
    by_cases hall : ∀ p ∈ U, d ≤ ({L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).ncard
    · rcases U.eq_empty_or_nonempty with rfl | hUne
      · rw [linesWithPointsFor_empty] at hrich
        simp at hrich
      · exact ⟨U, Finset.Subset.refl U, hUne, hall⟩
    · push_neg at hall
      obtain ⟨p, hpU, hp_lt⟩ := hall
      let U' : Finset ℝ² := U.erase p
      have hpos : 0 < U.card := Finset.card_pos.mpr ⟨p, hpU⟩
      have hcard_erase : U'.card = U.card - 1 := Finset.card_erase_of_mem hpU
      have hcard_lt : U'.card < n := by omega
      let S : Set (AffineSubspace ℝ ℝ²) := linesWithPointsFor 4 (U : Set ℝ²)
      let P : Set (AffineSubspace ℝ ℝ²) := {L ∈ S | p ∈ L}
      have hSfin : S.Finite := linesWithPointsFor_finite U
      have hsub : S ⊆ (S \ P) ∪ P := by
        intro L hL
        by_cases hLP : L ∈ P
        · exact Or.inr hLP
        · exact Or.inl ⟨hL, hLP⟩
      have hfin_union : ((S \ P) ∪ P).Finite :=
        (hSfin.subset Set.diff_subset).union (hSfin.subset fun _ h => h.1)
      have hle1 : S.ncard ≤ ((S \ P) ∪ P).ncard := Set.ncard_le_ncard hsub hfin_union
      have hle2 : ((S \ P) ∪ P).ncard ≤ (S \ P).ncard + P.ncard := Set.ncard_union_le (S \ P) P
      have hle3 : (S \ P).ncard ≤ (linesWithPointsFor 4 (U' : Set ℝ²)).ncard :=
        Set.ncard_le_ncard (linesWithPointsFor_erase_subset U p) (linesWithPointsFor_finite U')
      have hUeq : U.card = U'.card + 1 := by omega
      have hmul : d * U.card = d * U'.card + d := by
        rw [hUeq, mul_add, mul_one]
      have hrich' : d * U'.card < (linesWithPointsFor 4 (U' : Set ℝ²)).ncard := by
        have hS_le : S.ncard ≤ (linesWithPointsFor 4 (U' : Set ℝ²)).ncard + P.ncard := by omega
        have hrich_S : d * U.card < S.ncard := hrich
        have hP_lt : P.ncard < d := hp_lt
        omega
      obtain ⟨V, hVU', hVne, hVdeg⟩ := ih U'.card hcard_lt U' rfl hrich'
      exact ⟨V, hVU'.trans (Finset.erase_subset p U), hVne, hVdeg⟩

end Erdos101PeelH1Proof

open EuclideanGeometry Erdos101PeelH1Proof
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro U d hrich
  exact peel_aux d U.card U rfl hrich
