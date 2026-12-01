import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro N A hlt
  let S : Finset (ℕ × ℕ) :=
    (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  let F : Fin 12 → Finset (ℕ × ℕ) := fun r =>
    (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r.val)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 12))) F := by
    intro r₁ _ r₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2.2.2
    have h2 := (Finset.mem_filter.mp hp₂).2.2.2
    exact hne (Fin.ext (h1.symm.trans h2))
  have hbiU : (Finset.univ : Finset (Fin 12)).biUnion F = S := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, S, Finset.mem_filter]
    constructor
    · rintro ⟨_, hp, h1, h2, _⟩; exact ⟨hp, h1, h2⟩
    · rintro ⟨hp, h1, h2⟩; exact ⟨⟨p.2 % 12, Nat.mod_lt _ (by norm_num)⟩, hp, h1, h2, rfl⟩
  have hsum : ∑ r : Fin 12, (F r).card = S.card := by
    rw [← Finset.card_biUnion hdisj, hbiU]
  by_contra! hle
  have hbound : ∑ r : Fin 12, 12 * (F r).card ≤ ∑ _r : Fin 12, N :=
    Finset.sum_le_sum (fun r _ => hle r)
  rw [← Finset.mul_sum, hsum] at hbound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hbound
  omega
