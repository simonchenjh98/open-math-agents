import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3
import Mathlib

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3.H3 := by
  intro δ hδ n S A hSn hsum hdeg hA
  dsimp only
  set d : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  set H : Finset ℝ² := S.filter (fun p => 2 * δ * (n : ℝ) ≤ (d p : ℝ))
  set L : Finset ℝ² := S.filter (fun p => ¬ (2 * δ * (n : ℝ) ≤ (d p : ℝ)))
  have hsplit : ∑ p ∈ H, (d p : ℝ) + ∑ p ∈ L, (d p : ℝ) = ∑ p ∈ S, (d p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not S (fun p => 2 * δ * (n : ℝ) ≤ (d p : ℝ)) (fun p => (d p : ℝ))
  have hsumR : ∑ p ∈ S, (d p : ℝ) = 4 * (A.card : ℝ) := by
    have hcast : ((∑ p ∈ S, d p : ℕ) : ℝ) = ((4 * A.card : ℕ) : ℝ) := by
      exact_mod_cast hsum
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hL_bound : ∑ p ∈ L, (d p : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have h1 : ∑ p ∈ L, (d p : ℝ) ≤ ∑ _p ∈ L, (2 * δ * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hnp : ¬ (2 * δ * (n : ℝ) ≤ (d p : ℝ)) := (Finset.mem_filter.mp hp).2
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hLcard : (L.card : ℝ) ≤ (n : ℝ) := by
      have hsub : L.card ≤ S.card := Finset.card_filter_le S _
      exact_mod_cast le_trans hsub hSn
    have hnonneg : 0 ≤ 2 * δ * (n : ℝ) := by positivity
    have h2 : (L.card : ℝ) * (2 * δ * (n : ℝ)) ≤ 2 * δ * (n : ℝ) ^ 2 := by
      calc (L.card : ℝ) * (2 * δ * (n : ℝ))
          ≤ (n : ℝ) * (2 * δ * (n : ℝ)) := mul_le_mul_of_nonneg_right hLcard hnonneg
        _ = 2 * δ * (n : ℝ) ^ 2 := by ring
    exact le_trans h1 h2
  have hH_sum : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, (d p : ℝ) := by
    have hmul2 : 2 * δ * (n : ℝ) ^ 2 = 2 * (δ * (n : ℝ) ^ 2) := by ring
    linarith
  have hH_upper : ∑ p ∈ H, (d p : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    have h1 : ∑ p ∈ H, (d p : ℝ) ≤ ∑ _p ∈ H, (n : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      exact_mod_cast le_trans (hdeg p hpS) hSn
    simpa only [Finset.sum_const, nsmul_eq_mul] using h1
  have hH_card : 2 * δ * (n : ℝ) ≤ (H.card : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hmul : 2 * δ * (n : ℝ) * (n : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
        calc 2 * δ * (n : ℝ) * (n : ℝ) = 2 * δ * (n : ℝ) ^ 2 := by ring
          _ ≤ ∑ p ∈ H, (d p : ℝ) := hH_sum
          _ ≤ (H.card : ℝ) * (n : ℝ) := hH_upper
      exact le_of_mul_le_mul_right hmul hnR
  exact ⟨hH_card, hH_sum⟩
