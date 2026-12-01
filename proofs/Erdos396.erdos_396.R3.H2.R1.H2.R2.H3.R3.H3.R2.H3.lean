import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H3 := by
  intro k n p m hp hkn hkp hbound
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hdvd₀⟩ := hex
    have huniq : ∀ i ∈ Finset.range (k + 1), i ≠ i₀ → padicValNat p (n - i) = 0 := by
      intro i hi hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdvd
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
      obtain ⟨a, ha⟩ := hdvd
      obtain ⟨b, hb⟩ := hdvd₀
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hd : p ∣ i₀ - i := ⟨a - b, by rw [Nat.mul_sub_left_distrib]; omega⟩
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      · have hd : p ∣ i - i₀ := ⟨b - a, by rw [Nat.mul_sub_left_distrib]; omega⟩
        have hle := Nat.le_of_dvd (by omega) hd
        omega
    rw [Finset.sum_eq_single i₀ huniq (fun h => absurd hi₀ h)]
    exact hbound i₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)) hdvd₀
  · have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply padicValNat.eq_zero_of_not_dvd
      intro hdvd
      exact hex ⟨i, hi, hdvd⟩
    omega
