import OMAReductions.R_Erdos951_erdos_951_R1_H2_R1
import Mathlib

-- Step Erdos951.erdos_951.R1.H2.R1.H1: hypothesis H1 of reduction Erdos951.erdos_951.R1.H2.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R1_H2_R1.H1 := by
  intro h a ha
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h a ha)
  rw [Filter.eventually_atTop]
  refine ⟨(N₀ : ℝ), fun x hx => ?_⟩
  have hN_ge : N₀ ≤ ⌊x⌋₊ := Nat.le_floor hx
  obtain ⟨f, hmem, hinj⟩ := hN₀ ⌊x⌋₊ hN_ge
  have hsub : {i : ℕ | a i ≤ x} ⊆ {i : ℕ | a i < (⌊x⌋₊ : ℝ) + 1} := by
    intro i hi
    exact lt_of_le_of_lt hi (Nat.lt_floor_add_one x)
  have hmaps : ∀ i ∈ {i : ℕ | a i ≤ x}, f i ∈ ((Nat.primesLE ⌊x⌋₊ : Finset ℕ) : Set ℕ) := by
    intro i hi
    exact Finset.mem_coe.mpr (hmem i (hsub hi))
  have hinj' : Set.InjOn f {i : ℕ | a i ≤ x} := hinj.mono hsub
  have hle : {i : ℕ | a i ≤ x}.ncard ≤ ((Nat.primesLE ⌊x⌋₊ : Finset ℕ) : Set ℕ).ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hinj' (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting] at hle
  exact hle
