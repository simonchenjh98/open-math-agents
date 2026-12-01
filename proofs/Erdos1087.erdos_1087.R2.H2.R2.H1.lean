import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2

open Finset Erdos1087
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H1 := by
  intro X _ S hSc hdeg
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hSc
  have hxS : x ∈ ({x, y, z} : Finset X) := by simp
  have hyS : y ∈ ({x, y, z} : Finset X) := by simp
  have hzS : z ∈ ({x, y, z} : Finset X) := by simp
  by_cases h1 : dist x y = dist x z
  · exact ⟨x, hxS, y, hyS, z, hzS, hxy, hxz, hyz, h1⟩
  by_cases h2 : dist x y = dist y z
  · exact ⟨y, hyS, x, hxS, z, hzS, hxy.symm, hyz, hxz, by rw [dist_comm y x, h2]⟩
  by_cases h3 : dist x z = dist y z
  · exact ⟨z, hzS, x, hxS, y, hyS, hxz.symm, hyz.symm, hxy, by rw [dist_comm z x, dist_comm z y, h3]⟩
  exfalso
  have hsub : ({dist x y, dist x z, dist y z} : Finset ℝ) ⊆ distanceSet ({x, y, z} : Finset X) := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    unfold distanceSet
    rw [mem_image]
    rcases hr with rfl | rfl | rfl
    · exact ⟨(x, y), mem_offDiag.mpr ⟨hxS, hyS, hxy⟩, rfl⟩
    · exact ⟨(x, z), mem_offDiag.mpr ⟨hxS, hzS, hxz⟩, rfl⟩
    · exact ⟨(y, z), mem_offDiag.mpr ⟨hyS, hzS, hyz⟩, rfl⟩
  have h3card : ({dist x y, dist x z, dist y z} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨dist x y, dist x z, dist y z, h1, h2, h3, rfl⟩
  have hle : 3 ≤ distinctDistances ({x, y, z} : Finset X) := by
    unfold distinctDistances
    rw [← h3card]
    exact Finset.card_le_card hsub
  rw [hSc] at hdeg
  have hch : Nat.choose 3 2 = 3 := by decide
  omega
