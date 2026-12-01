import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1

namespace OMA.Erdos101_R3_H1_Proof
open EuclideanGeometry Finset
open scoped Classical

private theorem main_H1 :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro T _hnc x _hx y _hy _hxy hL
  have hncard : ((line[ℝ, x, y] : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 := hL.2
  have hset : ((T.filter (fun p => p ∈ line[ℝ, x, y]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, x, y] : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, SetLike.mem_coe]
    exact and_comm
  rw [← Set.ncard_coe_finset (T.filter (fun p => p ∈ line[ℝ, x, y])), hset]
  exact hncard

end OMA.Erdos101_R3_H1_Proof

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1.H1 :=
  OMA.Erdos101_R3_H1_Proof.main_H1
