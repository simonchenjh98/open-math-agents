import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1
import Mathlib

namespace OMA_TuzaDisjointTriangles

open SimpleGraph

theorem main_proof : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H1 := by
  classical
  intro V _ _ G k _ hPack hDisj
  let T : Finset (Finset V) := Finset.univ.filter (fun t : Finset V => G.IsNClique 3 t)
  have hT_mem : ∀ t : Finset V, t ∈ T ↔ G.IsNClique 3 t := by
    intro t
    simp [T]
  have hT_card : T.card ≤ k :=
    hPack T (fun t ht => (hT_mem t).mp ht)
      (fun t ht s hs hne => hDisj t s ((hT_mem t).mp ht) ((hT_mem s).mp hs) hne)
  have hex : ∀ x : {t : Finset V // t ∈ T}, ∃ u ∈ x.1, ∃ v ∈ x.1, u ≠ v := by
    intro x
    have hc : x.1.card = 3 := ((hT_mem x.1).mp x.2).card_eq
    exact Finset.one_lt_card.mp (by omega)
  let uOf : {t : Finset V // t ∈ T} → V := fun x => (hex x).choose
  let vOf : {t : Finset V // t ∈ T} → V := fun x => ((hex x).choose_spec.2).choose
  have huOf : ∀ x : {t : Finset V // t ∈ T}, uOf x ∈ x.1 := fun x => (hex x).choose_spec.1
  have hvOf : ∀ x : {t : Finset V // t ∈ T}, vOf x ∈ x.1 :=
    fun x => ((hex x).choose_spec.2).choose_spec.1
  have huvOf : ∀ x : {t : Finset V // t ∈ T}, uOf x ≠ vOf x :=
    fun x => ((hex x).choose_spec.2).choose_spec.2
  let eOf : {t : Finset V // t ∈ T} → Sym2 V := fun x => s(uOf x, vOf x)
  let S : Finset (Sym2 V) := T.attach.image eOf
  refine ⟨S, ?_, ?_⟩
  · have h1 : S.card ≤ T.attach.card := Finset.card_image_le
    rw [Finset.card_attach] at h1
    omega
  · intro t ht
    have htG : G.IsNClique 3 t := ht.mono (SimpleGraph.deleteEdges_le (G := G) (S : Set (Sym2 V)))
    have htT : t ∈ T := (hT_mem t).mpr htG
    let x : {t : Finset V // t ∈ T} := ⟨t, htT⟩
    have hu : uOf x ∈ (t : Set V) := Finset.mem_coe.mpr (huOf x)
    have hv : vOf x ∈ (t : Set V) := Finset.mem_coe.mpr (hvOf x)
    have hadj : (G.deleteEdges (S : Set (Sym2 V))).Adj (uOf x) (vOf x) :=
      ht.isClique hu hv (huvOf x)
    have hnotmem : s(uOf x, vOf x) ∉ (S : Set (Sym2 V)) :=
      (SimpleGraph.deleteEdges_adj.mp hadj).2
    have hmem : eOf x ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_attach T x, rfl⟩
    exact hnotmem (Finset.mem_coe.mpr hmem)

end OMA_TuzaDisjointTriangles

theorem OMA.solution : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H1 :=
  OMA_TuzaDisjointTriangles.main_proof
