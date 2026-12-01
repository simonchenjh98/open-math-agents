import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1
import Mathlib

-- Step Erdos86.erdos_86.R1.H2.R1.H1: hypothesis H1 of reduction Erdos86.erdos_86.R1.H2.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hne hdisj
  let e : {x // x ∈ M} ≃ Fin M.card := Fintype.equivFinOfCardEq (Fintype.card_coe M)
  let u : Fin M.card → V := fun j => (e.symm j).1.1
  let v : Fin M.card → V := fun j => (e.symm j).1.2
  refine ⟨u, v, ?_, ?_⟩
  · rintro ⟨b₁, i⟩ ⟨b₂, j⟩ h
    have hij : i = j := by
      by_contra hne_ij
      have hpne : (e.symm i).1 ≠ (e.symm j).1 := by
        intro heq
        exact hne_ij (e.symm.injective (Subtype.ext heq))
      have hd := hdisj (e.symm i).1 (e.symm i).2 (e.symm j).1 (e.symm j).2 hpne
      have hx1 : (if b₁ then u i else v i) ∈ ({(e.symm i).1.1, (e.symm i).1.2} : Set V) := by
        cases b₁ <;> simp [u, v]
      have hx2 : (if b₁ then u i else v i) ∈ ({(e.symm j).1.1, (e.symm j).1.2} : Set V) := by
        rw [h]
        cases b₂ <;> simp [u, v]
      exact Set.disjoint_left.mp hd hx1 hx2
    subst hij
    have hneq : u i ≠ v i := hne (e.symm i).1 (e.symm i).2
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ite_false, ite_true] at h
      exact False.elim (hneq h.symm)
    · simp only [Bool.false_eq_true, ite_false, ite_true] at h
      exact False.elim (hneq h)
    · rfl
  · intro j
    exact (e.symm j).2
