import OMAStatements.S_oeis_a187467

-- Reduction oeis-a187467.R1: split first Riesel prime conjecture into covering at 42228 and minimality below
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a187467_R1

def H1 : Prop :=
  OMA.S_oeis_a187467.a 42228 = 0

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 42228 → OMA.S_oeis_a187467.a n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187467.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a187467_R1
