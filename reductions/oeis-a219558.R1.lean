import OMAStatements.S_oeis_a219558

/-!
Split general positivity and explicit table verification in OEIS A219558 into H1 and H2.
-/

namespace OMA.R_oeis_a219558_R1

def H1 : Prop :=
  ∀ m : ℤ, 0 < OMA.S_oeis_a219558.s m

def H2 : Prop :=
  ∀ e ∈ OMA.S_oeis_a219558.vals, OMA.S_oeis_a219558.s e.1 = e.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219558.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a219558_R1
