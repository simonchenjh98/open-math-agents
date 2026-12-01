import OMAStatements.S_oeis_a135470

/-!
Split the evenness and infinitude conjectures in OEIS A135470 into H1 and H2.
-/

namespace OMA.R_oeis_a135470_R1

def H1 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a135470.IsTerm n → Even n

def H2 : Prop :=
  {n : ℕ | OMA.S_oeis_a135470.IsTerm n}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135470.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a135470_R1
