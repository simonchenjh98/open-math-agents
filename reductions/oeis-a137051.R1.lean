import OMAStatements.S_oeis_a137051

/-!
Split the square-term set equality in OEIS A137051 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a137051_R1

def H1 : Prop :=
  {k : ℕ | OMA.S_oeis_a137051.IsTerm k ∧ IsSquare k} ⊆ {1, 9, 441}

def H2 : Prop :=
  {1, 9, 441} ⊆ {k : ℕ | OMA.S_oeis_a137051.IsTerm k ∧ IsSquare k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137051.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a137051_R1
