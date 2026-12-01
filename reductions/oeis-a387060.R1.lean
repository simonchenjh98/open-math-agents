import OMAStatements.S_oeis_a387060

/-!
Split the set equality in OEIS A387060 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a387060_R1

def H1 : Prop :=
  {k : ℕ | OMA.S_oeis_a387060.A387060 k} ∩ {k : ℕ | OMA.S_oeis_a387060.A385115 k} ⊆ {3}

def H2 : Prop :=
  {3} ⊆ {k : ℕ | OMA.S_oeis_a387060.A387060 k} ∩ {k : ℕ | OMA.S_oeis_a387060.A385115 k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387060.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a387060_R1
