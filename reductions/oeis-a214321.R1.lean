import OMAStatements.S_oeis_a214321

/-!
Split the finite value-set equality in OEIS A214321 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a214321_R1

def H1 : Prop :=
  {v : ℕ | v ≤ 933 ∧ ∃ n : ℕ, OMA.S_oeis_a214321.a n = v} ⊆ OMA.S_oeis_a214321.known

def H2 : Prop :=
  OMA.S_oeis_a214321.known ⊆ {v : ℕ | v ≤ 933 ∧ ∃ n : ℕ, OMA.S_oeis_a214321.a n = v}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214321.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a214321_R1
