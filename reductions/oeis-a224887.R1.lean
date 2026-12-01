import OMAStatements.S_oeis_a224887

/-!
Split the Honaker trio characterization in OEIS A224887 into upper inclusion (H1) and membership check (H2).
-/

namespace OMA.R_oeis_a224887_R1

def H1 : Prop :=
  {p : ℕ | p.Prime ∧ p ∣ OMA.S_oeis_a224887.nextPrime p * OMA.S_oeis_a224887.nextPrime (OMA.S_oeis_a224887.nextPrime p) + 1} ⊆ {2, 3, 61}

def H2 : Prop :=
  {2, 3, 61} ⊆ {p : ℕ | p.Prime ∧ p ∣ OMA.S_oeis_a224887.nextPrime p * OMA.S_oeis_a224887.nextPrime (OMA.S_oeis_a224887.nextPrime p) + 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224887.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a224887_R1
