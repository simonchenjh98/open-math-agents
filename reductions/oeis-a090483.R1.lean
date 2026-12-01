import OMAStatements.S_oeis_a090483

/-!
Split the divisor-count sum exception set equality in OEIS A090483 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a090483_R1

def H1 : Prop :=
  {n : ℕ | 1 ≤ n ∧ ¬ ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a090483.tau (p - 1) + OMA.S_oeis_a090483.tau (p + 1) = n} ⊆
    ({1, 2, 4, 6, 9, 15, 19} : Set ℕ)

def H2 : Prop :=
  ({1, 2, 4, 6, 9, 15, 19} : Set ℕ) ⊆
    {n : ℕ | 1 ≤ n ∧ ¬ ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a090483.tau (p - 1) + OMA.S_oeis_a090483.tau (p + 1) = n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090483.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a090483_R1
