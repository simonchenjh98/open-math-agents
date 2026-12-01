import OMAStatements.S_oeis_a116020

/-!
Split the semiprime product set equality in OEIS A116020 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a116020_R1

def H1 : Prop :=
  {m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ (OMA.S_oeis_a116020.p n).Prime ∧ (OMA.S_oeis_a116020.q n).Prime ∧
      m = OMA.S_oeis_a116020.p n * OMA.S_oeis_a116020.q n} ⊆ {123, 17243, 1772443}

def H2 : Prop :=
  {123, 17243, 1772443} ⊆
    {m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ (OMA.S_oeis_a116020.p n).Prime ∧ (OMA.S_oeis_a116020.q n).Prime ∧
      m = OMA.S_oeis_a116020.p n * OMA.S_oeis_a116020.q n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a116020.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a116020_R1
