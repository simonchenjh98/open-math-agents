import OMAStatements.S_oeis_a205616

/-!
Split the non-Ramanujan prime Goldbach exception set equality in OEIS A205616 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a205616_R1

def H1 : Prop :=
  {m : ℕ | 0 < m ∧ Even m ∧
      ¬ ∃ p q : ℕ, OMA.S_oeis_a205616.IsNonRamanujanPrime p ∧
        OMA.S_oeis_a205616.IsNonRamanujanPrime q ∧ p + q = m} ⊆
    ({2, 4, 52, 70, 100, 124, 130, 148, 208, 232, 238, 292, 352, 418, 628} : Set ℕ)

def H2 : Prop :=
  ({2, 4, 52, 70, 100, 124, 130, 148, 208, 232, 238, 292, 352, 418, 628} : Set ℕ) ⊆
    {m : ℕ | 0 < m ∧ Even m ∧
      ¬ ∃ p q : ℕ, OMA.S_oeis_a205616.IsNonRamanujanPrime p ∧
        OMA.S_oeis_a205616.IsNonRamanujanPrime q ∧ p + q = m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205616.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a205616_R1
