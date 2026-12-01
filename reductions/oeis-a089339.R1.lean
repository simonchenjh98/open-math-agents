import OMAStatements.S_oeis_a089339

-- Reduction oeis-a089339.R1: reduce finitude of zeros in A089339 to an explicit upper bound
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a089339_R1

def H1 : Prop :=
  (∃ B : ℕ, ∀ n : ℕ, 0 < n → OMA.S_oeis_a089339.a n = 0 → n ≤ B) →
    Set.Finite {n : ℕ | 0 < n ∧ OMA.S_oeis_a089339.a n = 0}

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n → OMA.S_oeis_a089339.a n = 0 → n ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089339.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a089339_R1
