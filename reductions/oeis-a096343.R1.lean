import OMAStatements.S_oeis_a096343

-- Reduction oeis-a096343.R1: reduce infinitude of consecutive equal terms to unbounded witnesses
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a096343_R1

def H1 : Prop :=
  (∀ B : ℕ, ∃ n : ℕ, B < n ∧ OMA.S_oeis_a096343.a n = OMA.S_oeis_a096343.a (n + 1)) →
    {n : ℕ | 0 < n ∧ OMA.S_oeis_a096343.a n = OMA.S_oeis_a096343.a (n + 1)}.Infinite

def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B < n ∧ OMA.S_oeis_a096343.a n = OMA.S_oeis_a096343.a (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096343.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a096343_R1
