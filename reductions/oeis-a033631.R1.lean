import OMAStatements.S_oeis_a033631

-- Reduction oeis-a033631.R1: reduce infinitude of safe primes to Sophie Germain primes
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a033631_R1

def H1 : Prop :=
  {q : ℕ | Nat.Prime q ∧ Nat.Prime (2 * q + 1)}.Infinite →
    {p : ℕ | Nat.Prime p ∧ Nat.Prime ((p - 1) / 2)}.Infinite

def H2 : Prop :=
  {q : ℕ | Nat.Prime q ∧ Nat.Prime (2 * q + 1)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033631.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a033631_R1
