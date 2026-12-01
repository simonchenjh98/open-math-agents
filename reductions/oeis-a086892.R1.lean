import OMAStatements.S_oeis_a086892

-- Reduction oeis-a086892.R1: reduce Ailon-Rudnick conjecture on G_m^2 to prime exponents
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a086892_R1

def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ Nat.gcd (2 ^ p - 1) (3 ^ p - 1) = 1} →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1}

def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ Nat.gcd (2 ^ p - 1) (3 ^ p - 1) = 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086892.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a086892_R1
