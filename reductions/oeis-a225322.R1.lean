import OMAStatements.S_oeis_a225322

-- Reduction oeis-a225322.R1: reduce infinitude of lucky prime powers to lucky prime squares
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a225322_R1

def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ p ^ 2 ∈ OMA.S_oeis_a225322.luckyUpTo (p ^ 2)} →
    Set.Infinite
      {n : ℕ | n ∈ OMA.S_oeis_a225322.luckyUpTo n ∧ (n = 1 ∨ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ n = p ^ e)}

def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ p ^ 2 ∈ OMA.S_oeis_a225322.luckyUpTo (p ^ 2)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225322.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a225322_R1
