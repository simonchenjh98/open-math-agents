import OMAStatements.S_oeis_a191458

-- Reduction oeis-a191458.R1: reduce infinitude of Euler-type prime generators to unbounded prime witnesses
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a191458_R1

def H1 : Prop :=
  (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : ℕ, 1 ≤ x → x ≤ 11 → (x ^ 2 + x + p).Prime) →
    {p : ℕ | p.Prime ∧ ∀ x : ℕ, 1 ≤ x → x ≤ 11 → (x ^ 2 + x + p).Prime}.Infinite

def H2 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : ℕ, 1 ≤ x → x ≤ 11 → (x ^ 2 + x + p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191458.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a191458_R1
