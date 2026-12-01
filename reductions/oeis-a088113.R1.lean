import OMAStatements.S_oeis_a088113

-- Reduction oeis-a088113.R1: reduce finitude of palindromic terms to an explicit upper bound
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a088113_R1

def H1 : Prop :=
  (∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a088113.IsPalindrome10 (OMA.S_oeis_a088113.a n) → n ≤ B) →
    Set.Finite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a088113.IsPalindrome10 (OMA.S_oeis_a088113.a n)}

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a088113.IsPalindrome10 (OMA.S_oeis_a088113.a n) → n ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088113.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a088113_R1
