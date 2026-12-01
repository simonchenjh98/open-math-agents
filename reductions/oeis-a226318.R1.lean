import OMAStatements.S_oeis_a226318

-- Reduction oeis-a226318.R1: reduce generalized de Polignac conjecture to unbounded index witnesses
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a226318_R1

def H1 : Prop :=
  (∀ (k : ℕ) (d : ℕ → ℕ), (∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < d j ∧ Even (d j)) →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ k →
          OMA.S_oeis_a226318.pr (n + 2 * j - 1) = OMA.S_oeis_a226318.pr (n + 2 * j - 2) + d j) →
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < d j ∧ Even (d j)) →
      Set.Infinite {n : ℕ | 0 < n ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ k →
          OMA.S_oeis_a226318.pr (n + 2 * j - 1) = OMA.S_oeis_a226318.pr (n + 2 * j - 2) + d j}

def H2 : Prop :=
  ∀ (k : ℕ) (d : ℕ → ℕ), (∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < d j ∧ Even (d j)) →
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k →
        OMA.S_oeis_a226318.pr (n + 2 * j - 1) = OMA.S_oeis_a226318.pr (n + 2 * j - 2) + d j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226318.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a226318_R1
