import OMAStatements.S_oeis_a088252

-- Reduction oeis-a088252.R1: reduce A088252 to unbounded witnesses for consecutive primes in AP
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a088252_R1

def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ B : ℕ, ∃ d : ℕ, B < d ∧ OMA.S_oeis_a088252.Good n d) →
    (∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, OMA.S_oeis_a088252.Good n d) ∧
      (∀ n : ℕ, 1 ≤ n → Set.Infinite {d : ℕ | OMA.S_oeis_a088252.Good n d})

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ B : ℕ, ∃ d : ℕ, B < d ∧ OMA.S_oeis_a088252.Good n d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088252.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a088252_R1
