import OMAStatements.S_oeis_a256558

-- Reduction oeis-a256558.R1: split Zhi-Wei Sun prime representation conjecture into m = 4 and general m > 4, m ≠ 12
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a256558_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k * (k + 1) / 4

def H2 : Prop :=
  ∀ m : ℕ, 4 < m → m ≠ 12 → ∀ n : ℕ, 1 < n →
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + (k ^ 2 - 1) / m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256558.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a256558_R1
