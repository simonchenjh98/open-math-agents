import OMAStatements.S_oeis_a367742

/-!
Split injectivity and surjectivity of the lexicographically earliest sequence in OEIS A367742 into H1 and H2.
-/

namespace OMA.R_oeis_a367742_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a367742.IsLexEarliest a → ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j

def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a367742.IsLexEarliest a → ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367742.main := by
  intro h1 h2 a ha
  exact ⟨h1 a ha, h2 a ha⟩

end OMA.R_oeis_a367742_R1
