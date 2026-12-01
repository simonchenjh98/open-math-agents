import OMAStatements.S_oeis_a238458

/-!
Split the plus-one and minus-one partition-prime conjectures in OEIS A238458 into H1 and H2.
-/

namespace OMA.R_oeis_a238458_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (2 * OMA.S_oeis_a238458.P (n - p) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (2 * OMA.S_oeis_a238458.P (n - p) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238458.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238458_R1
