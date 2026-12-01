import OMAStatements.S_oeis_a238459

/-!
Split the plus-one and minus-one distinct-partition conjectures in OEIS A238459 into H1 and H2.
-/

namespace OMA.R_oeis_a238459_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (OMA.S_oeis_a238459.q (n - p) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (OMA.S_oeis_a238459.q (n - p) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238459.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238459_R1
