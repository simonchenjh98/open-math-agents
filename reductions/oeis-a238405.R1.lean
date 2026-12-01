import OMAStatements.S_oeis_a238405

/-!
Split positivity and unique-solution biconditional in OEIS A238405 into H1 and H2.
-/

namespace OMA.R_oeis_a238405_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → 0 < OMA.S_oeis_a238405.a n

def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a238405.a n = 1 ↔ n ∈ ({5, 7, 13, 16, 18, 24, 29, 71, 72, 158} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238405.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238405_R1
