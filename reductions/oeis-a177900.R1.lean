import OMAStatements.S_oeis_a177900

/-!
Split the zero-characterization biconditional in OEIS A177900 into H1 and H2.
-/

namespace OMA.R_oeis_a177900_R1

def H1 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a177900.a n = 0 → n = 0 ∨ n = 2

def H2 : Prop :=
  ∀ n : ℕ, (n = 0 ∨ n = 2) → OMA.S_oeis_a177900.a n = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177900.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a177900_R1
