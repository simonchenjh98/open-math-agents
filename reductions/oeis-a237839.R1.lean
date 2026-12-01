import OMAStatements.S_oeis_a237839

/-!
Split positivity and unique-solution classification in OEIS A237839 into H1 and H2.
-/

namespace OMA.R_oeis_a237839_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → 0 < OMA.S_oeis_a237839.a n

def H2 : Prop :=
  ∀ n : ℕ, 3 < n → OMA.S_oeis_a237839.a n = 1 → n ∈ ({5, 9, 25, 77, 104} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237839.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a237839_R1
