import OMAStatements.S_oeis_a237768

/-!
Split positivity and unique-solution classification in OEIS A237768 into H1 and H2.
-/

namespace OMA.R_oeis_a237768_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → 0 < OMA.S_oeis_a237768.a n

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → OMA.S_oeis_a237768.a n = 1 →
    n ∈ ({5, 12, 20, 21, 26, 27, 30, 31, 32, 60, 61, 68, 69, 80, 81} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237768.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a237768_R1
