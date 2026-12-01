import OMAStatements.S_oeis_a237706

/-!
Split positivity and unique-solution classification in OEIS A237706 into H1 and H2.
-/

namespace OMA.R_oeis_a237706_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 < n → 0 < OMA.S_oeis_a237706.a n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → OMA.S_oeis_a237706.a n = 1 →
    n ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237706.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a237706_R1
