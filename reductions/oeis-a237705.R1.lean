import OMAStatements.S_oeis_a237705

/-!
Split positivity and unique-solution classification in OEIS A237705 into H1 and H2.
-/

namespace OMA.R_oeis_a237705_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 < n → 0 < OMA.S_oeis_a237705.a n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → OMA.S_oeis_a237705.a n = 1 → n ∈ ({5, 12, 26, 27, 32, 68} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237705.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a237705_R1
