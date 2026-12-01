import OMAStatements.S_oeis_a134466

/-!
Split the biconditional characterizing equal consecutive terms in OEIS A134466 into forward (H1) and backward (H2) directions.
-/

namespace OMA.R_oeis_a134466_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a134466.a n = OMA.S_oeis_a134466.a (n - 1) → ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k + k

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k + k) → OMA.S_oeis_a134466.a n = OMA.S_oeis_a134466.a (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134466.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a134466_R1
