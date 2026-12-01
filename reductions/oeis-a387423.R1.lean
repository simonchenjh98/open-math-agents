import OMAStatements.S_oeis_a387423

/-!
Split the two divisor-sum characterizations of zeros in OEIS A387423 into H1 and H2.
-/

namespace OMA.R_oeis_a387423_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (OMA.S_oeis_a387423.a n = 0 ↔ ∃ k r : ℕ, r < 2 ^ k ∧ ArithmeticFunction.sigma 1 n = 2 ^ k * n + r)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (OMA.S_oeis_a387423.a n = 0 ↔ ∃ k : ℕ, ArithmeticFunction.sigma 1 n = 2 ^ k * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387423.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a387423_R1
