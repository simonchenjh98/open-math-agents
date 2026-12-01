import OMAStatements.S_oeis_a090257

/-!
Split the divisibility-by-nine property and square-concatenation primality conjecture in OEIS A090257 into H1 and H2.
-/

namespace OMA.R_oeis_a090257_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → 9 ∣ OMA.S_oeis_a090257.a n

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
    ((OMA.S_oeis_a090257.s n).1 * 10 ^ (Nat.digits 10 m).length + m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090257.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a090257_R1
