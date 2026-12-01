import OMAStatements.S_oeis_a091182

/-!
Split the 1-prime-pair partition threshold and generalized m-prime-pair conjecture in OEIS A091182 into H1 and H2.
-/

namespace OMA.R_oeis_a091182_R1

def H1 : Prop :=
  ∀ n : ℕ, 3120 < n → ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ n = x + y ∧ OMA.S_oeis_a091182.primePair 1 x y

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even ((m - 1) * n) →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ OMA.S_oeis_a091182.primePair m x y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091182.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a091182_R1
