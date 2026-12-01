import OMAStatements.S_oeis_a238393

/-!
Split positivity, unique-solution biconditional, and minus-one variant in OEIS A238393 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a238393_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < OMA.S_oeis_a238393.a n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (OMA.S_oeis_a238393.a n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 13)

def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (2 * OMA.S_oeis_a238393.p k * OMA.S_oeis_a238393.p n - 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a238393.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a238393_R1
