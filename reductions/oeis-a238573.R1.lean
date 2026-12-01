import OMAStatements.S_oeis_a238573

/-!
Split OEIS A238573 into positivity with sqrt bound (H1), unique-solution biconditional (H2), and two quadratic variants (H3, H4).
-/

namespace OMA.R_oeis_a238573_R1

def H1 : Prop :=
  (∀ n : ℕ, 6 < n → 0 < OMA.S_oeis_a238573.a n) ∧
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ (k : ℝ) < 3 * Real.sqrt n + 6 ∧ (OMA.S_oeis_a238573.prime (k * n) + 2).Prime)

def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a238573.a n = 1 ↔ n = 2 ∨ n = 3 ∨ n = 8 ∨ n = 11 ∨ n = 17

def H3 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (OMA.S_oeis_a238573.prime (k ^ 2 * n) + 2).Prime

def H4 : Prop :=
  ∀ n : ℕ, 5 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238573.prime (k ^ 2 * (n - k)) + 2).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a238573.main := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h2, h1.2, h3, h4⟩

end OMA.R_oeis_a238573_R1
