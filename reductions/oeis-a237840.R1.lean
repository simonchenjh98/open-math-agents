import OMAStatements.S_oeis_a237840

/-!
Split twin-prime square positivity, eventual non-uniqueness, and Sophie-Germain square witness in OEIS A237840 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a237840_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < OMA.S_oeis_a237840.a n

def H2 : Prop :=
  ∀ n : ℕ, 159 < n → OMA.S_oeis_a237840.a n ≠ 1

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (OMA.S_oeis_a237840.sgCount (k * n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237840.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237840_R1
