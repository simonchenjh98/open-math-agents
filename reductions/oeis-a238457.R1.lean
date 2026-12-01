import OMAStatements.S_oeis_a238457

/-!
Split positivity, unique-solution biconditional, and three partition-prime existence conjectures in OEIS A238457 into H1 through H5.
-/

namespace OMA.R_oeis_a238457_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < OMA.S_oeis_a238457.a n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (OMA.S_oeis_a238457.a n = 1 ↔ n ∈ ({1, 2, 3, 4, 5, 30, 109} : Finset ℕ))

def H3 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n + 3 ∧ (OMA.S_oeis_a238457.p n - k).Prime

def H4 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (OMA.S_oeis_a238457.q n + k).Prime

def H5 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (OMA.S_oeis_a238457.q n - k).Prime

theorem main : H1 → H2 → H3 → H4 → H5 → type_of% @OMA.S_oeis_a238457.main := by
  intro h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end OMA.R_oeis_a238457_R1
