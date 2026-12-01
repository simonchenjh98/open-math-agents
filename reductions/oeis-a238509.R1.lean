import OMAStatements.S_oeis_a238509

/-!
Split the six independent partition-sum primality conjectures in OEIS A238509 into H1 through H6.
-/

namespace OMA.R_oeis_a238509_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238509.p n + OMA.S_oeis_a238509.p k - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n ≠ 8 → n ≠ 25 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238509.p n + OMA.S_oeis_a238509.p k + 1).Prime

def H3 : Prop :=
  ∀ n : ℕ, 7 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n + OMA.S_oeis_a238509.p k).Prime

def H4 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238509.p k + OMA.S_oeis_a238509.q n).Prime

def H5 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238509.p k + OMA.S_oeis_a238509.q n - 1).Prime

def H6 : Prop :=
  ∀ n : ℕ, 1 < n → n ≠ 8 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238509.p k + OMA.S_oeis_a238509.q n + 1).Prime

theorem main : H1 → H2 → H3 → H4 → H5 → H6 → type_of% @OMA.S_oeis_a238509.main := by
  intro h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end OMA.R_oeis_a238509_R1
