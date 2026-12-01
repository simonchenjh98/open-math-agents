import OMAStatements.S_oeis_a238516

/-!
Split the six independent partition-product primality conjectures in OEIS A238516 into H1 through H6.
-/

namespace OMA.R_oeis_a238516_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ ((OMA.S_oeis_a238516.p k + 1) * OMA.S_oeis_a238516.p n + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ 2 ≤ OMA.S_oeis_a238516.p k ∧
    ((OMA.S_oeis_a238516.p k - 1) * OMA.S_oeis_a238516.p n - 1).Prime

def H3 : Prop :=
  ∀ n : ℕ, 5 < n → ∃ k : ℕ, 3 < k ∧ k < n ∧ (OMA.S_oeis_a238516.p n * OMA.S_oeis_a238516.q k + 1).Prime

def H4 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238516.p n * OMA.S_oeis_a238516.q k - 1).Prime

def H5 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238516.q n * OMA.S_oeis_a238516.q k + 1).Prime

def H6 : Prop :=
  ∀ n : ℕ, 3 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (OMA.S_oeis_a238516.q n * OMA.S_oeis_a238516.q k - 1).Prime

theorem main : H1 → H2 → H3 → H4 → H5 → H6 → type_of% @OMA.S_oeis_a238516.main := by
  intro h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end OMA.R_oeis_a238516_R1
