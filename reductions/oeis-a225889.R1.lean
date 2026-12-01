import OMAStatements.S_oeis_a225889

/-!
Split the general upper bound and odd-integer tightened bound in OEIS A225889 into H1 and H2.
-/

namespace OMA.R_oeis_a225889_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ OMA.S_oeis_a225889.alt k m = n ∧
    (OMA.S_oeis_a225889.pr m : ℝ) ≤ 2 * n + 2.2 * Real.sqrt n

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ OMA.S_oeis_a225889.alt k m = n ∧
    (OMA.S_oeis_a225889.pr m : ℝ) ≤ n + 4.6 * Real.sqrt n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225889.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a225889_R1
