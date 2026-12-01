import OMAStatements.S_oeis_a261437

/-!
Split the linear progression infinitude and quadratic witness conjectures in OEIS A261437 into H1 and H2.
-/

namespace OMA.R_oeis_a261437_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : ℤ, Int.gcd n r = 1 →
    {k : ℕ | 0 < k ∧ OMA.S_oeis_a261437.IsPrimeIndexedPrime ((k : ℤ) * n + r)}.Infinite

def H2 : Prop :=
  ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 0 < n →
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a261437.IsPrimeIndexedPrime ((k : ℤ) * n + r) ∧
      OMA.S_oeis_a261437.IsPrimeIndexedPrime ((k : ℤ) ^ 2 * n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261437.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a261437_R1
