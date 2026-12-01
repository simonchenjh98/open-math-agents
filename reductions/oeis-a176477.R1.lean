import OMAStatements.S_oeis_a176477

/-!
Split integrality-positivity, oddness characterization, and p^8 supercongruence in OEIS A176477 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a176477_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ OMA.S_oeis_a176477.a n = m

def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → OMA.S_oeis_a176477.a n = m → (Odd m ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    ((p : ℤ) ^ 8 ∣ (∑ k ∈ Finset.range p,
        ((21 * k ^ 3 + 22 * k ^ 2 + 8 * k + 1) * ((2 * k).choose k) ^ 7 * 256 ^ (p - 1 - k) : ℕ) : ℤ) -
      (p : ℤ) ^ 3 * 256 ^ (p - 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a176477.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a176477_R1
