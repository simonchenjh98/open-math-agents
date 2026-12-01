import OMAStatements.S_oeis_a101591

/-!
Split initial integrality and breaking-index non-integrality for generalized Somos sequences in OEIS A101591 into H1 and H2.
-/

namespace OMA.R_oeis_a101591_R1

def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∀ n : ℕ, n < 2 * k → (OMA.S_oeis_a101591.somos k n).den = 1

def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    (OMA.S_oeis_a101591.somos k (2 * k)).den ≠ 1 ∨ (OMA.S_oeis_a101591.somos k (2 * k + 1)).den ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a101591.main := by
  intro h1 h2 k hk
  exact ⟨h1 k hk, h2 k hk⟩

end OMA.R_oeis_a101591_R1
