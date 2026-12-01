import OMAStatements.S_oeis_a367750

/-!
Split injectivity, surjectivity, and prime order-preservation in OEIS A367750 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a367750_R1

def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → OMA.S_oeis_a367750.a n = OMA.S_oeis_a367750.a m → n = m

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a367750.a n = k

def H3 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n < m → (OMA.S_oeis_a367750.a n).Prime → (OMA.S_oeis_a367750.a m).Prime →
    OMA.S_oeis_a367750.a n < OMA.S_oeis_a367750.a m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a367750.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a367750_R1
