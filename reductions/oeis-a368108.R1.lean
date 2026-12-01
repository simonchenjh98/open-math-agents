import OMAStatements.S_oeis_a368108

/-!
Split injectivity, surjectivity, and prime monotonicity in OEIS A368108 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a368108_R1

def H1 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → OMA.S_oeis_a368108.a i = OMA.S_oeis_a368108.a j → i = j

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a368108.a n = m

def H3 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (OMA.S_oeis_a368108.a i).Prime → (OMA.S_oeis_a368108.a j).Prime →
    OMA.S_oeis_a368108.a i < OMA.S_oeis_a368108.a j → i < j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a368108.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a368108_R1
