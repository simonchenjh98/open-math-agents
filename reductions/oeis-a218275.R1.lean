import OMAStatements.S_oeis_a218275

/-!
Split existence and the twin-prime minimal-witness property in OEIS A218275 into H1 and H2.
-/

namespace OMA.R_oeis_a218275_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, OMA.S_oeis_a218275.Iso n p

def H2 : Prop :=
  ∀ n p q r : ℕ, 2 ≤ n → IsLeast {x : ℕ | OMA.S_oeis_a218275.Iso n x} p →
    OMA.S_oeis_a218275.IsoWith n p q r → (q = 2 ∧ r = 3) ∨ r = q + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218275.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a218275_R1
