import OMAStatements.S_oeis_a261541

/-!
Split the rational quotient coverage conjectures for S 2 6 8 and S 4 6 10 in OEIS A261541 into H1 and H2.
-/

namespace OMA.R_oeis_a261541_R1

def H1 : Prop :=
  ∀ r : ℚ, 0 < r → ∃ m ∈ OMA.S_oeis_a261541.S 2 6 8, ∃ n ∈ OMA.S_oeis_a261541.S 2 6 8, r = (m : ℚ) / n

def H2 : Prop :=
  ∀ r : ℚ, 0 < r → ∃ m ∈ OMA.S_oeis_a261541.S 4 6 10, ∃ n ∈ OMA.S_oeis_a261541.S 4 6 10, r = (m : ℚ) / n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261541.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a261541_R1
