import OMAStatements.S_oeis_a288424

/-!
Split nonnegativity and unboundedness above in OEIS A288424 into H1 and H2.
-/

namespace OMA.R_oeis_a288424_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 ≤ OMA.S_oeis_a288424.a n

def H2 : Prop :=
  ∀ M : ℤ, ∃ n : ℕ, M ≤ OMA.S_oeis_a288424.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288424.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a288424_R1
