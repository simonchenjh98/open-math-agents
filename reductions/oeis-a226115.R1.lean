import OMAStatements.S_oeis_a226115

/-!
Split the square-root lower bound and eventual parity conjecture in OEIS A226115 into H1 and H2.
-/

namespace OMA.R_oeis_a226115_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Real.sqrt (2 * (OMA.S_oeis_a226115.a n : ℝ)) > Real.sqrt (OMA.S_oeis_a226115.pr n) - 7 / 10

def H2 : Prop :=
  ∀ n : ℕ, 7 < n → Even (OMA.S_oeis_a226115.a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226115.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a226115_R1
