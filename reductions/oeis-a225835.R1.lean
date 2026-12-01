import OMAStatements.S_oeis_a225835

/-!
Split the two independent Diophantine prime non-existence claims in OEIS A225835 into H1 and H2.
-/

namespace OMA.R_oeis_a225835_R1

def H1 : Prop :=
  ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 * p ^ 2 = 11 * q ^ 2 + 2

def H2 : Prop :=
  ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 15 * p ^ 2 = 13 * q ^ 2 + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225835.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a225835_R1
