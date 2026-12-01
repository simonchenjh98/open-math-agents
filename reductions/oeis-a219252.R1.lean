import OMAStatements.S_oeis_a219252

/-!
Split the odd Goldbach-variant exception set equality in OEIS A219252 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a219252_R1

def H1 : Prop :=
  {m : ℕ | Odd m ∧ 9 < m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q} ⊆ {77}

def H2 : Prop :=
  {77} ⊆ {m : ℕ | Odd m ∧ 9 < m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219252.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a219252_R1
