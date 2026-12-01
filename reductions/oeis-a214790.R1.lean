import OMAStatements.S_oeis_a214790

/-!
Split the biconditional characterization of nonprime terms in OEIS A214790 into H1 and H2.
-/

namespace OMA.R_oeis_a214790_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → OMA.S_oeis_a214790.IsTerm n ∧ ¬ n.Prime → n = 10

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n = 10 → OMA.S_oeis_a214790.IsTerm n ∧ ¬ n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214790.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a214790_R1
