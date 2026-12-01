import OMAStatements.S_oeis_a103677

/-!
Split the binary factorial non-infix set equality in OEIS A103677 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a103677_R1

def H1 : Prop :=
  {m : ℕ | ¬ (Nat.digits 2 120).IsInfix (Nat.digits 2 m.factorial)} ⊆
    ({0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 28, 30, 31, 32, 36,
      46, 53, 58, 65} : Set ℕ)

def H2 : Prop :=
  ({0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 28, 30, 31, 32, 36,
      46, 53, 58, 65} : Set ℕ) ⊆
    {m : ℕ | ¬ (Nat.digits 2 120).IsInfix (Nat.digits 2 m.factorial)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103677.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a103677_R1
