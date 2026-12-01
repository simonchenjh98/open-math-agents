import OMAStatements.S_oeis_a089743

-- Reduction oeis-a089743.R1: split palindromic prime prefix conjecture by leading digit pairs {1,9} vs {3,7}
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a089743_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    ((Nat.digits 10 m).getLastD 0 = 1 ∨ (Nat.digits 10 m).getLastD 0 = 9) →
    Set.Infinite
      {p : ℕ |
        Nat.Prime p ∧
        (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
        ∃ rest : List ℕ, (Nat.digits 10 p).reverse = (Nat.digits 10 m).reverse ++ rest}

def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    ((Nat.digits 10 m).getLastD 0 = 3 ∨ (Nat.digits 10 m).getLastD 0 = 7) →
    Set.Infinite
      {p : ℕ |
        Nat.Prime p ∧
        (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
        ∃ rest : List ℕ, (Nat.digits 10 p).reverse = (Nat.digits 10 m).reverse ++ rest}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089743.main := by
  intro h1 h2 m hm hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact h1 m hm (Or.inl h)
  · exact h2 m hm (Or.inl h)
  · exact h2 m hm (Or.inr h)
  · exact h1 m hm (Or.inr h)

end OMA.R_oeis_a089743_R1
