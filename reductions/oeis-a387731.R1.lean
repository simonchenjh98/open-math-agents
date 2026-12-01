import OMAStatements.S_oeis_a387731

/-!
Split positivity, injectivity, and surjectivity onto positive integers in OEIS A387731 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a387731_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < OMA.S_oeis_a387731.a n

def H2 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → OMA.S_oeis_a387731.a n = OMA.S_oeis_a387731.a m → n = m

def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ OMA.S_oeis_a387731.a n = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387731.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a387731_R1
