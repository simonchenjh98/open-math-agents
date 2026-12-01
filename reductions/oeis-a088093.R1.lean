import OMAStatements.S_oeis_a088093

-- Reduction oeis-a088093.R1: split A088093 into existence of next term and strict growth past n = 5
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a088093_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m,
    OMA.S_oeis_a088093.Adm (OMA.S_oeis_a088093.st n).1 (OMA.S_oeis_a088093.st n).2 m

def H2 : Prop :=
  ∀ n : ℕ, 5 < n → OMA.S_oeis_a088093.a n ≠ OMA.S_oeis_a088093.a (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088093.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a088093_R1
