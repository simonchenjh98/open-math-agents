import OMAStatements.S_oeis_a002122

-- Reduction oeis-a002122.R1: split A002122 sign conjecture into negativity at 485 and nonnegativity beyond 485
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a002122_R1

def H1 : Prop :=
  OMA.S_oeis_a002122.a 485 < 0

def H2 : Prop :=
  ∀ n : ℕ, 485 < n → 0 ≤ OMA.S_oeis_a002122.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002122.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a002122_R1
