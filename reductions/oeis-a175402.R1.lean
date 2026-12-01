import OMAStatements.S_oeis_a175402

/-!
Split the four-step upper bound and tightness witness in OEIS A175402 into H1 and H2.
-/

namespace OMA.R_oeis_a175402_R1

def H1 : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, k ≤ 4 ∧ OMA.S_oeis_a175402.step^[k] n < 10

def H2 : Prop :=
  ∃ n : ℕ, ∀ k : ℕ, k < 4 → 10 ≤ OMA.S_oeis_a175402.step^[k] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175402.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a175402_R1
