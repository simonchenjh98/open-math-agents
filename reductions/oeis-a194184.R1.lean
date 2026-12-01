import OMAStatements.S_oeis_a194184

/-!
Split the unboundedness above and positive lower-density conjecture in OEIS A194184 into H1 and H2.
-/

namespace OMA.R_oeis_a194184_R1

def H1 : Prop :=
  ∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ M < OMA.S_oeis_a194184.a n

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    c * N ≤ (((Finset.Icc 1 N).filter (fun n : ℕ => OMA.S_oeis_a194184.a n ≠ 0)).card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194184.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a194184_R1
