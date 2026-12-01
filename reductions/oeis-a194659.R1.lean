import OMAStatements.S_oeis_a194659

/-!
Split the unboundedness above and asymptotic nonzero-density limit in OEIS A194659 into H1 and H2.
-/

namespace OMA.R_oeis_a194659_R1

def H1 : Prop :=
  ∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ M < OMA.S_oeis_a194659.a n

def H2 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n : ℕ => OMA.S_oeis_a194659.a n ≠ 0)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds (2 / (Real.exp 2 + 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194659.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a194659_R1
