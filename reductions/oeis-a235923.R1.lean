import OMAStatements.S_oeis_a235923

/-!
Split the infinite-fibers conjecture and Cesaro-mean convergence conjecture in OEIS A235923 into H1 and H2.
-/

namespace OMA.R_oeis_a235923_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 10 → Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a235923.a n = k}

def H2 : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, (OMA.S_oeis_a235923.a i : ℝ)) / n)
    Filter.atTop (nhds L)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235923.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a235923_R1
