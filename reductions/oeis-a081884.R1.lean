import OMAStatements.S_oeis_a081884

/-!
Split eventual integrality of orbits and linear Cesaro density in OEIS A081884 into H1 and H2.
-/

namespace OMA.R_oeis_a081884_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n →
    ∃ t : ℕ, (OMA.S_oeis_a081884.step^[t] ((n : ℚ) + 1 / (2 : ℚ) ^ m)).den = 1

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Filter.Tendsto
    (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (OMA.S_oeis_a081884.b k m : ℝ)) / (((m + 1 : ℕ) : ℝ) * (n : ℝ)))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081884.main := by
  intro h1 h2 m hm
  exact ⟨h1 m hm, h2 m hm⟩

end OMA.R_oeis_a081884_R1
