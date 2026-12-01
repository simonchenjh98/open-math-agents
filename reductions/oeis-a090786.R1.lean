import OMAStatements.S_oeis_a090786

/-!
Split shifted primality and quadratic partial-sum Big-O growth in OEIS A090786 into H1 and H2.
-/

namespace OMA.R_oeis_a090786_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → (OMA.S_oeis_a090786.a n + n + 1).Prime

def H2 : Prop :=
  (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (OMA.S_oeis_a090786.a k : ℝ))) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090786.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a090786_R1
