import OMAStatements.S_oeis_a225538

/-!
Split the bounded zero-characterization biconditional in OEIS A225538 into H1 and H2.
-/

namespace OMA.R_oeis_a225538_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 3983 → OMA.S_oeis_a225538.a n = 0 → n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983

def H2 : Prop :=
  ∀ n : ℕ, n ≤ 3983 → (n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) → OMA.S_oeis_a225538.a n = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225538.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a225538_R1
