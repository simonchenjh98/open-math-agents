import OMAStatements.S_oeis_a225093

/-!
Split the prime-output biconditional in OEIS A225093 into soundness (H1) and completeness (H2).
-/

namespace OMA.R_oeis_a225093_R1

def H1 : Prop :=
  ∀ v : ℕ, OMA.S_oeis_a225093.IsOutput v → v.Prime

def H2 : Prop :=
  ∀ v : ℕ, v.Prime → OMA.S_oeis_a225093.IsOutput v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225093.main := by
  intro h1 h2 v
  exact ⟨h1 v, h2 v⟩

end OMA.R_oeis_a225093_R1
