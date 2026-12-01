import OMAStatements.S_oeis_a100571

/-!
Split the biconditional characterization in OEIS A100571 into forward (H1) and backward (H2) directions.
-/

namespace OMA.R_oeis_a100571_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → OMA.S_oeis_a100571.IsCubeConsecPrimeSum m → m ≠ 8

def H2 : Prop :=
  ∀ m : ℕ, 1 < m → m ≠ 8 → OMA.S_oeis_a100571.IsCubeConsecPrimeSum m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100571.main := by
  intro h1 h2 m hm
  exact ⟨h1 m hm, h2 m hm⟩

end OMA.R_oeis_a100571_R1
