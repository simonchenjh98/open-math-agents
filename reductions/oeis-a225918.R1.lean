import OMAStatements.S_oeis_a225918

/-!
Split the four independent linear-recurrence conjectures in OEIS A225918 into H1, H2, H3, and H4.
-/

namespace OMA.R_oeis_a225918_R1

def H1 : Prop :=
  ∀ h : ℕ, h ≤ 2 → ∀ n : ℕ, OMA.S_oeis_a225918.a h (n + 2) = 4 * OMA.S_oeis_a225918.a h (n + 1) - 3 * OMA.S_oeis_a225918.a h n

def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a225918.a 3 (n + 5) = 3 * OMA.S_oeis_a225918.a 3 (n + 4) - OMA.S_oeis_a225918.a 3 (n + 2) - OMA.S_oeis_a225918.a 3 n

def H3 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a225918.a 4 (n + 4) = 4 * OMA.S_oeis_a225918.a 4 (n + 3) - 4 * OMA.S_oeis_a225918.a 4 (n + 2) + 3 * OMA.S_oeis_a225918.a 4 (n + 1) - 2 * OMA.S_oeis_a225918.a 4 n

def H4 : Prop :=
  ∀ h : ℕ, 5 ≤ h → h ≤ 7 → OMA.S_oeis_a225918.linearlyRecurrent h

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a225918.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a225918_R1
