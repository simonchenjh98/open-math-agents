import OMAStatements.S_oeis_a237595

/-!
Split the three independent prime-counting representation conjectures in OEIS A237595 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a237595_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → 0 < OMA.S_oeis_a237595.a n

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime

def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n + 1 ∧ (Nat.primeCounting (n + k * (k + 1) / 2)).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237595.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237595_R1
