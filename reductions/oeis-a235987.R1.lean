import OMAStatements.S_oeis_a235987

/-!
Split the two independent primitive-root prime conjectures in OEIS A235987 into H1 and H2.
-/

namespace OMA.R_oeis_a235987_R1

def H1 : Prop :=
  ∀ n : ℕ, 37 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    OMA.S_oeis_a235987.PrimRootTwo (OMA.S_oeis_a235987.prime k + Nat.totient (n - k)) ∧
      (2 * (OMA.S_oeis_a235987.prime k + Nat.totient (n - k)) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 7 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Even (Nat.totient (n - k)) ∧
    OMA.S_oeis_a235987.PrimRootTwo (Nat.totient k + Nat.totient (n - k) / 2 - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235987.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a235987_R1
