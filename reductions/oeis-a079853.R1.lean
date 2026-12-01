import OMAStatements.S_oeis_a079853

/-!
Split the Wilson quotient congruence implication and harmonic-sum equivalence in OEIS A079853 into H1 and H2.
-/

namespace OMA.R_oeis_a079853_R1

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2] → p % 8 = 3

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ (p - 1))⁻¹ = (-1 : ZMod (p ^ 2)) ↔
      Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079853.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a079853_R1
