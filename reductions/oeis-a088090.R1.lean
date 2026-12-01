import OMAStatements.S_oeis_a088090

-- Reduction oeis-a088090.R1: reduce finitude of prime-concatenation chunk sequence to eventual empty admissible set
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a088090_R1

def H1 : Prop :=
  (∀ chunks : ℕ → ℕ, chunks 0 = 1 →
      (∀ n : ℕ, IsLeast {k | OMA.S_oeis_a088090.Admissible (OMA.S_oeis_a088090.concatenation chunks n) k} (chunks (n + 1))) →
      ∃ n : ℕ, ∀ k : ℕ, ¬ OMA.S_oeis_a088090.Admissible (OMA.S_oeis_a088090.concatenation chunks n) k) →
    ¬ ∃ chunks : ℕ → ℕ, chunks 0 = 1 ∧
      ∀ n : ℕ, IsLeast {k | OMA.S_oeis_a088090.Admissible (OMA.S_oeis_a088090.concatenation chunks n) k} (chunks (n + 1))

def H2 : Prop :=
  ∀ chunks : ℕ → ℕ, chunks 0 = 1 →
    (∀ n : ℕ, IsLeast {k | OMA.S_oeis_a088090.Admissible (OMA.S_oeis_a088090.concatenation chunks n) k} (chunks (n + 1))) →
    ∃ n : ℕ, ∀ k : ℕ, ¬ OMA.S_oeis_a088090.Admissible (OMA.S_oeis_a088090.concatenation chunks n) k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088090.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a088090_R1
