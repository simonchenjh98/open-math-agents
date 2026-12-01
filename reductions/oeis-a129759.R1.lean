import OMAStatements.S_oeis_a129759

-- Reduction oeis-a129759.R1: split Landau function conjecture non-redundantly into Nicolas asymptotic + 215 constant bound and Massias-Nicolas-Robin bound
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a129759_R1

def H1 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (OMA.S_oeis_a129759.a n : ℝ))
      (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) ∧
    ((OMA.S_oeis_a129759.a 215 : ℝ) / Real.sqrt ((215 : ℝ) * Real.log 215)) ≤ 1.328

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → (OMA.S_oeis_a129759.a n : ℝ) ≤
    ((OMA.S_oeis_a129759.a 215 : ℝ) / Real.sqrt ((215 : ℝ) * Real.log 215)) *
      Real.sqrt ((n : ℝ) * Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129759.main := by
  intro h1 h2
  exact ⟨h1.1, fun n hn => le_trans (h2 n hn) (mul_le_mul_of_nonneg_right h1.2 (Real.sqrt_nonneg _)), h2⟩

end OMA.R_oeis_a129759_R1
