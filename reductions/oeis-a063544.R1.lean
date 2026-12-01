import OMAStatements.S_oeis_a063544

-- Reduction oeis-a063544.R1: split minimum triangulation conjecture into even double-circle identity and asymptotic scaling
-- Credit: @simonchenjh98

namespace OMA.R_oeis_a063544_R1

def H1 : Prop :=
  ∀ h : ℕ, 3 ≤ h → (OMA.S_oeis_a063544.minimum (2 * h) : ℤ) = OMA.S_oeis_a063544.doubleCircleCount h

def H2 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, 3 ≤ N ∧
    ∀ n : ℕ, N ≤ n →
      (Real.sqrt 12) ^ ((n : ℝ) - C * Real.log n) ≤ (OMA.S_oeis_a063544.minimum n : ℝ) ∧
      (OMA.S_oeis_a063544.minimum n : ℝ) ≤ (Real.sqrt 12) ^ ((n : ℝ) - c * Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063544.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a063544_R1
