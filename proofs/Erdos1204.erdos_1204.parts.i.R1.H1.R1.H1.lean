import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiv_pos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := div_pos hpos2 hpos1
    have hstep : Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      have h2 : (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        push_cast
        field_simp [hpos1.ne']
        ring
      linarith
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hstep
    linarith
