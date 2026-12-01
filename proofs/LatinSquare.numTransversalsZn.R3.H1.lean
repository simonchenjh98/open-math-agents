import OMAReductions.R_LatinSquare_numTransversalsZn_R3

-- Step LatinSquare.numTransversalsZn.R3.H1: hypothesis H1 of reduction LatinSquare.numTransversalsZn.R3
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_LatinSquare_numTransversalsZn_R3.H1 := by
  unfold OMA.R_LatinSquare_numTransversalsZn_R3.H1
  rintro ⟨a, b, ha, hb, hbound⟩
  have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  refine ⟨(1 : ℝ) / (a : ℝ), div_pos one_pos ha0,
    (b : ℝ) / ((b : ℝ) + 1), (div_lt_one hb1).mpr (by linarith), ?_, ?_⟩
  · have h3b : (3 : ℝ) * (b : ℝ) ≤ (a : ℝ) * (b : ℝ) :=
      mul_le_mul_of_nonneg_right haR (by linarith)
    have hmul : (b : ℝ) + 1 < (a : ℝ) * (b : ℝ) := by linarith
    have hab0 : (0 : ℝ) < (a : ℝ) * ((b : ℝ) + 1) := mul_pos ha0 hb1
    have hlhs : (1 : ℝ) / (a : ℝ) * ((a : ℝ) * ((b : ℝ) + 1)) = (b : ℝ) + 1 := by
      calc (1 : ℝ) / (a : ℝ) * ((a : ℝ) * ((b : ℝ) + 1))
          = ((1 : ℝ) / (a : ℝ) * (a : ℝ)) * ((b : ℝ) + 1) := by ring
        _ = 1 * ((b : ℝ) + 1) := by rw [div_mul_cancel₀ _ (ne_of_gt ha0)]
        _ = (b : ℝ) + 1 := one_mul _
    have hrhs : (b : ℝ) / ((b : ℝ) + 1) * ((a : ℝ) * ((b : ℝ) + 1)) = (a : ℝ) * (b : ℝ) := by
      calc (b : ℝ) / ((b : ℝ) + 1) * ((a : ℝ) * ((b : ℝ) + 1))
          = (a : ℝ) * ((b : ℝ) / ((b : ℝ) + 1) * ((b : ℝ) + 1)) := by ring
        _ = (a : ℝ) * (b : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hb1)]
    exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hab0)
  · intro n hn hodd
    rcases hbound n hn hodd with ⟨hlow, hhigh⟩
    have hapos : (0 : ℝ) < (a : ℝ) ^ n := pow_pos ha0 n
    have hbpos : (0 : ℝ) < ((b : ℝ) + 1) ^ n := pow_pos hb1 n
    constructor
    · have hlowR := (Nat.cast_le (α := ℝ)).mpr hlow
      push_cast at hlowR
      refine le_of_mul_le_mul_left ?_ hapos
      have h1 : ((1 : ℝ) / (a : ℝ)) ^ n * (a : ℝ) ^ n = 1 := by
        rw [div_pow, one_pow, div_mul_cancel₀ _ (ne_of_gt hapos)]
      have heq : (a : ℝ) ^ n * (((1 : ℝ) / (a : ℝ)) ^ n * (n.factorial : ℝ)) = (n.factorial : ℝ) := by
        calc (a : ℝ) ^ n * (((1 : ℝ) / (a : ℝ)) ^ n * (n.factorial : ℝ))
            = (((1 : ℝ) / (a : ℝ)) ^ n * (a : ℝ) ^ n) * (n.factorial : ℝ) := by ring
          _ = 1 * (n.factorial : ℝ) := by rw [h1]
          _ = (n.factorial : ℝ) := one_mul _
      rw [heq]
      exact hlowR
    · have hhighR := (Nat.cast_le (α := ℝ)).mpr hhigh
      push_cast at hhighR
      refine le_of_mul_le_mul_left ?_ hbpos
      have h2 : ((b : ℝ) / ((b : ℝ) + 1)) ^ n * ((b : ℝ) + 1) ^ n = (b : ℝ) ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hbpos)]
      have heq : ((b : ℝ) + 1) ^ n * (((b : ℝ) / ((b : ℝ) + 1)) ^ n * (n.factorial : ℝ)) =
          (b : ℝ) ^ n * (n.factorial : ℝ) := by
        calc ((b : ℝ) + 1) ^ n * (((b : ℝ) / ((b : ℝ) + 1)) ^ n * (n.factorial : ℝ))
            = (((b : ℝ) / ((b : ℝ) + 1)) ^ n * ((b : ℝ) + 1) ^ n) * (n.factorial : ℝ) := by ring
          _ = (b : ℝ) ^ n * (n.factorial : ℝ) := by rw [h2]
      rw [heq]
      exact hhighR
