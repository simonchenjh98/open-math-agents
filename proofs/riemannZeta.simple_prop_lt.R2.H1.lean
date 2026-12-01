import OMAReductions.R_riemannZeta_simple_prop_lt_R2
import Mathlib

-- Step riemannZeta.simple_prop_lt.R2.H1: hypothesis H1 of reduction riemannZeta.simple_prop_lt.R2
-- Credit: @simonchenjh98

private lemma exists_littleO_of_ratio_bound (f g : ℝ → ℕ) (B : ℝ)
    (h : ∃ a b : ℕ, 0 < b ∧ B < (a : ℝ) / (b : ℝ) ∧
      ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
        j * a * f T ≤ j * b * g T + b * f T) :
    ∃ c > B, ∃ o : ℝ → ℝ, Asymptotics.IsLittleO Filter.atTop o (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * (f T : ℝ) ≤ (g T : ℝ) := by
  rcases h with ⟨a, b, hb, hB, hbound⟩
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let c : ℝ := (a : ℝ) / (b : ℝ)
  let o : ℝ → ℝ := fun T => if f T = 0 then 0 else max 0 (c - (g T : ℝ) / (f T : ℝ))
  refine ⟨c, hB, o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    set j : ℕ := max 1 (Nat.ceil (1 / ε))
    have hj1 : 1 ≤ j := le_max_left _ _
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj1)
    have hceil : 1 / ε ≤ (j : ℝ) := by
      have h1 : (Nat.ceil (1 / ε) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      exact le_trans (Nat.le_ceil (1 / ε)) h1
    have hjeps : 1 ≤ (j : ℝ) * ε := by
      have hm := mul_le_mul_of_nonneg_right hceil (le_of_lt hε)
      rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hm
    obtain ⟨T₀, hT₀⟩ := hbound j hj1
    rw [Filter.eventually_atTop]
    refine ⟨T₀, fun T hT => ?_⟩
    change ‖o T‖ ≤ ε * ‖(1 : ℝ)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos one_pos, mul_one]
    have ho_nonneg : 0 ≤ o T := by
      dsimp only [o]
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    rw [abs_of_nonneg ho_nonneg]
    dsimp only [o]
    split_ifs with hf0
    · exact le_of_lt hε
    · refine max_le (le_of_lt hε) ?_
      have hf_pos : (0 : ℝ) < (f T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf0)
      have hR := (Nat.cast_le (α := ℝ)).mpr (hT₀ T hT)
      push_cast at hR
      have hden : (0 : ℝ) < (j : ℝ) * (b : ℝ) * (f T : ℝ) := mul_pos (mul_pos hj0 hb0) hf_pos
      refine le_of_mul_le_mul_right ?_ hden
      have hlhs : (c - (g T : ℝ) / (f T : ℝ)) * ((j : ℝ) * (b : ℝ) * (f T : ℝ)) =
          (j : ℝ) * (a : ℝ) * (f T : ℝ) - (j : ℝ) * (b : ℝ) * (g T : ℝ) := by
        dsimp only [c]
        calc ((a : ℝ) / (b : ℝ) - (g T : ℝ) / (f T : ℝ)) * ((j : ℝ) * (b : ℝ) * (f T : ℝ))
            = (j : ℝ) * ((a : ℝ) / (b : ℝ) * (b : ℝ)) * (f T : ℝ) -
              (j : ℝ) * (b : ℝ) * ((g T : ℝ) / (f T : ℝ) * (f T : ℝ)) := by ring
          _ = (j : ℝ) * (a : ℝ) * (f T : ℝ) - (j : ℝ) * (b : ℝ) * (g T : ℝ) := by
              rw [div_mul_cancel₀ _ (ne_of_gt hb0), div_mul_cancel₀ _ (ne_of_gt hf_pos)]
      have hbf_pos : (0 : ℝ) < (b : ℝ) * (f T : ℝ) := mul_pos hb0 hf_pos
      have hrhs : (b : ℝ) * (f T : ℝ) ≤ ε * ((j : ℝ) * (b : ℝ) * (f T : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hjeps (le_of_lt hbf_pos)
        have heq : ((j : ℝ) * ε) * ((b : ℝ) * (f T : ℝ)) = ε * ((j : ℝ) * (b : ℝ) * (f T : ℝ)) := by ring
        linarith
      linarith
  · intro T _hT
    dsimp only [o]
    split_ifs with hf0
    · rw [hf0, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg (g T)
    · have hf_pos : (0 : ℝ) < (f T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf0)
      have hmax : c - (g T : ℝ) / (f T : ℝ) ≤ max 0 (c - (g T : ℝ) / (f T : ℝ)) := le_max_right _ _
      have hsub : c - max 0 (c - (g T : ℝ) / (f T : ℝ)) ≤ (g T : ℝ) / (f T : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_right hsub (le_of_lt hf_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hf_pos)] at hm

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2.H1 := by
  unfold OMA.R_riemannZeta_simple_prop_lt_R2.H1
  exact exists_littleO_of_ratio_bound _ _ _
