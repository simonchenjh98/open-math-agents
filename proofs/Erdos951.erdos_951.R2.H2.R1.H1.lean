import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1
import Mathlib

-- Step Erdos951.erdos_951.R2.H2.R1.H1: hypothesis H1 of reduction Erdos951.erdos_951.R2.H2.R1
-- Credit: @simonchenjh98

private lemma rat_between_of_nonneg {x u : ℝ} (hx : 0 ≤ x) (hxu : x < u) :
    ∃ y : ℚ, x < (y : ℝ) ∧ (y : ℝ) < u := by
  let q : ℕ := Nat.ceil (1 / (u - x)) + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hux : 0 < u - x := sub_pos.mpr hxu
  have hq_gt : 1 / (u - x) < (q : ℝ) := by
    have hc : 1 / (u - x) ≤ (Nat.ceil (1 / (u - x)) : ℝ) := Nat.le_ceil _
    have h1 : (Nat.ceil (1 / (u - x)) : ℝ) + 1 = (q : ℝ) := by simp [q]
    linarith
  have h1_lt : 1 < (q : ℝ) * (u - x) := by
    have hm := mul_lt_mul_of_pos_right hq_gt hux
    rwa [div_mul_cancel₀ 1 (ne_of_gt hux)] at hm
  let p : ℕ := ⌊(q : ℝ) * x⌋₊ + 1
  have hcast : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (p : ℝ) / (q : ℝ) := by
    push_cast
    rfl
  refine ⟨(p : ℚ) / (q : ℚ), ?_, ?_⟩
  · rw [hcast]
    have hlt : (q : ℝ) * x < (p : ℝ) := by
      have h1 : (q : ℝ) * x < (⌊(q : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (⌊(q : ℝ) * x⌋₊ : ℝ) + 1 = (p : ℝ) := by simp [p]
      linarith
    have hmul : x * (q : ℝ) < ((p : ℝ) / (q : ℝ)) * (q : ℝ) := by
      rw [div_mul_cancel₀ _ hq_ne]
      linarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hq_pos)
  · rw [hcast]
    have hle : (⌊(q : ℝ) * x⌋₊ : ℝ) ≤ (q : ℝ) * x := Nat.floor_le (mul_nonneg (le_of_lt hq_pos) hx)
    have hp_le : (p : ℝ) ≤ (q : ℝ) * x + 1 := by
      have h2 : (⌊(q : ℝ) * x⌋₊ : ℝ) + 1 = (p : ℝ) := by simp [p]
      linarith
    have hmul : ((p : ℝ) / (q : ℝ)) * (q : ℝ) < u * (q : ℝ) := by
      rw [div_mul_cancel₀ _ hq_ne]
      linarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hq_pos)

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R2_H2_R1.H1 := by
  intro a P F ha hq
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp hq
  rw [Filter.eventually_atTop]
  refine ⟨max (y₀ : ℝ) 0, fun x hx hex => ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_right (y₀ : ℝ) 0) hx
  have hxy0 : (y₀ : ℝ) ≤ x := le_trans (le_max_left (y₀ : ℝ) 0) hx
  by_cases hbdd : ∃ j : ℕ, x < a j
  · classical
    let j₀ : ℕ := Nat.find hbdd
    have hj₀ : x < a j₀ := Nat.find_spec hbdd
    have hlt_floor : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hlt_min : x < min ((⌊x⌋₊ : ℝ) + 1) (a j₀) := lt_min hlt_floor hj₀
    obtain ⟨y, hxy, hy_lt⟩ := rat_between_of_nonneg hx0 hlt_min
    have hy₀_le : y₀ ≤ y := Rat.cast_le.mp (le_trans hxy0 (le_of_lt hxy))
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := le_trans hx0 (le_of_lt hxy)
    have hfloor_eq : ⌊(y : ℝ)⌋₊ = ⌊x⌋₊ := by
      rw [Nat.floor_eq_iff hy0]
      exact ⟨le_trans (Nat.floor_le hx0) (le_of_lt hxy), lt_of_lt_of_le hy_lt (min_le_left _ _)⟩
    have hset_eq : {i : ℕ | a i ≤ x} = {i : ℕ | a i ≤ (y : ℝ)} := by
      ext i
      constructor
      · intro hi
        exact le_trans hi (le_of_lt hxy)
      · intro hi
        by_contra hlt
        push_neg at hlt
        have hle_j : j₀ ≤ i := Nat.find_min' hbdd hlt
        have ha_le : a j₀ ≤ a i := ha.monotone hle_j
        have hy_lt_aj : (y : ℝ) < a j₀ := lt_of_lt_of_le hy_lt (min_le_right _ _)
        linarith
    have hex_y : ∃ i : ℕ, a i ≤ (y : ℝ) ∧ P ⌊(y : ℝ)⌋₊ i := by
      obtain ⟨i, hai, hPi⟩ := hex
      exact ⟨i, le_trans hai (le_of_lt hxy), by rwa [hfloor_eq]⟩
    have hres := hy₀ y hy₀_le hex_y
    rwa [hfloor_eq, ← hset_eq] at hres
  · push_neg at hbdd
    have huniv : {i : ℕ | a i ≤ x} = Set.univ := by
      ext i
      simp [hbdd i]
    rw [huniv, Set.Infinite.ncard Set.infinite_univ]
    exact Nat.zero_le _
