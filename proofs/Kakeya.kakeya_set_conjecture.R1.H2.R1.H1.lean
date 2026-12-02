import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1
import Mathlib

namespace OMA.KakeyaR1H2R1H1

open Finset Metric
open scoped ENNReal

private lemma tsum_le_even_add_odd (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) ≤ (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hle : ∑ k ∈ Finset.range N, f k ≤ ∑ k ∈ Finset.range (2 * N), f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => zero_le _)
  have hsplit : ∑ k ∈ Finset.range (2 * N), f k =
      (∑ j ∈ Finset.range N, f (2 * j)) + (∑ j ∈ Finset.range N, f (2 * j + 1)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [add_assoc, add_left_comm, add_comm]
  calc ∑ k ∈ Finset.range N, f k
      ≤ ∑ k ∈ Finset.range (2 * N), f k := hle
    _ = (∑ j ∈ Finset.range N, f (2 * j)) + (∑ j ∈ Finset.range N, f (2 * j + 1)) := hsplit
    _ ≤ (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) :=
        add_le_add (ENNReal.sum_le_tsum _) (ENNReal.sum_le_tsum _)

private lemma sum_geom_le {m : ℝ} (hm0 : 0 ≤ m) (hmhalf : m ≤ 1 / 2) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, m ^ (k + 1) ≤ 2 * m * (1 - m ^ N)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_geom_le hm0 hmhalf N
    have hprod : 0 ≤ (1 - 2 * m) * m ^ (N + 1) :=
      mul_nonneg (by linarith) (pow_nonneg hm0 (N + 1))
    have heq : 2 * m * (1 - m ^ N) + m ^ (N + 1) + (1 - 2 * m) * m ^ (N + 1) =
        2 * m * (1 - m ^ (N + 1)) := by
      rw [pow_succ']
      ring
    linarith

private lemma sum_ofReal_range {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal (g k) =
      ENNReal.ofReal (∑ k ∈ Finset.range N, g k)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_ofReal_range hg N,
      ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => hg k) (hg N)]

private lemma pow_le_one_of_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ k : ℕ, a ^ k ≤ 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ']
    have ih := pow_le_one_of_le_one ha0 ha1 k
    nlinarith

end OMA.KakeyaR1H2R1H1

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1 := by
  classical
  intro hpos n hn F hF s hs hsn
  obtain ⟨ε, hε, hcov_pos⟩ := hpos hn F hF s hs hsn
  refine ⟨ENNReal.ofReal (ε / 2), ENNReal.ofReal_pos.mpr (by linarith), ?_⟩
  intro x r Z hZ hcov hr
  haveI : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨0⟩
  obtain ⟨z, hz⟩ := (Set.countable_iff_exists_subset_range).mp hZ
  let m : ℝ := min (1 / 2) (ε / 8)
  have hm_pos : 0 < m := lt_min (by norm_num) (by linarith)
  have hm_half : m ≤ 1 / 2 := min_le_left _ _
  have hm_eps : m ≤ ε / 8 := min_le_right _ _
  have hm_le1 : m ≤ 1 := by linarith
  let a : ℝ := m ^ s⁻¹
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hm_pos s⁻¹
  have ha_le1 : a ≤ 1 := Real.rpow_le_one hm_pos.le hm_le1 (inv_nonneg.mpr hs.le)
  have ha_pow_s : a ^ s = m := by
    dsimp [a]
    rw [← Real.rpow_mul hm_pos.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  let δ : ℕ → ℝ := fun k => a ^ (k + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => pow_pos ha_pos (k + 1)
  have hδ_le1 : ∀ k : ℕ, δ k ≤ 1 := fun k =>
    OMA.KakeyaR1H2R1H1.pow_le_one_of_le_one ha_pos.le ha_le1 (k + 1)
  have hδ_rpow : ∀ k : ℕ, ENNReal.ofReal (δ k) ^ s = ENNReal.ofReal (m ^ (k + 1)) := by
    intro k
    rw [ENNReal.ofReal_rpow_of_pos (hδ_pos k)]
    congr 1
    dsimp [δ]
    rw [← Real.rpow_natCast a (k + 1), ← Real.rpow_mul ha_pos.le,
      mul_comm ((k + 1 : ℕ) : ℝ) s, Real.rpow_mul ha_pos.le, ha_pow_s, Real.rpow_natCast]
  have hδ_tsum : (∑' k : ℕ, ENNReal.ofReal (δ k) ^ s) ≤ ENNReal.ofReal (ε / 4) := by
    simp_rw [hδ_rpow]
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [OMA.KakeyaR1H2R1H1.sum_ofReal_range (fun k => pow_nonneg hm_pos.le (k + 1)) N]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := OMA.KakeyaR1H2R1H1.sum_geom_le hm_pos.le hm_half N
    have h2 : 0 ≤ m ^ N := pow_nonneg hm_pos.le N
    nlinarith
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun k => if k % 2 = 0 then x (k / 2) else z (k / 2)
  let r' : ℕ → ℝ := fun k =>
    if k % 2 = 0 then (if 0 < r (k / 2) then r (k / 2) else δ (k / 2)) else δ (k / 2)
  have hr' : ∀ k : ℕ, 0 < r' k ∧ r' k ≤ 1 := by
    intro k
    dsimp [r']
    split_ifs with hmod hpos_r
    · exact ⟨hpos_r, (hr (k / 2)).2⟩
    · exact ⟨hδ_pos (k / 2), hδ_le1 (k / 2)⟩
    · exact ⟨hδ_pos (k / 2), hδ_le1 (k / 2)⟩
  have hcov' : F ⊆ ⋃ k : ℕ, Metric.ball (x' k) (r' k) := by
    intro p hp
    rcases hcov hp with hpZ | hpB
    · obtain ⟨j, hj⟩ := hz hpZ
      refine Set.mem_iUnion.mpr ⟨2 * j + 1, ?_⟩
      have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      dsimp [x', r']
      rw [if_neg hmod, if_neg hmod, hdiv, ← hj]
      exact Metric.mem_ball_self (hδ_pos j)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpB
      have hrj_pos : 0 < r j := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hj)
      refine Set.mem_iUnion.mpr ⟨2 * j, ?_⟩
      have hmod : (2 * j) % 2 = 0 := by omega
      have hdiv : (2 * j) / 2 = j := by omega
      dsimp [x', r']
      rw [if_pos hmod, if_pos hmod, hdiv, if_pos hrj_pos]
      exact hj
  have hlb := hcov_pos x' r' hcov' hr'
  have hsplit := OMA.KakeyaR1H2R1H1.tsum_le_even_add_odd (fun k => ENNReal.ofReal (r' k) ^ s)
  have heven : (∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s) ≤
      (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) := by
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    have hmod : (2 * j) % 2 = 0 := by omega
    have hdiv : (2 * j) / 2 = j := by omega
    dsimp [r']
    rw [if_pos hmod, hdiv]
    split_ifs
    · simpa using add_le_add (le_rfl : ENNReal.ofReal (r j) ^ s ≤ _)
        (zero_le (ENNReal.ofReal (δ j) ^ s))
    · simpa using add_le_add (zero_le (ENNReal.ofReal (r j) ^ s))
        (le_rfl : ENNReal.ofReal (δ j) ^ s ≤ _)
  have hodd : (∑' j : ℕ, ENNReal.ofReal (r' (2 * j + 1)) ^ s) =
      ∑' j : ℕ, ENNReal.ofReal (δ j) ^ s := by
    congr 1
    ext j
    have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    dsimp [r']
    rw [if_neg hmod, hdiv]
  have hchain : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) ≤
      (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
    have heps : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    have heps4 : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) = ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    calc ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)
        = ENNReal.ofReal ε := heps
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (r' k) ^ s := hlb
      _ ≤ (∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s) +
            (∑' j : ℕ, ENNReal.ofReal (r' (2 * j + 1)) ^ s) := hsplit
      _ ≤ ((∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s)) +
            (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) := by
            rw [hodd]
            exact add_le_add heven le_rfl
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) +
            ((∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) + (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s)) :=
            add_assoc _ _ _
      _ ≤ (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) +
            (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) :=
            add_le_add le_rfl (add_le_add hδ_tsum hδ_tsum)
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by rw [heps4]
  exact ENNReal.le_of_add_le_add_right (by simp) hchain
