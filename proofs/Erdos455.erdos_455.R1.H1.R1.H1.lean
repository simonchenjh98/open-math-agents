import OMAReductions.R_Erdos455_erdos_455_R1_H1_R1
import Mathlib

-- Step Erdos455.erdos_455.R1.H1.R1.H1: hypothesis H1 of reduction Erdos455.erdos_455.R1.H1.R1
-- Credit: @simonchenjh98

private lemma sum_pow_two_range_lt : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := sum_pow_two_range_lt n
      rw [Finset.sum_range_succ, pow_succ]
      omega

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H1_R1.H1 := by
  intro S hS ε hε
  let m : ℕ := Nat.ceil (4 / ε) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h4_le : 4 ≤ ε * (m : ℝ) := by
    have hc : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have hm_ge : 4 / ε ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (4 / ε) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_succ (Nat.ceil (4 / ε))
      linarith
    have hm_mul := mul_le_mul_of_nonneg_right hm_ge (le_of_lt hε)
    rw [div_mul_cancel₀ 4 (ne_of_gt hε)] at hm_mul
    linarith
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hS m hm_pos)
  let D₀ : ℕ := max (Nat.ceil ((2 * (2 ^ K : ℝ)) / ε) + 1) (2 ^ K + 1)
  rw [Filter.eventually_atTop]
  refine ⟨D₀, fun D hD => ?_⟩
  have hD_ge_pow : 2 ^ K + 1 ≤ D := le_trans (le_max_right _ _) hD
  have hD_ge_ceil : Nat.ceil ((2 * (2 ^ K : ℝ)) / ε) + 1 ≤ D := le_trans (le_max_left _ _) hD
  classical
  let A : Finset ℕ := (Finset.range (D + 1)).filter (· ∈ S)
  have hA_eq : (A : Set ℕ) = {v : ℕ | v ≤ D ∧ v ∈ S} := by
    ext v
    simp [A, Nat.lt_succ_iff]
  have hA_ncard : {v : ℕ | v ≤ D ∧ v ∈ S}.ncard = A.card := by
    rw [← hA_eq, Set.ncard_coe_finset]
  let L : ℕ := Nat.log 2 D
  have hD_pos : 0 < D := by
    have : 0 < 2 ^ K := pow_pos (by norm_num) K
    omega
  have hpowL_le : 2 ^ L ≤ D := Nat.pow_log_le_self 2 (by omega)
  have hKL : K ≤ L := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ K ≤ D)
  let block : ℕ → Finset ℕ := fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ S)
  have hA_sub : A ⊆ Finset.range (2 ^ K) ∪ (Finset.Icc K L).biUnion block := by
    intro v hv
    have hv_le : v ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
    have hv_S : v ∈ S := (Finset.mem_filter.mp hv).2
    by_cases hv_lt : v < 2 ^ K
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hv_lt)
    · push_neg at hv_lt
      refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 v, ?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by norm_num : 1 < 2) hv_lt,
          Nat.log_mono_right hv_le⟩
      · have hv_pos : v ≠ 0 := by
          have : 0 < 2 ^ K := pow_pos (by norm_num) K
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨Nat.pow_log_le_self 2 hv_pos, Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v⟩, hv_S⟩
  have hA_card : A.card ≤ 2 ^ K + ∑ k ∈ Finset.Icc K L, (block k).card := by
    calc A.card
        ≤ (Finset.range (2 ^ K) ∪ (Finset.Icc K L).biUnion block).card := Finset.card_le_card hA_sub
      _ ≤ (Finset.range (2 ^ K)).card + ((Finset.Icc K L).biUnion block).card :=
          Finset.card_union_le _ _
      _ ≤ 2 ^ K + ∑ k ∈ Finset.Icc K L, (block k).card := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hblock_bound : ∀ k ∈ Finset.Icc K L, m * (block k).card ≤ 2 ^ k := by
    intro k hk
    have hk_ge : K ≤ k := (Finset.mem_Icc.mp hk).1
    have hbk_eq : (block k : Set ℕ) = {v : ℕ | v ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) ∧ v ∈ S} := by
      ext v
      simp [block, Finset.mem_Ico, Set.mem_Ico]
    have hbk_card : (block k).card = {v : ℕ | v ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) ∧ v ∈ S}.ncard := by
      rw [← hbk_eq, Set.ncard_coe_finset]
    rw [hbk_card]
    exact hK k hk_ge
  have hsum_bound : m * ∑ k ∈ Finset.Icc K L, (block k).card ≤ 2 * D := by
    have h1 : m * ∑ k ∈ Finset.Icc K L, (block k).card ≤ ∑ k ∈ Finset.Icc K L, 2 ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hblock_bound
    have hsub_range : Finset.Icc K L ⊆ Finset.range (L + 1) := by
      intro k hk
      rw [Finset.mem_range]
      have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
      omega
    have h2 : ∑ k ∈ Finset.Icc K L, 2 ^ k ≤ ∑ k ∈ Finset.range (L + 1), 2 ^ k := by
      have hs : ∑ k ∈ Finset.range (L + 1) \ Finset.Icc K L, 2 ^ k +
          ∑ k ∈ Finset.Icc K L, 2 ^ k = ∑ k ∈ Finset.range (L + 1), 2 ^ k :=
        Finset.sum_sdiff hsub_range
      omega
    have h3 : ∑ k ∈ Finset.range (L + 1), 2 ^ k < 2 ^ (L + 1) := sum_pow_two_range_lt (L + 1)
    have h4 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    omega
  have hnat_bound : m * A.card ≤ m * 2 ^ K + 2 * D := by
    have h1 : m * A.card ≤ m * (2 ^ K + ∑ k ∈ Finset.Icc K L, (block k).card) :=
      Nat.mul_le_mul_left m hA_card
    rw [Nat.mul_add] at h1
    omega
  rw [hA_ncard]
  have hreal_bound : (m : ℝ) * (A.card : ℝ) ≤ (m : ℝ) * (2 ^ K : ℝ) + 2 * (D : ℝ) := by
    have hc : ((m * A.card : ℕ) : ℝ) ≤ ((m * 2 ^ K + 2 * D : ℕ) : ℝ) := Nat.cast_le.mpr hnat_bound
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have h2K_bound : 2 * (2 ^ K : ℝ) ≤ ε * (D : ℝ) := by
    have hc : (2 * (2 ^ K : ℝ)) / ε ≤ (Nat.ceil ((2 * (2 ^ K : ℝ)) / ε) : ℝ) := Nat.le_ceil _
    have hD_ge : (2 * (2 ^ K : ℝ)) / ε ≤ (D : ℝ) := by
      have h1 : (Nat.ceil ((2 * (2 ^ K : ℝ)) / ε) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hD_ge_ceil
      linarith
    have hm_mul := mul_le_mul_of_nonneg_right hD_ge (le_of_lt hε)
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hm_mul
    linarith
  have hterm1 : (m : ℝ) * (2 ^ K : ℝ) ≤ (m : ℝ) * ((ε / 2) * (D : ℝ)) := by
    have h1 : (2 ^ K : ℝ) ≤ (ε / 2) * (D : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos_real)
  have hterm2 : 2 * (D : ℝ) ≤ (m : ℝ) * ((ε / 2) * (D : ℝ)) := by
    have h1 : (2 : ℝ) ≤ (m : ℝ) * (ε / 2) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg D)
    have hring : (m : ℝ) * (ε / 2) * (D : ℝ) = (m : ℝ) * ((ε / 2) * (D : ℝ)) := by ring
    linarith
  have hcomb : (m : ℝ) * (A.card : ℝ) ≤ (m : ℝ) * (ε * (D : ℝ)) := by
    have hring : (m : ℝ) * ((ε / 2) * (D : ℝ)) + (m : ℝ) * ((ε / 2) * (D : ℝ)) =
        (m : ℝ) * (ε * (D : ℝ)) := by ring
    linarith
  exact le_of_mul_le_mul_left hcomb hm_pos_real
