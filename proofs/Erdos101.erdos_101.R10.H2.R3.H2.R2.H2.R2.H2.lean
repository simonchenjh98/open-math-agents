import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2

namespace OMA.Erdos101_H2_Proof
open Finset
open scoped Classical

private lemma cs_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (∑ i ∈ s, ∑ _j ∈ s, f i ^ 2) - 2 * ∑ i ∈ s, ∑ j ∈ s, f i * f j +
      (∑ _i ∈ s, ∑ j ∈ s, f j ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hm : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have h2 : (∑ i ∈ s, ∑ _j ∈ s, f i ^ 2) = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have h3 : (∑ _i ∈ s, ∑ j ∈ s, f j ^ 2) = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : ∑ i ∈ s, ∑ j ∈ s, f i * f j = (∑ i ∈ s, f i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  linarith

private theorem main_H2 : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H2 := by
  intro δ hδ
  refine ⟨δ ^ 4, pow_pos hδ 4, ?_⟩
  intro U E hsub hE
  by_cases hU : U.card = 0
  · rw [hU]
    simp
  have hn : (0 : ℝ) < (U.card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hU
  have hE_eq : E = (U ×ˢ U).filter (fun e => e ∈ E) := by
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
  have hsum_deg_nat : ∑ u ∈ U, (U.filter (fun v => (u, v) ∈ E)).card = E.card := by
    rw [hE_eq, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]
  have hsum_codeg_nat :
      ∑ p ∈ U ×ˢ U, (U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card =
      ∑ u ∈ U, (U.filter (fun v => (u, v) ∈ E)).card ^ 2 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_product, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    by_cases h1 : (u, v₁) ∈ E <;> by_cases h2 : (u, v₂) ∈ E <;> simp [h1, h2]
  have hsum_quad_nat :
      (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q =>
        (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧
        (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E)).card =
      ∑ p ∈ U ×ˢ U, (U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_product, Finset.card_filter, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
    by_cases h1 : (u₁, p.1) ∈ E <;> by_cases h2 : (u₁, p.2) ∈ E <;>
      by_cases h3 : (u₂, p.1) ∈ E <;> by_cases h4 : (u₂, p.2) ∈ E <;>
      simp [h1, h2, h3, h4]
  let S₁ : ℝ := ∑ u ∈ U, ((U.filter (fun v => (u, v) ∈ E)).card : ℝ)
  let S₂ : ℝ := ∑ u ∈ U, ((U.filter (fun v => (u, v) ∈ E)).card : ℝ) ^ 2
  let Q : ℝ := ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q =>
      (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧
      (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E)).card : ℝ)
  have hS1_eq : S₁ = (E.card : ℝ) := by
    dsimp only [S₁]
    exact_mod_cast hsum_deg_nat
  have hS1_ge : δ * (U.card : ℝ) ^ 2 ≤ S₁ := by
    rw [hS1_eq]
    exact hE
  have hcs1 : S₁ ^ 2 ≤ (U.card : ℝ) * S₂ :=
    cs_sum_sq U (fun u => ((U.filter (fun v => (u, v) ∈ E)).card : ℝ))
  have hS1_sq : (δ * (U.card : ℝ) ^ 2) ^ 2 ≤ S₁ ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (by positivity) hS1_ge
  have hmul1 : (U.card : ℝ) * (δ ^ 2 * (U.card : ℝ) ^ 3) ≤ (U.card : ℝ) * S₂ := by
    have heq : (δ * (U.card : ℝ) ^ 2) ^ 2 = (U.card : ℝ) * (δ ^ 2 * (U.card : ℝ) ^ 3) := by ring
    linarith
  have hS2_ge : δ ^ 2 * (U.card : ℝ) ^ 3 ≤ S₂ :=
    le_of_mul_le_mul_left hmul1 hn
  have hS2_eq : ∑ p ∈ U ×ˢ U,
      ((U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card : ℝ) = S₂ := by
    dsimp only [S₂]
    exact_mod_cast hsum_codeg_nat
  have hQ_eq : ∑ p ∈ U ×ˢ U,
      ((U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card : ℝ) ^ 2 = Q := by
    dsimp only [Q]
    exact_mod_cast hsum_quad_nat.symm
  have hcs2_raw :=
    cs_sum_sq (U ×ˢ U) (fun p => ((U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card : ℝ))
  rw [hS2_eq, hQ_eq, Finset.card_product, Nat.cast_mul, ← sq] at hcs2_raw
  have hS2_sq : (δ ^ 2 * (U.card : ℝ) ^ 3) ^ 2 ≤ S₂ ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (by positivity) hS2_ge
  have hmul2 : (U.card : ℝ) ^ 2 * (δ ^ 4 * (U.card : ℝ) ^ 4) ≤ (U.card : ℝ) ^ 2 * Q := by
    have heq : (δ ^ 2 * (U.card : ℝ) ^ 3) ^ 2 =
        (U.card : ℝ) ^ 2 * (δ ^ 4 * (U.card : ℝ) ^ 4) := by ring
    linarith
  exact le_of_mul_le_mul_left hmul2 (pow_pos hn 2)

end OMA.Erdos101_H2_Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H2 :=
  OMA.Erdos101_H2_Proof.main_H2
