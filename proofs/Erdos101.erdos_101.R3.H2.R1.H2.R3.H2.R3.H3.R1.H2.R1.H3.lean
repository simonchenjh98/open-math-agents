import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

open EuclideanGeometry Finset
open scoped BigOperators EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1.H3 := by
  intro η hη
  refine ⟨η ^ 2 / 4, by positivity, Nat.ceil (2 / η ^ 2) + 1, ?_⟩
  intro n X Y E hNn hXn hYn hEsub hEcard
  set κ : ℝ := η ^ 2 / 4
  have hη2_pos : (0 : ℝ) < η ^ 2 := by positivity
  have hn_gt : 2 / η ^ 2 < (n : ℝ) := by
    have h1 : 2 / η ^ 2 ≤ (Nat.ceil (2 / η ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / η ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hNn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h2 : (0 : ℝ) < 2 / η ^ 2 := by positivity
    linarith
  have h2_le : (2 : ℝ) ≤ η ^ 2 * (n : ℝ) := by
    have hlt := (div_lt_iff₀ hη2_pos).mp hn_gt
    linarith
  let d : ℝ² → ℕ := fun t => (X.filter (fun x => (x, t) ∈ E)).card
  let cn : ℝ² × ℝ² → ℕ := fun c => (Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card
  let P : Finset (ℝ² × ℝ²) := (X ×ˢ X).filter (fun c => c.1 ≠ c.2)
  let H : Finset (ℝ² × ℝ²) := (X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ κ * (n : ℝ) ≤ (cn c : ℝ))
  let L : Finset (ℝ² × ℝ²) := P.filter (fun c => ¬ (κ * (n : ℝ) ≤ (cn c : ℝ)))
  have hH_eq : H = P.filter (fun c => κ * (n : ℝ) ≤ (cn c : ℝ)) := by
    ext c
    simp only [H, P, Finset.mem_filter, and_assoc]
  have hsum_d : ∑ t ∈ Y, d t = E.card := by
    calc ∑ t ∈ Y, d t
        = ∑ t ∈ Y, ∑ x ∈ X, (if (x, t) ∈ E then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro t _
          exact Finset.card_filter _ _
      _ = ∑ x ∈ X, ∑ t ∈ Y, (if (x, t) ∈ E then 1 else 0) := Finset.sum_comm
      _ = ∑ z ∈ X ×ˢ Y, (if z ∈ E then 1 else 0) := by rw [Finset.sum_product]
      _ = ((X ×ˢ Y).filter (fun z => z ∈ E)).card := (Finset.card_filter _ _).symm
      _ = E.card := by
          congr 1
          ext z
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hEsub h, h⟩⟩
  have hsum_cn_nat : ∑ c ∈ P, cn c + E.card = ∑ t ∈ Y, d t ^ 2 := by
    have h1 : ∑ c ∈ P, cn c = ∑ t ∈ Y, (P.filter (fun c => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card := by
      calc ∑ c ∈ P, cn c
          = ∑ c ∈ P, ∑ t ∈ Y, (if (c.1, t) ∈ E ∧ (c.2, t) ∈ E then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro c _
            exact Finset.card_filter _ _
        _ = ∑ t ∈ Y, ∑ c ∈ P, (if (c.1, t) ∈ E ∧ (c.2, t) ∈ E then 1 else 0) := Finset.sum_comm
        _ = ∑ t ∈ Y, (P.filter (fun c => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card := by
            apply Finset.sum_congr rfl
            intro t _
            exact (Finset.card_filter _ _).symm
    rw [h1, ← hsum_d, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    let Xt : Finset ℝ² := X.filter (fun x => (x, t) ∈ E)
    have hdiag : ((Xt ×ˢ Xt).filter (fun c => c.1 = c.2)).card = d t := by
      refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
      · intro c hc
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1' := (Finset.mem_filter.mp hc₁).2
        have h2' := (Finset.mem_filter.mp hc₂).2
        exact Prod.ext heq (h1'.symm.trans (heq.trans h2'))
      · intro x hx
        refine ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hoff : (Xt ×ˢ Xt).filter (fun c => ¬ (c.1 = c.2)) =
        P.filter (fun c => (c.1, t) ∈ E ∧ (c.2, t) ∈ E) := by
      ext c
      simp only [Xt, P, Finset.mem_filter, Finset.mem_product]
      tauto
    have hsplit := Finset.card_filter_add_card_filter_not (Xt ×ˢ Xt) (fun c => c.1 = c.2)
    rw [hdiag, hoff, Finset.card_product] at hsplit
    have hsq : d t ^ 2 = Xt.card * Xt.card := by simp [d, Xt, sq]
    omega
  have hsum_dR : ∑ t ∈ Y, (d t : ℝ) = (E.card : ℝ) := by
    have hc : ((∑ t ∈ Y, d t : ℕ) : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_d
    simpa only [Nat.cast_sum] using hc
  have hcs : (E.card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
    have h1 : (∑ t ∈ Y, (d t : ℝ)) ^ 2 ≤ (Y.card : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 :=
      Finset.sq_sum_le_card_mul_sum_sq
    rw [hsum_dR] at h1
    have hYnR : (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hYn
    have hsum_nn : 0 ≤ ∑ t ∈ Y, (d t : ℝ) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hYnR hsum_nn)
  have hsum_sq : η ^ 2 * (n : ℝ) ^ 3 ≤ ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
    have hsq_le : (η * (n : ℝ) ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEcard 2
    have hmul : (η ^ 2 * (n : ℝ) ^ 3) * (n : ℝ) ≤ (∑ t ∈ Y, (d t : ℝ) ^ 2) * (n : ℝ) := by
      have hring : (η ^ 2 * (n : ℝ) ^ 3) * (n : ℝ) = (η * (n : ℝ) ^ 2) ^ 2 := by ring
      have hcomm : (n : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 = (∑ t ∈ Y, (d t : ℝ) ^ 2) * (n : ℝ) := mul_comm _ _
      linarith
    exact le_of_mul_le_mul_right hmul hn_pos
  have hE_le : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : E.card ≤ n * n := by
      calc E.card ≤ (X ×ˢ Y).card := Finset.card_le_card hEsub
        _ = X.card * Y.card := Finset.card_product X Y
        _ ≤ n * n := Nat.mul_le_mul hXn hYn
    have hleR : (E.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hle
    linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
  have hsum_cnR : ∑ c ∈ P, (cn c : ℝ) + (E.card : ℝ) = ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
    have hc : ((∑ c ∈ P, cn c + E.card : ℕ) : ℝ) = ((∑ t ∈ Y, d t ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum_cn_nat
    simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow] using hc
  have hP_sum : (η ^ 2 / 2) * (n : ℝ) ^ 3 ≤ ∑ c ∈ P, (cn c : ℝ) := by
    have hn2_le : (n : ℝ) ^ 2 ≤ (η ^ 2 / 2) * (n : ℝ) ^ 3 := by
      have h : (2 : ℝ) * (n : ℝ) ^ 2 ≤ (η ^ 2 * (n : ℝ)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h2_le (sq_nonneg _)
      have hring : (η ^ 2 * (n : ℝ)) * (n : ℝ) ^ 2 = 2 * ((η ^ 2 / 2) * (n : ℝ) ^ 3) := by ring
      linarith
    have hsplit2 : η ^ 2 * (n : ℝ) ^ 3 = 2 * ((η ^ 2 / 2) * (n : ℝ) ^ 3) := by ring
    linarith
  have hsplitP : ∑ c ∈ H, (cn c : ℝ) + ∑ c ∈ L, (cn c : ℝ) = ∑ c ∈ P, (cn c : ℝ) := by
    rw [hH_eq]
    exact Finset.sum_filter_add_sum_filter_not P (fun c => κ * (n : ℝ) ≤ (cn c : ℝ)) (fun c => (cn c : ℝ))
  have hL_sum : ∑ c ∈ L, (cn c : ℝ) ≤ (η ^ 2 / 4) * (n : ℝ) ^ 3 := by
    have h1 : ∑ c ∈ L, (cn c : ℝ) ≤ ∑ _c ∈ L, (κ * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro c hc
      have hnc : ¬ (κ * (n : ℝ) ≤ (cn c : ℝ)) := (Finset.mem_filter.mp hc).2
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hLcard : (L.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : L.card ≤ n * n := by
        calc L.card ≤ P.card := Finset.card_filter_le P _
          _ ≤ (X ×ˢ X).card := Finset.card_filter_le (X ×ˢ X) _
          _ = X.card * X.card := Finset.card_product X X
          _ ≤ n * n := Nat.mul_le_mul hXn hXn
      have hleR : (L.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hle
      linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
    have h2 : (L.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) ^ 2 * (κ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hLcard (by positivity)
    have h3 : (n : ℝ) ^ 2 * (κ * (n : ℝ)) = (η ^ 2 / 4) * (n : ℝ) ^ 3 := by
      dsimp only [κ]
      ring
    linarith
  have hH_sum : κ * (n : ℝ) ^ 3 ≤ ∑ c ∈ H, (cn c : ℝ) := by
    have hhalf : (η ^ 2 / 2) * (n : ℝ) ^ 3 = 2 * ((η ^ 2 / 4) * (n : ℝ) ^ 3) := by ring
    dsimp only [κ]
    linarith
  have hH_upper : ∑ c ∈ H, (cn c : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    have h1 : ∑ c ∈ H, (cn c : ℝ) ≤ ∑ _c ∈ H, (n : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      have hle : cn c ≤ n := le_trans (Finset.card_filter_le Y _) hYn
      exact_mod_cast hle
    simpa only [Finset.sum_const, nsmul_eq_mul] using h1
  have hfinal : (κ * (n : ℝ) ^ 2) * (n : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    have hring : (κ * (n : ℝ) ^ 2) * (n : ℝ) = κ * (n : ℝ) ^ 3 := by ring
    linarith
  exact le_of_mul_le_mul_right hfinal hn_pos
