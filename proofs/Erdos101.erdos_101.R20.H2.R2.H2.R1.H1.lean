import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2_H2_R1

namespace OMA.P_Erdos101_R20_R1_H1

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1
open scoped BigOperators Classical

theorem main_H1 : OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.H1 := by
  intro θ hθ
  refine ⟨θ ^ 2, by positivity, max 2 (⌈2 / θ⌉₊ + 1), ?_⟩
  intro U hUN _hnc hdeg
  have hU2 : 2 ≤ U.card := (le_max_left _ _).trans hUN
  have hUceil : ⌈2 / θ⌉₊ + 1 ≤ U.card := (le_max_right _ _).trans hUN
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le_θU : (2 : ℝ) ≤ θ * (U.card : ℝ) := by
    have h1 : (2 : ℝ) / θ ≤ (U.card : ℝ) := by
      calc (2 : ℝ) / θ ≤ (⌈2 / θ⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (U.card : ℝ) := by exact_mod_cast (show ⌈2 / θ⌉₊ ≤ U.card by omega)
    have h2 := (div_le_iff₀ hθ).mp h1
    linarith
  let hfin := four_lines_finite U
  let B : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun _ => hfin.mem_toFinset
  let A : ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun p => B.filter (fun L => p ∈ L)
  have hA_deg : ∀ p ∈ U, θ * (U.card : ℝ) ≤ ((A p).card : ℝ) := by
    intro p hp
    have hset : ((A p : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
        {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L} := by
      ext L
      simp only [A, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq, hB_iff]
    have hncard : ({L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).ncard = (A p).card := by
      rw [← hset, Set.ncard_coe_finset]
    rw [← hncard]
    exact hdeg p hp
  let T : ℝ² → ℝ² → Finset ℝ² := fun u v => U.filter fun x =>
    x ≠ u ∧ x ≠ v ∧
    line[ℝ, u, x] ∈ B ∧ line[ℝ, v, x] ∈ B ∧
    line[ℝ, u, x] ≠ line[ℝ, v, x]
  let W : ℝ² → Finset (ℝ² × ℝ²) := fun x => U.offDiag.filter fun uv =>
    x ≠ uv.1 ∧ x ≠ uv.2 ∧
    line[ℝ, uv.1, x] ∈ B ∧ line[ℝ, uv.2, x] ∈ B ∧
    line[ℝ, uv.1, x] ≠ line[ℝ, uv.2, x]
  have hdouble : ∑ uv ∈ U.offDiag, (T uv.1 uv.2).card = ∑ x ∈ U, (W x).card := by
    simp only [T, W, Finset.card_filter]
    rw [Finset.sum_comm]
  have hW_lb : ∀ x ∈ U, 9 * ((A x).card * ((A x).card - 1)) ≤ (W x).card := by
    intro x hx
    let box : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
      fun p => ((U.filter (fun u => u ∈ p.1)).erase x) ×ˢ ((U.filter (fun v => v ∈ p.2)).erase x)
    have hdisj : ((A x).offDiag : Set (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²)).PairwiseDisjoint box := by
      intro p hp q hq hpq
      refine Finset.disjoint_left.mpr fun uv huv1 huv2 => ?_
      obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hp
      obtain ⟨hq1, hq2, _⟩ := Finset.mem_offDiag.mp hq
      obtain ⟨hu1, hv1⟩ := Finset.mem_product.mp huv1
      obtain ⟨hu2, hv2⟩ := Finset.mem_product.mp huv2
      obtain ⟨hux, huL1⟩ := Finset.mem_erase.mp hu1
      obtain ⟨_, huM1⟩ := Finset.mem_erase.mp hu2
      obtain ⟨hvx, hvL2⟩ := Finset.mem_erase.mp hv1
      obtain ⟨_, hvM2⟩ := Finset.mem_erase.mp hv2
      have hL1B : p.1 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hB_iff p.1).mp (Finset.mem_filter.mp hp1).1
      have hL2B : p.2 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hB_iff p.2).mp (Finset.mem_filter.mp hp2).1
      have hM1B : q.1 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hB_iff q.1).mp (Finset.mem_filter.mp hq1).1
      have hM2B : q.2 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hB_iff q.2).mp (Finset.mem_filter.mp hq2).1
      have e1 : line[ℝ, uv.1, x] = p.1 :=
        line_through hL1B (Finset.mem_filter.mp huL1).2 (Finset.mem_filter.mp hp1).2 hux
      have e1' : line[ℝ, uv.1, x] = q.1 :=
        line_through hM1B (Finset.mem_filter.mp huM1).2 (Finset.mem_filter.mp hq1).2 hux
      have e2 : line[ℝ, uv.2, x] = p.2 :=
        line_through hL2B (Finset.mem_filter.mp hvL2).2 (Finset.mem_filter.mp hp2).2 hvx
      have e2' : line[ℝ, uv.2, x] = q.2 :=
        line_through hM2B (Finset.mem_filter.mp hvM2).2 (Finset.mem_filter.mp hq2).2 hvx
      exact hpq (Prod.ext (e1.symm.trans e1') (e2.symm.trans e2'))
    have hcard9 : ∀ p ∈ (A x).offDiag, (box p).card = 9 := by
      intro p hp
      obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hp
      have hx1 : x ∈ U.filter (fun u => u ∈ p.1) :=
        Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hp1).2⟩
      have hx2 : x ∈ U.filter (fun v => v ∈ p.2) :=
        Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hp2).2⟩
      have hc1 : (U.filter (fun u => u ∈ p.1)).card = 4 :=
        four_points ((hB_iff p.1).mp (Finset.mem_filter.mp hp1).1)
      have hc2 : (U.filter (fun v => v ∈ p.2)).card = 4 :=
        four_points ((hB_iff p.2).mp (Finset.mem_filter.mp hp2).1)
      dsimp only [box]
      rw [Finset.card_product, Finset.card_erase_of_mem hx1, Finset.card_erase_of_mem hx2, hc1, hc2]
    have hsub : (A x).offDiag.biUnion box ⊆ W x := by
      intro uv huv
      obtain ⟨p, hp, huvp⟩ := Finset.mem_biUnion.mp huv
      obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huvp
      obtain ⟨hux, huL1⟩ := Finset.mem_erase.mp hu
      obtain ⟨hvx, hvL2⟩ := Finset.mem_erase.mp hv
      have huU : uv.1 ∈ U := (Finset.mem_filter.mp huL1).1
      have hvU : uv.2 ∈ U := (Finset.mem_filter.mp hvL2).1
      have hL1B : p.1 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hB_iff p.1).mp (Finset.mem_filter.mp hp1).1
      have hL2B : p.2 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hB_iff p.2).mp (Finset.mem_filter.mp hp2).1
      have e1 : line[ℝ, uv.1, x] = p.1 :=
        line_through hL1B (Finset.mem_filter.mp huL1).2 (Finset.mem_filter.mp hp1).2 hux
      have e2 : line[ℝ, uv.2, x] = p.2 :=
        line_through hL2B (Finset.mem_filter.mp hvL2).2 (Finset.mem_filter.mp hp2).2 hvx
      have huv_ne : uv.1 ≠ uv.2 := by
        intro heq
        apply hp12
        rw [← e1, ← e2, heq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨huU, hvU, huv_ne⟩,
        hux.symm, hvx.symm, ?_, ?_, ?_⟩
      · rw [e1]; exact (Finset.mem_filter.mp hp1).1
      · rw [e2]; exact (Finset.mem_filter.mp hp2).1
      · rw [e1, e2]; exact hp12
    calc 9 * ((A x).card * ((A x).card - 1))
        = 9 * ((A x).card * (A x).card - (A x).card) := by rw [Nat.mul_sub_one]
      _ = 9 * (A x).offDiag.card := by rw [Finset.offDiag_card]
      _ = ∑ p ∈ (A x).offDiag, (box p).card := by
          rw [Finset.sum_congr rfl hcard9, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ((A x).offDiag.biUnion box).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (W x).card := Finset.card_le_card hsub
  have hW_lb_real : ∀ x ∈ U, θ ^ 2 * (U.card : ℝ) ^ 2 ≤ ((W x).card : ℝ) := by
    intro x hx
    have hAx_r : θ * (U.card : ℝ) ≤ ((A x).card : ℝ) := hA_deg x hx
    have hAx2_r : (2 : ℝ) ≤ ((A x).card : ℝ) := h2_le_θU.trans hAx_r
    have hAx2 : 2 ≤ (A x).card := by exact_mod_cast hAx2_r
    have hnat : (A x).card * (A x).card ≤ 2 * ((A x).card * ((A x).card - 1)) := by
      have h1 : (A x).card ≤ 2 * ((A x).card - 1) := by omega
      calc (A x).card * (A x).card ≤ (A x).card * (2 * ((A x).card - 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = 2 * ((A x).card * ((A x).card - 1)) := by ring
    have hnat_w : (A x).card * (A x).card ≤ (W x).card := by
      have hw := hW_lb x hx
      omega
    have hreal_w : ((A x).card : ℝ) ^ 2 ≤ ((W x).card : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hnat_w
      push_cast at h
      linarith [show ((A x).card : ℝ) ^ 2 = ((A x).card : ℝ) * ((A x).card : ℝ) by ring]
    have hθU_nn : 0 ≤ θ * (U.card : ℝ) := by positivity
    have hsq : (θ * (U.card : ℝ)) ^ 2 ≤ ((A x).card : ℝ) ^ 2 := by nlinarith
    have hsq_eq : (θ * (U.card : ℝ)) ^ 2 = θ ^ 2 * (U.card : ℝ) ^ 2 := by ring
    linarith
  have hsum_lb : θ ^ 2 * (U.card : ℝ) ^ 3 ≤ ∑ uv ∈ U.offDiag, ((T uv.1 uv.2).card : ℝ) := by
    have hcast : (∑ uv ∈ U.offDiag, ((T uv.1 uv.2).card : ℝ)) =
        ∑ x ∈ U, ((W x).card : ℝ) := by exact_mod_cast hdouble
    rw [hcast]
    calc θ ^ 2 * (U.card : ℝ) ^ 3
        = (U.card : ℝ) * (θ ^ 2 * (U.card : ℝ) ^ 2) := by ring
      _ = ∑ _x ∈ U, (θ ^ 2 * (U.card : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ U, ((W x).card : ℝ) := Finset.sum_le_sum hW_lb_real
  have hoff_ne : U.offDiag.Nonempty := by
    rw [← Finset.card_pos, Finset.offDiag_card]
    have hmul : 2 * 2 ≤ U.card * U.card := Nat.mul_le_mul hU2 hU2
    have hlt : U.card < U.card * U.card := by
      calc U.card = U.card * 1 := (Nat.mul_one _).symm
        _ < U.card * U.card := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hoff_le : (U.offDiag.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
    have hnat : U.offDiag.card ≤ U.card * U.card := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at h
    linarith [show (U.card : ℝ) ^ 2 = (U.card : ℝ) * (U.card : ℝ) by ring]
  have hex : ∃ uv ∈ U.offDiag, θ ^ 2 * (U.card : ℝ) ≤ ((T uv.1 uv.2).card : ℝ) := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ uv ∈ U.offDiag, ((T uv.1 uv.2).card : ℝ) <
        ∑ _uv ∈ U.offDiag, (θ ^ 2 * (U.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hoff_ne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hbound : (U.offDiag.card : ℝ) * (θ ^ 2 * (U.card : ℝ)) ≤ θ ^ 2 * (U.card : ℝ) ^ 3 := by
      have hθU_pos : 0 ≤ θ ^ 2 * (U.card : ℝ) := by positivity
      calc (U.offDiag.card : ℝ) * (θ ^ 2 * (U.card : ℝ))
          ≤ (U.card : ℝ) ^ 2 * (θ ^ 2 * (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hoff_le hθU_pos
        _ = θ ^ 2 * (U.card : ℝ) ^ 3 := by ring
    linarith
  obtain ⟨⟨u, v⟩, huv, hTcard⟩ := hex
  obtain ⟨huU, hvU, huv_ne⟩ := Finset.mem_offDiag.mp huv
  refine ⟨u, huU, v, hvU, huv_ne, T u v, Finset.filter_subset _ _, hTcard, ?_⟩
  intro x hx
  obtain ⟨_, hxu, hxv, huxB, hvxB, hne_l⟩ := Finset.mem_filter.mp hx
  exact ⟨hxu, hxv, (hB_iff _).mp huxB, (hB_iff _).mp hvxB, hne_l⟩

end OMA.P_Erdos101_R20_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.H1 :=
  OMA.P_Erdos101_R20_R1_H1.main_H1
