import OMAReductions.R_Erdos101_erdos_101_R33

namespace OMA.P_Erdos101_R33_H1

open EuclideanGeometry
open scoped Classical

private lemma mem_line_iff_det_zero {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔
      (b 1 - a 1) * (p 0 - a 0) - (b 0 - a 0) * (p 1 - a 1) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    have h0 : AffineMap.lineMap a b r 0 = r * (b 0 - a 0) + a 0 := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have h1 : AffineMap.lineMap a b r 1 = r * (b 1 - a 1) + a 1 := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [h0, h1]
    ring
  · intro hdet
    have hne_coord : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      apply hab
      ext i
      fin_cases i
      · change a 0 = b 0; linarith [hboth.1]
      · change a 1 = b 1; linarith [hboth.2]
    rcases hne_coord with hx | hy
    · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change (p 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0 = p 0
        rw [div_mul_cancel₀ _ hx]
        ring
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = p 1
        apply mul_right_cancel₀ hx
        calc ((p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1) * (b 0 - a 0)
            = ((p 0 - a 0) / (b 0 - a 0) * (b 0 - a 0)) * (b 1 - a 1) + a 1 * (b 0 - a 0) := by ring
          _ = (p 0 - a 0) * (b 1 - a 1) + a 1 * (b 0 - a 0) := by rw [div_mul_cancel₀ _ hx]
          _ = p 1 * (b 0 - a 0) := by linear_combination hdet
    · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change (p 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0 = p 0
        apply mul_right_cancel₀ hy
        calc ((p 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0) * (b 1 - a 1)
            = ((p 1 - a 1) / (b 1 - a 1) * (b 1 - a 1)) * (b 0 - a 0) + a 0 * (b 1 - a 1) := by ring
          _ = (p 1 - a 1) * (b 0 - a 0) + a 0 * (b 1 - a 1) := by rw [div_mul_cancel₀ _ hy]
          _ = p 0 * (b 1 - a 1) := by linear_combination -hdet
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change (p 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1 = p 1
        rw [div_mul_cancel₀ _ hy]
        ring

private lemma exists_noncollinear_triple {S : Finset ℝ²}
    (hS5 : 5 ≤ S.card) (hnc : NonCollinearFor 5 (S : Set ℝ²)) :
    ∃ v₀ ∈ S, ∃ v₁ ∈ S, ∃ v₂ ∈ S,
      v₀ ≠ v₁ ∧ v₂ ∉ line[ℝ, v₀, v₁] := by
  have h1 : 1 < S.card := by omega
  obtain ⟨v₀, hv₀, v₁, hv₁, hne01⟩ := Finset.one_lt_card.mp h1
  by_contra hall
  push_neg at hall
  have hsub : ∀ p ∈ S, p ∈ line[ℝ, v₀, v₁] := fun p hp => hall v₀ hv₀ v₁ hv₁ p hp hne01
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS5
  have hTcol : Collinear ℝ (T : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v₀, v₁ -ᵥ v₀, fun p hp => ?_⟩
    have hpL : p ∈ line[ℝ, v₀, v₁] := hsub p (hTS hp)
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
    refine ⟨r, ?_⟩
    rw [← hr, AffineMap.lineMap_apply]
  have hTncard : (T : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hTcard
  exact hnc (T : Set ℝ²) (Finset.coe_subset.mpr hTS) T.finite_toSet hTncard hTcol

theorem main_H1 : OMA.R_Erdos101_erdos_101_R33.H1 := by
  intro S B hS5 hnc hB
  obtain ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, hne01, hv₂_not⟩ := exists_noncollinear_triple hS5 hnc
  have hne02 : v₀ ≠ v₂ := by
    intro h
    subst h
    exact hv₂_not (left_mem_affineSpan_pair ℝ v₀ v₁)
  have hne12 : v₁ ≠ v₂ := by
    intro h
    subst h
    exact hv₂_not (right_mem_affineSpan_pair ℝ v₀ v₁)
  let Δ : ℝ := (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)
  have hΔ : Δ ≠ 0 := by
    intro hzero
    apply hv₂_not
    rw [mem_line_iff_det_zero hne01]
    dsimp only [Δ] at hzero
    linear_combination -hzero
  let w₁ : ℝ² → ℝ := fun p =>
    ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ
  let w₂ : ℝ² → ℝ := fun p =>
    ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ
  let w₀ : ℝ² → ℝ := fun p => 1 - w₁ p - w₂ p
  have hbary : ∀ p : ℝ², w₀ p + w₁ p + w₂ p = 1 ∧
      w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 = p 0 ∧
      w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 = p 1 := by
    intro p
    refine ⟨by dsimp only [w₀]; ring, ?_, ?_⟩
    · apply mul_right_cancel₀ hΔ
      dsimp only [w₀, w₁, w₂]
      have h1 : ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ * Δ =
          (p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0) := div_mul_cancel₀ _ hΔ
      have h2 : ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ * Δ =
          (v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0) := div_mul_cancel₀ _ hΔ
      calc ((1 - ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ -
              ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ) * v₀ 0 +
            ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ * v₁ 0 +
            ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ * v₂ 0) * Δ
          = v₀ 0 * Δ +
            (((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ * Δ) * (v₁ 0 - v₀ 0) +
            (((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ * Δ) * (v₂ 0 - v₀ 0) := by ring
        _ = v₀ 0 * Δ +
            ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) * (v₁ 0 - v₀ 0) +
            ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) * (v₂ 0 - v₀ 0) := by rw [h1, h2]
        _ = p 0 * Δ := by dsimp only [Δ]; ring
    · apply mul_right_cancel₀ hΔ
      dsimp only [w₀, w₁, w₂]
      have h1 : ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ * Δ =
          (p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0) := div_mul_cancel₀ _ hΔ
      have h2 : ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ * Δ =
          (v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0) := div_mul_cancel₀ _ hΔ
      calc ((1 - ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ -
              ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ) * v₀ 1 +
            ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ * v₁ 1 +
            ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ * v₂ 1) * Δ
          = v₀ 1 * Δ +
            (((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ * Δ) * (v₁ 1 - v₀ 1) +
            (((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ * Δ) * (v₂ 1 - v₀ 1) := by ring
        _ = v₀ 1 * Δ +
            ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) * (v₁ 1 - v₀ 1) +
            ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) * (v₂ 1 - v₀ 1) := by rw [h1, h2]
        _ = p 1 * Δ := by dsimp only [Δ]; ring
  have hw1_v0 : w₁ v₀ = 0 := by dsimp only [w₁]; ring
  have hw2_v0 : w₂ v₀ = 0 := by dsimp only [w₂]; ring
  have hw0_v0 : w₀ v₀ = 1 := by dsimp only [w₀]; rw [hw1_v0, hw2_v0]; ring
  have hw1_v1 : w₁ v₁ = 1 := by dsimp only [w₁]; exact div_self hΔ
  have hw2_v1 : w₂ v₁ = 0 := by dsimp only [w₂]; ring
  have hw0_v1 : w₀ v₁ = 0 := by dsimp only [w₀]; rw [hw1_v1, hw2_v1]; ring
  have hw1_v2 : w₁ v₂ = 0 := by dsimp only [w₁]; ring
  have hw2_v2 : w₂ v₂ = 1 := by dsimp only [w₂]; exact div_self hΔ
  have hw0_v2 : w₀ v₂ = 0 := by dsimp only [w₀]; rw [hw1_v2, hw2_v2]; ring
  let B_trans : Finset (AffineSubspace ℝ ℝ²) :=
    B.filter (fun L => v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L)
  let P_line : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∃ ab : ℝ² × ℝ², ab.1 ≠ ab.2 ∧ L = line[ℝ, ab.1, ab.2]
  let fPair : ℝ² × ℝ² → ℝ² → ℝ := fun ab p =>
    (ab.2 1 - ab.1 1) * (p 0 - ab.1 0) - (ab.2 0 - ab.1 0) * (p 1 - ab.1 1)
  let β : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : P_line L then fPair h.choose v₁ / fPair h.choose v₀ else 0
  let γ : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : P_line L then fPair h.choose v₂ / fPair h.choose v₀ else 0
  refine ⟨v₀, v₁, v₂, w₀, w₁, w₂, B_trans, β, γ,
    hv₀, hv₁, hv₂, hne01, hne02, hne12, hbary,
    hw0_v0, hw1_v0, hw2_v0, hw0_v1, hw1_v1, hw2_v1, hw0_v2, hw1_v2, hw2_v2, rfl, ?_⟩
  intro L hL
  obtain ⟨hLB, hv0L, hv1L, hv2L⟩ := Finset.mem_filter.mp hL
  have hP : P_line L := by
    obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hB L hLB
    exact ⟨(a, b), hab, rfl⟩
  let ab : ℝ² × ℝ² := hP.choose
  have hab : ab.1 ≠ ab.2 := hP.choose_spec.1
  have hLeq : L = line[ℝ, ab.1, ab.2] := hP.choose_spec.2
  have hmem : ∀ p : ℝ², p ∈ L ↔ fPair ab p = 0 := by
    intro p
    rw [hLeq]
    exact mem_line_iff_det_zero hab
  have hf0 : fPair ab v₀ ≠ 0 := fun h => hv0L ((hmem v₀).mpr h)
  have hf1 : fPair ab v₁ ≠ 0 := fun h => hv1L ((hmem v₁).mpr h)
  have hf2 : fPair ab v₂ ≠ 0 := fun h => hv2L ((hmem v₂).mpr h)
  have hβ_eq : β L = fPair ab v₁ / fPair ab v₀ := dif_pos hP
  have hγ_eq : γ L = fPair ab v₂ / fPair ab v₀ := dif_pos hP
  refine ⟨?_, ?_, ?_⟩
  · rw [hβ_eq]; exact div_ne_zero hf1 hf0
  · rw [hγ_eq]; exact div_ne_zero hf2 hf0
  · intro p
    have hlin : fPair ab p = w₀ p * fPair ab v₀ + w₁ p * fPair ab v₁ + w₂ p * fPair ab v₂ := by
      obtain ⟨hs, hx, hy⟩ := hbary p
      have hw0 : w₀ p = 1 - w₁ p - w₂ p := by linarith
      dsimp only [fPair]
      rw [← hx, ← hy, hw0]
      ring
    have hfac : fPair ab p = fPair ab v₀ * (w₀ p + β L * w₁ p + γ L * w₂ p) := by
      rw [hlin, hβ_eq, hγ_eq]
      calc w₀ p * fPair ab v₀ + w₁ p * fPair ab v₁ + w₂ p * fPair ab v₂
          = fPair ab v₀ * w₀ p + (fPair ab v₁ / fPair ab v₀ * fPair ab v₀) * w₁ p +
            (fPair ab v₂ / fPair ab v₀ * fPair ab v₀) * w₂ p := by
            rw [div_mul_cancel₀ _ hf0, div_mul_cancel₀ _ hf0]; ring
        _ = fPair ab v₀ * (w₀ p + fPair ab v₁ / fPair ab v₀ * w₁ p +
            fPair ab v₂ / fPair ab v₀ * w₂ p) := by ring
    rw [hmem p, hfac, mul_eq_zero, or_iff_right hf0]

end OMA.P_Erdos101_R33_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R33.H1 :=
  OMA.P_Erdos101_R33_H1.main_H1
