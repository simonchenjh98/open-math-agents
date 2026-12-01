import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3_H3_R1
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3_H3_R1.H1 := by
  intro q hq ξ B hQ
  let fiber : ZMod q × ZMod q → Finset (ZMod q × ZMod q) :=
    fun s => (Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 + p.2 = s.1 ∧ ξ p.1 + ξ p.2 = s.2)
  let Q : Finset (ZMod q × ZMod q × ZMod q × ZMod q) :=
    (Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)
  let Qs : ZMod q × ZMod q → Finset (ZMod q × ZMod q × ZMod q × ZMod q) :=
    fun s => Q.filter (fun r => r.1 + r.2.1 = s.1 ∧ ξ r.1 + ξ r.2.1 = s.2)
  have hsum1 : ∑ s : ZMod q × ZMod q, (fiber s).card = q ^ 2 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod q × ZMod q))) fiber := by
      intro s₁ _ s₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hbiU : (Finset.univ : Finset (ZMod q × ZMod q)).biUnion fiber = Finset.univ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true, fiber]
      exact ⟨(p.1 + p.2, ξ p.1 + ξ p.2), rfl, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbiU]
    simp [Fintype.card_prod, ZMod.card, sq]
  have hsum2 : ∑ s : ZMod q × ZMod q, (fiber s).card ^ 2 = Q.card := by
    have hcard_eq : ∀ s : ZMod q × ZMod q, (fiber s).card ^ 2 = (Qs s).card := by
      intro s
      rw [sq, ← Finset.card_product]
      refine Finset.card_bij (fun ab _ => (ab.1.1, ab.1.2, ab.2.1, ab.2.2)) ?_ ?_ ?_
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨h1, h2⟩
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        simp only [Qs, Q, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨h1'.1.trans h2'.1.symm, h1'.2.trans h2'.2.symm⟩, h1'.1, h1'.2⟩
      · intro ab₁ _ ab₂ _ heq
        rcases ab₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
        rcases ab₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨⟨heq.1, heq.2.1⟩, ⟨heq.2.2.1, heq.2.2.2⟩⟩
      · intro r hr
        simp only [Qs, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨((r.1, r.2.1), (r.2.2.1, r.2.2.2)), ?_, rfl⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hr.2
        · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hr.1.1.symm.trans hr.2.1, hr.1.2.symm.trans hr.2.2⟩
    simp_rw [hcard_eq]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod q × ZMod q))) Qs := by
      intro s₁ _ s₂ _ hne
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hbiU : (Finset.univ : Finset (ZMod q × ZMod q)).biUnion Qs = Q := by
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Qs, Finset.mem_filter]
      constructor
      · rintro ⟨_, hrQ, _⟩; exact hrQ
      · intro hrQ; exact ⟨(r.1 + r.2.1, ξ r.1 + ξ r.2.1), hrQ, rfl, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbiU]
  by_contra! hlt
  have hqpos : 0 < q ^ 2 := by
    have hp : 0 < q := hq.out.pos
    positivity
  have hex : ∃ s₀ ∈ (Finset.univ : Finset (ZMod q × ZMod q)), 0 < (fiber s₀).card := by
    by_contra! hzero
    have h0 : ∑ s : ZMod q × ZMod q, (fiber s).card = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      exact Nat.le_zero.mp (hzero s hs)
    omega
  obtain ⟨s₀, hs₀, hpos⟩ := hex
  have hstrict : ∑ s : ZMod q × ZMod q, ((fiber s).card : ℝ) ^ 2 <
      ∑ s : ZMod q × ZMod q, B * ((fiber s).card : ℝ) := by
    apply Finset.sum_lt_sum
    · intro s _
      have hsB : ((fiber s).card : ℝ) < B := hlt s
      have hnn : (0 : ℝ) ≤ ((fiber s).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · refine ⟨s₀, hs₀, ?_⟩
      have hsB : ((fiber s₀).card : ℝ) < B := hlt s₀
      have hposR : (0 : ℝ) < ((fiber s₀).card : ℝ) := Nat.cast_pos.mpr hpos
      nlinarith
  have hQeq : (Q.card : ℝ) = ∑ s : ZMod q × ZMod q, ((fiber s).card : ℝ) ^ 2 := by
    have hcast : ((∑ s : ZMod q × ZMod q, (fiber s).card ^ 2 : ℕ) : ℝ) = (Q.card : ℝ) := by
      exact_mod_cast hsum2
    simpa only [Nat.cast_sum, Nat.cast_pow] using hcast.symm
  have hBeq : ∑ s : ZMod q × ZMod q, B * ((fiber s).card : ℝ) = B * (q : ℝ) ^ 2 := by
    rw [← Finset.mul_sum]
    have hcast : ((∑ s : ZMod q × ZMod q, (fiber s).card : ℕ) : ℝ) = ((q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum1
    simp only [Nat.cast_sum, Nat.cast_pow] at hcast
    rw [hcast]
  linarith
