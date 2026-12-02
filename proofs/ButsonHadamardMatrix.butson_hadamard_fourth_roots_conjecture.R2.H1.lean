import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2
import Mathlib

namespace OMA.ButsonR2H1

open Complex Matrix

private lemma four_pow_I : (Complex.I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]
  norm_num

private lemma mul_star_eq_one_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) : z * star z = 1 := by
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hfac : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination hz - (z ^ 2 - 1) * hi2
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hze : z = 1 := sub_eq_zero.mp h1
        rw [hze, star_one, mul_one]
      · have hze : z = -1 := eq_neg_of_add_eq_zero_left h2
        rw [hze, star_neg, star_one]
        ring
    · have hze : z = Complex.I := sub_eq_zero.mp h3
      rw [hze, Complex.star_def, Complex.conj_I]
      linear_combination -hi2
  · have hze : z = -Complex.I := eq_neg_of_add_eq_zero_left h4
    rw [hze, star_neg, Complex.star_def, Complex.conj_I]
    linear_combination -hi2

private lemma star_pow_four {z : ℂ} (hz : z ^ 4 = 1) : star z ^ 4 = 1 := by
  rw [← star_pow, hz, star_one]

private lemma neg_star_pow_four {z : ℂ} (hz : z ^ 4 = 1) : (-star z) ^ 4 = 1 := by
  calc (-star z) ^ 4 = star z ^ 4 := by ring
    _ = 1 := star_pow_four hz

end OMA.ButsonR2H1

theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2.H1 := by
  intro l hl a b hab hsuma hsumb hcorr
  haveI : NeZero l := ⟨hl.ne'⟩
  let Idx := Bool ⊕ (Fin l ⊕ Fin l)
  let M0 : Idx → Idx → ℂ := fun r c =>
    match r, c with
    | Sum.inl false, Sum.inl false => -1
    | Sum.inl false, Sum.inl true => Complex.I
    | Sum.inl false, Sum.inr (Sum.inl _) => -1
    | Sum.inl false, Sum.inr (Sum.inr _) => 1
    | Sum.inl true, Sum.inl false => Complex.I
    | Sum.inl true, Sum.inl true => -1
    | Sum.inl true, Sum.inr (Sum.inl _) => 1
    | Sum.inl true, Sum.inr (Sum.inr _) => 1
    | Sum.inr (Sum.inl _), Sum.inl false => 1
    | Sum.inr (Sum.inl _), Sum.inl true => 1
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => a (j - i)
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => b (j - i)
    | Sum.inr (Sum.inr _), Sum.inl false => 1
    | Sum.inr (Sum.inr _), Sum.inl true => -1
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inl j) => -star (b (i - j))
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => star (a (i - j))
  have hM0_pow : ∀ r c : Idx, M0 r c ^ 4 = 1 := by
    intro r c
    rcases r with b1 | (i | i) <;> rcases c with b2 | (j | j)
    · cases b1 <;> cases b2 <;> simp only [M0]
      · norm_num
      · exact OMA.ButsonR2H1.four_pow_I
      · exact OMA.ButsonR2H1.four_pow_I
      · norm_num
    · cases b1 <;> simp only [M0] <;> norm_num
    · cases b1 <;> simp only [M0] <;> norm_num
    · cases b2 <;> simp only [M0] <;> norm_num
    · exact (hab (j - i)).1
    · exact (hab (j - i)).2
    · cases b2 <;> simp only [M0] <;> norm_num
    · exact OMA.ButsonR2H1.neg_star_pow_four (hab (i - j)).2
    · exact OMA.ButsonR2H1.star_pow_four (hab (i - j)).1
  let subRight : Fin l → Fin l ≃ Fin l := fun c =>
    ⟨fun j => j - c, fun j => j + c, fun j => sub_add_cancel j c, fun j => add_sub_cancel_right j c⟩
  let subLeft : Fin l → Fin l ≃ Fin l := fun c =>
    ⟨fun j => c - j, fun j => c - j, fun j => sub_sub_cancel c j, fun j => sub_sub_cancel c j⟩
  let negEquiv : Fin l ≃ Fin l :=
    ⟨fun j => -j, fun j => -j, neg_neg, neg_neg⟩
  have hsum_a : ∀ i : Fin l, ∑ j : Fin l, a (j - i) = 0 := fun i => by
    rw [Fintype.sum_equiv (subRight i) (fun j => a (j - i)) a (fun _ => rfl), hsuma]
  have hsum_b : ∀ i : Fin l, ∑ j : Fin l, b (j - i) = 1 + Complex.I := fun i => by
    rw [Fintype.sum_equiv (subRight i) (fun j => b (j - i)) b (fun _ => rfl), hsumb]
  have hsum_a_star : ∀ i : Fin l, ∑ j : Fin l, star (a (j - i)) = 0 := fun i => by
    rw [← star_sum, hsum_a i, star_zero]
  have hsum_b_star : ∀ i : Fin l, ∑ j : Fin l, star (b (j - i)) = 1 - Complex.I := fun i => by
    rw [← star_sum, hsum_b i, star_add, star_one, Complex.star_def, Complex.conj_I]
    ring
  have hsum_rev_a : ∀ i : Fin l, ∑ j : Fin l, a (i - j) = 0 := fun i => by
    rw [Fintype.sum_equiv (subLeft i) (fun j => a (i - j)) a (fun _ => rfl), hsuma]
  have hsum_rev_b : ∀ i : Fin l, ∑ j : Fin l, b (i - j) = 1 + Complex.I := fun i => by
    rw [Fintype.sum_equiv (subLeft i) (fun j => b (i - j)) b (fun _ => rfl), hsumb]
  have hsum_idx : ∀ f : Idx → ℂ,
      ∑ y : Idx, f y = f (Sum.inl false) + f (Sum.inl true) +
        (∑ j : Fin l, f (Sum.inr (Sum.inl j))) + (∑ j : Fin l, f (Sum.inr (Sum.inr j))) := by
    intro f
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    ring
  have hAA_BB : ∀ i k : Fin l,
      (∑ j : Fin l, a (j - i) * star (a (j - k))) +
        (∑ j : Fin l, b (j - i) * star (b (j - k))) =
        if i = k then (2 * l : ℂ) else -2 := by
    intro i k
    rw [← Finset.sum_add_distrib]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      have hterm : ∀ j : Fin l,
          a (j - i) * star (a (j - i)) + b (j - i) * star (b (j - i)) = 2 := by
        intro j
        rw [OMA.ButsonR2H1.mul_star_eq_one_of_pow_four (hab (j - i)).1,
          OMA.ButsonR2H1.mul_star_eq_one_of_pow_four (hab (j - i)).2]
        norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · rw [if_neg hik]
      have hne : -i ≠ -k := fun h => hik (neg_injective h)
      have hrew : ∀ j : Fin l,
          a (j - i) * star (a (j - k)) + b (j - i) * star (b (j - k)) =
            a (j + -i) * star (a (j + -k)) + b (j + -i) * star (b (j + -k)) := by
        intro j
        rw [sub_eq_add_neg, sub_eq_add_neg]
      simp only [hrew]
      exact hcorr (-i) (-k) hne
  have hBB_AA : ∀ i k : Fin l,
      (∑ j : Fin l, (-star (b (i - j))) * star (-star (b (k - j)))) +
        (∑ j : Fin l, star (a (i - j)) * star (star (a (k - j)))) =
        if i = k then (2 * l : ℂ) else -2 := by
    intro i k
    rw [← Finset.sum_add_distrib]
    have hsimp : ∀ j : Fin l,
        (-star (b (i - j))) * star (-star (b (k - j))) +
          star (a (i - j)) * star (star (a (k - j))) =
          a (k - j) * star (a (i - j)) + b (k - j) * star (b (i - j)) := by
      intro j
      rw [star_neg, star_star, star_star]
      ring
    simp only [hsimp]
    rw [Fintype.sum_equiv negEquiv
      (fun j => a (k - j) * star (a (i - j)) + b (k - j) * star (b (i - j)))
      (fun j => a (j + k) * star (a (j + i)) + b (j + k) * star (b (j + i)))
      (fun j => by
        dsimp only [negEquiv, Equiv.coe_fn_mk]
        have h1 : k - j = -j + k := by abel
        have h2 : i - j = -j + i := by abel
        rw [h1, h2])]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      have hterm : ∀ j : Fin l,
          a (j + i) * star (a (j + i)) + b (j + i) * star (b (j + i)) = 2 := by
        intro j
        rw [OMA.ButsonR2H1.mul_star_eq_one_of_pow_four (hab (j + i)).1,
          OMA.ButsonR2H1.mul_star_eq_one_of_pow_four (hab (j + i)).2]
        norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · rw [if_neg hik]
      exact hcorr k i (Ne.symm hik)
  have hAB_BA : ∀ i k : Fin l,
      (∑ j : Fin l, a (j - i) * star (-star (b (k - j)))) +
        (∑ j : Fin l, b (j - i) * star (star (a (k - j)))) = 0 := by
    intro i k
    have h1 : ∑ j : Fin l, a (j - i) * star (-star (b (k - j))) =
        -(∑ j : Fin l, a (j - i) * b (k - j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_neg, star_star]
      ring
    have h2 : ∑ j : Fin l, b (j - i) * star (star (a (k - j))) =
        ∑ j : Fin l, b (j - i) * a (k - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_star]
    have h3 : ∑ j : Fin l, a (j - i) * b (k - j) = ∑ j : Fin l, b (j - i) * a (k - j) := by
      rw [Fintype.sum_equiv (subLeft (i + k))
        (fun j => a (j - i) * b (k - j))
        (fun j => b (j - i) * a (k - j))
        (fun j => by
          dsimp only [subLeft, Equiv.coe_fn_mk]
          have e1 : j - i = k - (i + k - j) := by abel
          have e2 : k - j = (i + k - j) - i := by abel
          rw [e1, e2, mul_comm])]
    rw [h1, h2, h3, neg_add_cancel]
  let dot : Idx → Idx → ℂ := fun x z => ∑ y : Idx, M0 x y * star (M0 z y)
  have hdot_symm : ∀ x z : Idx, dot z x = star (dot x z) := by
    intro x z
    dsimp only [dot]
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul', star_star, mul_comm]
  have hstar_I : star (Complex.I : ℂ) = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  have hdot : ∀ x z : Idx, dot x z = if x = z then ((2 * (l + 1) : ℕ) : ℂ) else 0 := by
    have h00 : dot (Sum.inl false) (Sum.inl false) = ((2 * (l + 1) : ℕ) : ℂ) := by
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0, star_neg, star_one, hstar_I, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination -hi2
    have h01 : dot (Sum.inl false) (Sum.inl true) = 0 := by
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0, star_neg, star_one, hstar_I, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have h03 : ∀ k : Fin l, dot (Sum.inl false) (Sum.inr (Sum.inl k)) = 0 := by
      intro k
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0, star_one, neg_mul, one_mul, Finset.sum_neg_distrib,
        hsum_a_star k, hsum_b_star k]
      ring
    have h04 : ∀ k : Fin l, dot (Sum.inl false) (Sum.inr (Sum.inr k)) = 0 := by
      intro k
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0, star_one, star_neg, star_star, neg_mul, mul_neg, one_mul, neg_neg,
        hsum_rev_b k, hsum_rev_a k]
      ring
    have h11 : dot (Sum.inl true) (Sum.inl true) = ((2 * (l + 1) : ℕ) : ℂ) := by
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0, star_neg, star_one, hstar_I, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination -hi2
    have h13 : ∀ k : Fin l, dot (Sum.inl true) (Sum.inr (Sum.inl k)) = 0 := by
      intro k
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0, star_one, one_mul, hsum_a_star k, hsum_b_star k]
      ring
    have h14 : ∀ k : Fin l, dot (Sum.inl true) (Sum.inr (Sum.inr k)) = 0 := by
      intro k
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0, star_one, star_neg, star_star, one_mul, mul_neg,
        Finset.sum_neg_distrib, hsum_rev_b k, hsum_rev_a k]
      ring
    have h33 : ∀ i k : Fin l,
        dot (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl k)) =
          if i = k then ((2 * (l + 1) : ℕ) : ℂ) else 0 := by
      intro i k
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0]
      rw [show (1 : ℂ) * star (1 : ℂ) + (1 : ℂ) * star (1 : ℂ) = 2 by rw [star_one]; norm_num]
      calc (2 + ∑ j : Fin l, a (j - i) * star (a (j - k))) +
            ∑ j : Fin l, b (j - i) * star (b (j - k))
          = 2 + ((∑ j : Fin l, a (j - i) * star (a (j - k))) +
              ∑ j : Fin l, b (j - i) * star (b (j - k))) := by ring
        _ = 2 + (if i = k then (2 * l : ℂ) else -2) := by rw [hAA_BB i k]
        _ = if i = k then ((2 * (l + 1) : ℕ) : ℂ) else 0 := by
            split_ifs <;> (push_cast; ring)
    have h34 : ∀ i k : Fin l, dot (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr k)) = 0 := by
      intro i k
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0]
      rw [show (1 : ℂ) * star (1 : ℂ) + (1 : ℂ) * star (-1 : ℂ) = 0 by
        rw [star_neg, star_one]; norm_num, zero_add]
      exact hAB_BA i k
    have h44 : ∀ i k : Fin l,
        dot (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr k)) =
          if i = k then ((2 * (l + 1) : ℕ) : ℂ) else 0 := by
      intro i k
      dsimp only [dot]
      rw [hsum_idx]
      simp only [M0]
      rw [show (1 : ℂ) * star (1 : ℂ) + (-1 : ℂ) * star (-1 : ℂ) = 2 by
        rw [star_neg, star_one]; norm_num]
      calc (2 + ∑ j : Fin l, (-star (b (i - j))) * star (-star (b (k - j)))) +
            ∑ j : Fin l, star (a (i - j)) * star (star (a (k - j)))
          = 2 + ((∑ j : Fin l, (-star (b (i - j))) * star (-star (b (k - j)))) +
              ∑ j : Fin l, star (a (i - j)) * star (star (a (k - j)))) := by ring
        _ = 2 + (if i = k then (2 * l : ℂ) else -2) := by rw [hBB_AA i k]
        _ = if i = k then ((2 * (l + 1) : ℕ) : ℂ) else 0 := by
            split_ifs <;> (push_cast; ring)
    intro x z
    rcases x with b1 | (i | i) <;> rcases z with b2 | (k | k)
    · cases b1 <;> cases b2
      · simp [h00]
      · simp [h01]
      · rw [hdot_symm, h01, star_zero]; simp
      · simp [h11]
    · cases b1
      · simp [h03 k]
      · simp [h13 k]
    · cases b1
      · simp [h04 k]
      · simp [h14 k]
    · cases b2
      · rw [hdot_symm, h03 i, star_zero]; simp
      · rw [hdot_symm, h13 i, star_zero]; simp
    · rw [h33 i k]
      by_cases hik : i = k <;> simp [hik]
    · rw [h34 i k]; simp
    · cases b2
      · rw [hdot_symm, h04 i, star_zero]; simp
      · rw [hdot_symm, h14 i, star_zero]; simp
    · rw [hdot_symm, h34 k i, star_zero]; simp
    · rw [h44 i k]
      by_cases hik : i = k <;> simp [hik]
  have hcard_idx : Fintype.card (Fin (2 * (l + 1))) = Fintype.card Idx := by
    simp only [Idx, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    omega
  let e : Fin (2 * (l + 1)) ≃ Idx := Fintype.equivOfCardEq hcard_idx
  let M : Matrix (Fin (2 * (l + 1))) (Fin (2 * (l + 1))) ℂ := fun i j => M0 (e i) (e j)
  refine ⟨M, by decide, fun i j => hM0_pow (e i) (e j), ?_⟩
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [M, Matrix.conjTranspose_apply]
  rw [Fintype.sum_equiv e
    (fun x => M0 (e i) (e x) * star (M0 (e k) (e x)))
    (fun y => M0 (e i) y * star (M0 (e k) y))
    (fun _ => rfl)]
  change dot (e i) (e k) = ((2 * (l + 1) : ℕ) : ℂ) • if i = k then (1 : ℂ) else 0
  rw [hdot (e i) (e k)]
  by_cases hik : i = k
  · subst hik
    simp [smul_eq_mul]
  · have hne : e i ≠ e k := e.injective.ne hik
    simp [hik, hne]
