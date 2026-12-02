import OMAReductions.R_Erdos352_erdos_352_R2
import Mathlib

namespace OMA.E352R2H1

private def D (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def U (F : Finset (Finset (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}

private lemma D_aff_1 (q r : ℝ × ℝ) (a b : ℝ) (x y : ℝ × ℝ) (hab : a + b = 1) :
    D (a • x + b • y) q r = a * D x q r + b * D y q r := by
  have hb : b = 1 - a := by linarith
  change (q.1 - (a * x.1 + b * y.1)) * (r.2 - (a * x.2 + b * y.2)) -
      (q.2 - (a * x.2 + b * y.2)) * (r.1 - (a * x.1 + b * y.1)) =
    a * ((q.1 - x.1) * (r.2 - x.2) - (q.2 - x.2) * (r.1 - x.1)) +
      b * ((q.1 - y.1) * (r.2 - y.2) - (q.2 - y.2) * (r.1 - y.1))
  rw [hb]
  ring

private lemma D_aff_2 (p r : ℝ × ℝ) (a b : ℝ) (x y : ℝ × ℝ) (hab : a + b = 1) :
    D p (a • x + b • y) r = a * D p x r + b * D p y r := by
  have hb : b = 1 - a := by linarith
  change ((a * x.1 + b * y.1) - p.1) * (r.2 - p.2) -
      ((a * x.2 + b * y.2) - p.2) * (r.1 - p.1) =
    a * ((x.1 - p.1) * (r.2 - p.2) - (x.2 - p.2) * (r.1 - p.1)) +
      b * ((y.1 - p.1) * (r.2 - p.2) - (y.2 - p.2) * (r.1 - p.1))
  rw [hb]
  ring

private lemma D_aff_3 (p q : ℝ × ℝ) (a b : ℝ) (x y : ℝ × ℝ) (hab : a + b = 1) :
    D p q (a • x + b • y) = a * D p q x + b * D p q y := by
  have hb : b = 1 - a := by linarith
  change (q.1 - p.1) * ((a * x.2 + b * y.2) - p.2) -
      (q.2 - p.2) * ((a * x.1 + b * y.1) - p.1) =
    a * ((q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)) +
      b * ((q.1 - p.1) * (y.2 - p.2) - (q.2 - p.2) * (y.1 - p.1))
  rw [hb]
  ring

private lemma affine_convex_avoid {f : (ℝ × ℝ) → ℝ}
    (haff : ∀ (a b : ℝ) (x y : ℝ × ℝ), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {z : ℝ × ℝ} (hz : z ∈ S)
    (havoid : ∀ x ∈ S, f x ≠ 2) :
    (f z < 2 → ∀ x ∈ S, f x < 2) ∧ (2 < f z → ∀ x ∈ S, 2 < f x) := by
  constructor
  · intro hfz x hx
    by_contra hge
    push_neg at hge
    have hfx : 2 < f x := lt_of_le_of_ne hge (Ne.symm (havoid x hx))
    have hden : 0 < f x - f z := by linarith
    set a : ℝ := (f x - 2) / (f x - f z)
    set b : ℝ := (2 - f z) / (f x - f z)
    have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hden.ne']
      ring
    have hw : a • z + b • x ∈ S := hS hz hx ha hb hab
    have hfw : f (a • z + b • x) = 2 := by
      rw [haff a b z x hab]
      dsimp only [a, b]
      field_simp [hden.ne']
      ring
    exact havoid _ hw hfw
  · intro hfz x hx
    by_contra hle
    push_neg at hle
    have hfx : f x < 2 := lt_of_le_of_ne hle (havoid x hx)
    have hden : 0 < f z - f x := by linarith
    set a : ℝ := (2 - f x) / (f z - f x)
    set b : ℝ := (f z - 2) / (f z - f x)
    have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hden.ne']
      ring
    have hw : a • z + b • x ∈ S := hS hz hx ha hb hab
    have hfw : f (a • z + b • x) = 2 := by
      rw [haff a b z x hab]
      dsimp only [a, b]
      field_simp [hden.ne']
      ring
    exact havoid _ hw hfw

private lemma affine_avoid_convexHull_union {f : (ℝ × ℝ) → ℝ}
    (haff : ∀ (a b : ℝ) (x y : ℝ × ℝ), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    {s t : Finset (ℝ × ℝ)} {z : ℝ × ℝ}
    (hzs : z ∈ convexHull ℝ (s : Set (ℝ × ℝ)))
    (hzt : z ∈ convexHull ℝ (t : Set (ℝ × ℝ)))
    (hs_av : ∀ x ∈ convexHull ℝ (s : Set (ℝ × ℝ)), f x ≠ 2)
    (ht_av : ∀ x ∈ convexHull ℝ (t : Set (ℝ × ℝ)), f x ≠ 2) :
    ∀ x ∈ convexHull ℝ (((s ∪ t : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))), f x ≠ 2 := by
  have hfz : f z ≠ 2 := hs_av z hzs
  rcases lt_or_gt_of_ne hfz with hlt | hgt
  · have hs_lt : ∀ x ∈ convexHull ℝ (s : Set (ℝ × ℝ)), f x < 2 :=
      (affine_convex_avoid haff (convex_convexHull ℝ (s : Set (ℝ × ℝ))) hzs hs_av).1 hlt
    have ht_lt : ∀ x ∈ convexHull ℝ (t : Set (ℝ × ℝ)), f x < 2 :=
      (affine_convex_avoid haff (convex_convexHull ℝ (t : Set (ℝ × ℝ))) hzt ht_av).1 hlt
    have hconv : Convex ℝ {x : ℝ × ℝ | f x < 2} := by
      intro x hx y hy a b ha hb hab
      show f (a • x + b • y) < 2
      rw [haff a b x y hab]
      have hx' : f x < 2 := hx
      have hy' : f y < 2 := hy
      rcases eq_or_lt_of_le ha with rfl | hap
      · linarith
      · have h1 : a * f x < a * 2 := mul_lt_mul_of_pos_left hx' hap
        have h2 : b * f y ≤ b * 2 := mul_le_mul_of_nonneg_left hy'.le hb
        linarith
    have hsub : (((s ∪ t : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) ⊆ {x : ℝ × ℝ | f x < 2} := by
      intro x hx
      rw [Finset.coe_union, Set.mem_union] at hx
      rcases hx with hxs | hxt
      · exact hs_lt x (subset_convexHull ℝ (s : Set (ℝ × ℝ)) hxs)
      · exact ht_lt x (subset_convexHull ℝ (t : Set (ℝ × ℝ)) hxt)
    intro x hx
    exact ne_of_lt (hconv.convexHull_subset_iff.mpr hsub hx)
  · have hs_gt : ∀ x ∈ convexHull ℝ (s : Set (ℝ × ℝ)), 2 < f x :=
      (affine_convex_avoid haff (convex_convexHull ℝ (s : Set (ℝ × ℝ))) hzs hs_av).2 hgt
    have ht_gt : ∀ x ∈ convexHull ℝ (t : Set (ℝ × ℝ)), 2 < f x :=
      (affine_convex_avoid haff (convex_convexHull ℝ (t : Set (ℝ × ℝ))) hzt ht_av).2 hgt
    have hconv : Convex ℝ {x : ℝ × ℝ | 2 < f x} := by
      intro x hx y hy a b ha hb hab
      show 2 < f (a • x + b • y)
      rw [haff a b x y hab]
      have hx' : 2 < f x := hx
      have hy' : 2 < f y := hy
      rcases eq_or_lt_of_le ha with rfl | hap
      · linarith
      · have h1 : a * 2 < a * f x := mul_lt_mul_of_pos_left hx' hap
        have h2 : b * 2 ≤ b * f y := mul_le_mul_of_nonneg_left hy'.le hb
        linarith
    have hsub : (((s ∪ t : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) ⊆ {x : ℝ × ℝ | 2 < f x} := by
      intro x hx
      rw [Finset.coe_union, Set.mem_union] at hx
      rcases hx with hxs | hxt
      · exact hs_gt x (subset_convexHull ℝ (s : Set (ℝ × ℝ)) hxs)
      · exact ht_gt x (subset_convexHull ℝ (t : Set (ℝ × ℝ)) hxt)
    intro x hx
    exact ne_of_gt (hconv.convexHull_subset_iff.mpr hsub hx)

private lemma solve_by_card :
    ∀ n : ℕ, ∀ F : Finset (Finset (ℝ × ℝ)), F.card = n →
      (∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2) →
      ∃ T : Finset (Finset (ℝ × ℝ)),
        U F ⊆ U T ∧
        (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
          Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) ∧
        (∀ p ∈ U T, ∀ q ∈ U T, ∀ r ∈ U T, D p q r ≠ 2) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hFcard hFD
    by_cases hdisj : ∀ s ∈ F, ∀ t ∈ F, s ≠ t →
        Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))
    · exact ⟨F, Set.Subset.rfl, hdisj, hFD⟩
    · push_neg at hdisj
      obtain ⟨s, hs, t, ht, hne, hndisj⟩ := hdisj
      rw [Set.not_disjoint_iff] at hndisj
      obtain ⟨z, hzs, hzt⟩ := hndisj
      set F' : Finset (Finset (ℝ × ℝ)) := insert (s ∪ t) ((F.erase s).erase t)
      have hcard_lt : F'.card < n := by
        have ht_er : t ∈ F.erase s := Finset.mem_erase.mpr ⟨hne.symm, ht⟩
        have hc1 : (F.erase s).card + 1 = F.card := Finset.card_erase_add_one hs
        have hc2 : ((F.erase s).erase t).card + 1 = (F.erase s).card :=
          Finset.card_erase_add_one ht_er
        have hc3 : F'.card ≤ ((F.erase s).erase t).card + 1 := Finset.card_insert_le _ _
        omega
      have hFF' : U F ⊆ U F' := by
        rintro p ⟨u, huF, hpu⟩
        by_cases hus : u = s
        · subst hus
          refine ⟨u ∪ t, Finset.mem_insert_self _ _, ?_⟩
          have hsub : (u : Set (ℝ × ℝ)) ⊆ ((u ∪ t : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
            rw [Finset.coe_union]
            exact Set.subset_union_left
          exact convexHull_mono hsub hpu
        · by_cases hut : u = t
          · subst hut
            refine ⟨s ∪ u, Finset.mem_insert_self _ _, ?_⟩
            have hsub : (u : Set (ℝ × ℝ)) ⊆ ((s ∪ u : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
              rw [Finset.coe_union]
              exact Set.subset_union_right
            exact convexHull_mono hsub hpu
          · refine ⟨u, Finset.mem_insert_of_mem ?_, hpu⟩
            exact Finset.mem_erase.mpr ⟨hut, Finset.mem_erase.mpr ⟨hus, huF⟩⟩
      have hF'_cases : ∀ p ∈ U F',
          p ∈ U F ∨ p ∈ convexHull ℝ (((s ∪ t : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) := by
        rintro p ⟨u, huF', hpu⟩
        rcases Finset.mem_insert.mp huF' with rfl | hu_er
        · exact Or.inr hpu
        · exact Or.inl ⟨u, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu_er), hpu⟩
      have hpass1 : ∀ p ∈ U F', ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2 := by
        intro p hp q hq r hr
        rcases hF'_cases p hp with hpF | hpst
        · exact hFD p hpF q hq r hr
        · exact affine_avoid_convexHull_union (D_aff_1 q r) hzs hzt
            (fun x hx => hFD x ⟨s, hs, hx⟩ q hq r hr)
            (fun x hx => hFD x ⟨t, ht, hx⟩ q hq r hr) p hpst
      have hpass2 : ∀ p ∈ U F', ∀ q ∈ U F', ∀ r ∈ U F, D p q r ≠ 2 := by
        intro p hp q hq r hr
        rcases hF'_cases q hq with hqF | hqst
        · exact hpass1 p hp q hqF r hr
        · exact affine_avoid_convexHull_union (D_aff_2 p r) hzs hzt
            (fun x hx => hpass1 p hp x ⟨s, hs, hx⟩ r hr)
            (fun x hx => hpass1 p hp x ⟨t, ht, hx⟩ r hr) q hqst
      have hpass3 : ∀ p ∈ U F', ∀ q ∈ U F', ∀ r ∈ U F', D p q r ≠ 2 := by
        intro p hp q hq r hr
        rcases hF'_cases r hr with hrF | hrst
        · exact hpass2 p hp q hq r hrF
        · exact affine_avoid_convexHull_union (D_aff_3 p q) hzs hzt
            (fun x hx => hpass2 p hp q hq x ⟨s, hs, hx⟩)
            (fun x hx => hpass2 p hp q hq x ⟨t, ht, hx⟩) r hrst
      obtain ⟨T, hF'T, hTdisj, hTD⟩ := ih F'.card hcard_lt F' rfl hpass3
      exact ⟨T, hFF'.trans hF'T, hTdisj, hTD⟩

end OMA.E352R2H1

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R2.H1 := by
  intro F hF
  exact OMA.E352R2H1.solve_by_card F.card F rfl hF
