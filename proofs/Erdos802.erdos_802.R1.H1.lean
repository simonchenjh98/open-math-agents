import OMAReductions.R_Erdos802_erdos_802_R1
import Mathlib

namespace OMA_Erdos802Bridge

open Real
open scoped Classical

private lemma sum_degree_eq_two_mul_orderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ v : Fin n, G.degree v) =
      2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card := by
  have hdeg : ∀ v : Fin n, G.degree v = (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  let A : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let A_lt : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2
  let A_gt : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ G.Adj p.1 p.2
  have hsum_pair : (∑ v : Fin n, G.degree v) = A.card := by
    simp_rw [hdeg, A, Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hunion : A = A_lt ∪ A_gt := by
    ext ⟨u, v⟩
    simp only [A, A_lt, A_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hgt, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hdisj : Disjoint A_lt A_gt := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [A_lt, A_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1.1 h2.1
  have hswap : A_gt.card = A_lt.card := by
    have himg : A_lt.image Prod.swap = A_gt := by
      ext ⟨u, v⟩
      simp only [A_lt, A_gt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b, ⟨hab, hadj⟩, rfl, rfl⟩
        exact ⟨hab, hadj.symm⟩
      · rintro ⟨hvu, hadj⟩
        exact ⟨v, u, ⟨hvu, hadj.symm⟩, rfl, rfl⟩
    rw [← himg, Finset.card_image_of_injective A_lt Prod.swap_injective]
  rw [hsum_pair, hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]

private lemma exists_indep_of_deg_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m → (∀ v ∈ S, G.degree v ≤ 7) →
      ∃ I : Finset (Fin n), I ⊆ S ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ S.card ≤ 8 * I.card
  | 0, S, hm, _ => by
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    exact ⟨∅, Finset.Subset.refl ∅, by simp, by simp⟩
  | m + 1, S, hm, hdeg => by
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨v, hv⟩
    · exact ⟨∅, Finset.Subset.refl ∅, by simp, by simp⟩
    · let S' : Finset (Fin n) := S.filter fun u => u ≠ v ∧ ¬ G.Adj v u
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hv_not : v ∉ S' := by simp [S']
      have hS'_lt : S'.card < S.card := by
        have hss : S' ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun heq => hv_not (heq ▸ hv)⟩
        exact Finset.card_lt_card hss
      have hrem_sub : S \ S' ⊆ insert v (G.neighborFinset v) := by
        intro u hu
        rw [Finset.mem_sdiff] at hu
        rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        by_cases huv : u = v
        · exact Or.inl huv
        · right
          by_contra hna
          exact hu.2 (Finset.mem_filter.mpr ⟨hu.1, huv, hna⟩)
      have hrem_card : (S \ S').card ≤ 8 := by
        have h1 : (S \ S').card ≤ (insert v (G.neighborFinset v)).card :=
          Finset.card_le_card hrem_sub
        have h2 : (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
          Finset.card_insert_le v (G.neighborFinset v)
        have h3 : (G.neighborFinset v).card = G.degree v := SimpleGraph.card_neighborFinset_eq_degree
        have h4 : G.degree v ≤ 7 := hdeg v hv
        omega
      have hS_split : S.card = S'.card + (S \ S').card := by
        have := Finset.card_sdiff_add_card_eq_card hS'_sub
        omega
      obtain ⟨I', hI'_sub, hI'_ind, hI'_card⟩ :=
        exists_indep_of_deg_le G m S' (by omega) (fun u hu => hdeg u (hS'_sub hu))
      refine ⟨insert v I', Finset.insert_subset hv (hI'_sub.trans hS'_sub), ?_, ?_⟩
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact G.loopless x
        · exact (Finset.mem_filter.mp (hI'_sub hy')).2.2
        · exact fun hadj => (Finset.mem_filter.mp (hI'_sub hx')).2.2 hadj.symm
        · exact hI'_ind x hx' y hy'
      · have hv_notI : v ∉ I' := fun h => hv_not (hI'_sub h)
        rw [Finset.card_insert_of_notMem hv_notI]
        omega

private lemma card_le_indepNum_of_no_adj {n : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)}
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) : I.card ≤ G.indepNum := by
  have hI : G.IsIndepSet (I : Set (Fin n)) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv _
    exact hind u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv)
  exact hI.card_le_indepNum

theorem main_proof : OMA.R_Erdos802_erdos_802_R1.H1 := by
  intro h_nat r
  by_cases hr3 : 3 ≤ r
  · obtain ⟨C, hC1, hC⟩ := h_nat r hr3
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
    refine ⟨(1 : ℝ) / (16 * (C : ℝ)), by positivity, ?_⟩
    intro n G hfree
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      let E : ℕ := (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card
      have hsum : (∑ v : Fin n, G.degree v) = 2 * E := sum_degree_eq_two_mul_orderedEdges G
      have havg : (G.averageDegree : ℝ) = (2 * (E : ℝ)) / (n : ℝ) := by
        simp only [SimpleGraph.averageDegree, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast,
          Fintype.card_fin]
        rw [← Nat.cast_sum, hsum]
        push_cast
        rfl
      have hc_pos : (0 : ℝ) < (1 : ℝ) / (16 * (C : ℝ)) := by positivity
      by_cases hle1 : 2 * E ≤ n
      · have hd_nonneg : (0 : ℝ) ≤ (G.averageDegree : ℝ) := by
          rw [havg]
          positivity
        have hd_le1 : (G.averageDegree : ℝ) ≤ 1 := by
          rw [havg, div_le_one hn_pos]
          exact_mod_cast hle1
        have hlog_le0 : Real.log (G.averageDegree : ℝ) ≤ 0 := Real.log_nonpos hd_nonneg hd_le1
        have hdiv_le0 : Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hlog_le0 hd_nonneg
        have hmul_le0 :
            ((1 : ℝ) / (16 * (C : ℝ))) *
              (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hdiv_le0) (Nat.cast_nonneg n)
        exact hmul_le0.trans (Nat.cast_nonneg _)
      · by_cases hlt4 : E < 2 * n
        · let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => G.degree v ≤ 7
          let H : Finset (Fin n) := Finset.univ.filter fun v : Fin n => ¬ G.degree v ≤ 7
          have hLH : L.card + H.card = n := by
            have h1 := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin n))) (fun v : Fin n => G.degree v ≤ 7)
            simpa [L, H] using h1
          have hH_bound : 8 * H.card ≤ 2 * E := by
            have h1 : 8 * H.card = ∑ _v ∈ H, 8 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
            have h2 : (∑ _v ∈ H, 8) ≤ ∑ v ∈ H, G.degree v := by
              apply Finset.sum_le_sum
              intro v hv
              have hnot : ¬ G.degree v ≤ 7 := (Finset.mem_filter.mp hv).2
              omega
            have h3 : (∑ v ∈ H, G.degree v) ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)), G.degree v :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ H)
            omega
          obtain ⟨I, _, hI_ind, hL_le⟩ :=
            exists_indep_of_deg_le G L.card L le_rfl (fun v hv => (Finset.mem_filter.mp hv).2)
          have hI_le : I.card ≤ G.indepNum := card_le_indepNum_of_no_adj hI_ind
          have hn_le16 : n ≤ 16 * G.indepNum := by omega
          have hn_le16R : (n : ℝ) ≤ 16 * (G.indepNum : ℝ) := by exact_mod_cast hn_le16
          have hd_pos : (0 : ℝ) < (G.averageDegree : ℝ) := by
            rw [havg]
            have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
            positivity
          have hlog_div_le1 : Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ) ≤ 1 := by
            rw [div_le_one hd_pos]
            have := Real.log_le_sub_one_of_pos hd_pos
            linarith
          have hc_le16 : (1 : ℝ) / (16 * (C : ℝ)) ≤ 1 / 16 := by
            apply one_div_le_one_div_of_le (by norm_num)
            have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
            linarith
          have hstep1 :
              ((1 : ℝ) / (16 * (C : ℝ))) *
                (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) ≤ 1 / 16 :=
            (mul_le_mul_of_nonneg_left hlog_div_le1 hc_pos.le).trans (by linarith)
          have hstep2 :
              ((1 : ℝ) / (16 * (C : ℝ))) *
                (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤
                (1 / 16 : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hstep1 (Nat.cast_nonneg n)
          linarith
        · have h2n_le_E : 2 * n ≤ E := by omega
          have hfree_fin :
              ∀ s : Finset (Fin n), s.card = r → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v := by
            intro s hs
            by_contra hno
            push_neg at hno
            have hcl : G.IsNClique r s := by
              refine ⟨?_, hs⟩
              intro u hu v hv huv
              exact hno u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv
            exact hfree s hcl
          obtain ⟨I, hI_ind, hI_bound⟩ := hC n G hfree_fin hn1 h2n_le_E
          have hI_le : I.card ≤ G.indepNum := card_le_indepNum_of_no_adj hI_ind
          let m : ℕ := 2 * E / n
          have hm4 : 4 ≤ m := by
            dsimp only [m]
            exact (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by omega)
          have hlog2_ge2 : 2 ≤ Nat.log 2 m :=
            Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ m)
          have hm_lt_pow : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
          have h2E_lt : 2 * E < n * 2 ^ (2 * Nat.log 2 m) := by
            have hdivmod : n * m + 2 * E % n = 2 * E := Nat.div_add_mod (2 * E) n
            have hmod : 2 * E % n < n := Nat.mod_lt (2 * E) (by omega)
            have h1 : 2 * E < n * (m + 1) := by nlinarith
            have h2 : m + 1 ≤ 2 * m := by omega
            have h3 : 2 * m < 2 * 2 ^ (Nat.log 2 m + 1) := by omega
            have h4 : 2 * 2 ^ (Nat.log 2 m + 1) = 2 ^ (Nat.log 2 m + 2) := by
              rw [pow_succ, mul_comm]
            have h5 : 2 ^ (Nat.log 2 m + 2) ≤ 2 ^ (2 * Nat.log 2 m) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h6 : m + 1 ≤ 2 ^ (2 * Nat.log 2 m) := by omega
            have h7 : n * (m + 1) ≤ n * 2 ^ (2 * Nat.log 2 m) := Nat.mul_le_mul_left n h6
            omega
          have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
          have hd_pos : (0 : ℝ) < (G.averageDegree : ℝ) := by
            rw [havg]
            positivity
          have hd_le_pow : (G.averageDegree : ℝ) ≤ (2 : ℝ) ^ (2 * Nat.log 2 m) := by
            rw [havg, div_le_iff₀ hn_pos]
            have h2E_leR : (2 * (E : ℝ)) ≤ (n : ℝ) * (2 : ℝ) ^ (2 * Nat.log 2 m) := by
              exact_mod_cast h2E_lt.le
            linarith
          have hlog_le : Real.log (G.averageDegree : ℝ) ≤ 2 * (Nat.log 2 m : ℝ) := by
            have h1 : Real.log (G.averageDegree : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * Nat.log 2 m)) :=
              Real.log_le_log hd_pos hd_le_pow
            rw [Real.log_pow] at h1
            have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            have h2 : ((2 * Nat.log 2 m : ℕ) : ℝ) * Real.log 2 ≤ ((2 * Nat.log 2 m : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
            have h3 : ((2 * Nat.log 2 m : ℕ) : ℝ) * 1 = 2 * (Nat.log 2 m : ℝ) := by
              push_cast
              ring
            linarith
          have hlog_nonneg : 0 ≤ Real.log (G.averageDegree : ℝ) := by
            apply Real.log_nonneg
            rw [havg, one_le_div hn_pos]
            exact_mod_cast (by omega : n ≤ 2 * E)
          have hI_R : (n : ℝ) ^ 2 * (Nat.log 2 m : ℝ) ≤ (C : ℝ) * (E : ℝ) * (I.card : ℝ) := by
            exact_mod_cast hI_bound
          have hmain_dense :
              (1 / (C : ℝ)) * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤
                (I.card : ℝ) := by
            have hCE_pos : (0 : ℝ) < (C : ℝ) * (2 * (E : ℝ)) := by positivity
            have hrew :
                (1 / (C : ℝ)) * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) =
                  ((n : ℝ) ^ 2 * Real.log (G.averageDegree : ℝ)) / ((C : ℝ) * (2 * (E : ℝ))) := by
              rw [havg]
              field_simp [hC_pos.ne', hE_pos.ne', hn_pos.ne']
              ring
            rw [hrew, div_le_iff₀ hCE_pos]
            have hstep :
                (n : ℝ) ^ 2 * Real.log (G.averageDegree : ℝ) ≤
                  (n : ℝ) ^ 2 * (2 * (Nat.log 2 m : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le (sq_nonneg (n : ℝ))
            linarith
          have hscale :
              ((1 : ℝ) / (16 * (C : ℝ))) *
                (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤
                (1 / (C : ℝ)) * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) := by
            have hc_le : (1 : ℝ) / (16 * (C : ℝ)) ≤ 1 / (C : ℝ) := by
              apply one_div_le_one_div_of_le hC_pos
              linarith
            have hnn : 0 ≤ (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) := by
              positivity
            have h1 := mul_le_mul_of_nonneg_right hc_le hnn
            simpa only [mul_assoc] using h1
          have hI_leR : (I.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hI_le
          linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro n G hfree
    have hrcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrcases with rfl | rfl | rfl
    · exfalso
      exact hfree ∅ ⟨by simp, by simp⟩
    · by_cases hn0 : n = 0
      · subst hn0
        simp
      · exfalso
        exact hfree {⟨0, by omega⟩} ⟨by simp, by simp⟩
    · have hno_adj : ∀ u v : Fin n, ¬ G.Adj u v := by
        intro u v hadj
        have hne : u ≠ v := G.ne_of_adj hadj
        have hcl : G.IsNClique 2 ({u, v} : Finset (Fin n)) := by
          refine ⟨?_, Finset.card_pair hne⟩
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hadj
          · exact hadj.symm
          · exact absurd rfl hxy
        exact hfree {u, v} hcl
      have hdeg0 : ∀ v : Fin n, G.degree v = 0 := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hempty : G.neighborFinset v = ∅ := by
          ext w
          simp [SimpleGraph.mem_neighborFinset, hno_adj]
        rw [hempty]
        rfl
      have havg0 : (G.averageDegree : ℝ) = 0 := by
        simp [SimpleGraph.averageDegree, hdeg0]
      simp [havg0]

end OMA_Erdos802Bridge

theorem OMA.solution : OMA.R_Erdos802_erdos_802_R1.H1 :=
  OMA_Erdos802Bridge.main_proof
