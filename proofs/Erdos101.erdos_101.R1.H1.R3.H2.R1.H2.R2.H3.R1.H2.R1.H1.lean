import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1

namespace OMA.Erdos101_R1_H1_Proof
open EuclideanGeometry MvPolynomial Finset
open scoped Classical

private def expFn (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma expFn_apply_zero (a b : ℕ) : expFn a b 0 = a := by
  simp [expFn, Finsupp.single_apply]

private lemma expFn_apply_one (a b : ℕ) : expFn a b 1 = b := by
  simp [expFn, Finsupp.single_apply]

private lemma expFn_sum (a b : ℕ) : (expFn a b).sum (fun _ e => e) = a + b := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, expFn_apply_zero, expFn_apply_one]

private def triSet (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p => p.1 + p.2 ≤ d)

private lemma triSet_card (d : ℕ) : (triSet d).card = (d + 2).choose 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    let diag : Finset (ℕ × ℕ) := (Finset.range (d + 2)).image (fun a => (a, d + 1 - a))
    have hunion : triSet (d + 1) = triSet d ∪ diag := by
      ext ⟨a, b⟩
      simp only [triSet, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hle : a + b ≤ d
        · exact Or.inl ⟨⟨by omega, by omega⟩, hle⟩
        · refine Or.inr ⟨a, by omega, ?_⟩
          exact Prod.ext rfl (by omega)
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨x, hx, hxeq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have h1 : x = a := congrArg Prod.fst hxeq
          have h2 : d + 1 - x = b := congrArg Prod.snd hxeq
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint (triSet d) diag := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [triSet, Finset.mem_filter] at h1
      simp only [diag, Finset.mem_image, Finset.mem_range] at h2
      obtain ⟨x, hx, hxeq⟩ := h2
      have hx1 : x = a := congrArg Prod.fst hxeq
      have hx2 : d + 1 - x = b := congrArg Prod.snd hxeq
      omega
    have hdiag : diag.card = d + 2 := by
      rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h), Finset.card_range]
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hdiag]
    have hch : (d + 1 + 2).choose 2 = (d + 2).choose 1 + (d + 2).choose 2 :=
      Nat.choose_succ_succ (d + 2) 1
    rw [Nat.choose_one_right] at hch
    omega

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ)
    (e : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff e (∑ i ∈ s, f i) = ∑ i ∈ s, MvPolynomial.coeff e (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.coeff_add, ih]

private lemma mon_sum_ne_zero (I : Finset (ℕ × ℕ)) (c : I → ℝ) (hc : c ≠ 0) :
    (∑ p : I, c p • MvPolynomial.monomial (expFn p.1.1 p.1.2) (1 : ℝ)) ≠ 0 := by
  intro hzero
  apply hc
  funext q
  have hcoeff := congrArg (MvPolynomial.coeff (expFn q.1.1 q.1.2)) hzero
  rw [MvPolynomial.coeff_zero, coeff_finset_sum] at hcoeff
  have hterm : ∀ p : I,
      MvPolynomial.coeff (expFn q.1.1 q.1.2)
        (c p • MvPolynomial.monomial (expFn p.1.1 p.1.2) (1 : ℝ)) =
      if p = q then c p else 0 := by
    intro p
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp
    · have hne : expFn p.1.1 p.1.2 ≠ expFn q.1.1 q.1.2 := by
        intro heq
        apply hpq
        apply Subtype.ext
        apply Prod.ext
        · have h0 := congrArg (fun f => f 0) heq
          rw [expFn_apply_zero, expFn_apply_zero] at h0
          exact h0
        · have h1 := congrArg (fun f => f 1) heq
          rw [expFn_apply_one, expFn_apply_one] at h1
          exact h1
      simp [hpq, hne]
  simp_rw [hterm] at hcoeff
  simpa using hcoeff

private lemma exists_ne_zero_ker_fin :
    ∀ {n m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)), n < m →
      ∃ c : Fin m → ℝ, c ≠ 0 ∧ L c = 0
  | 0, m, L, hm => by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have h0 := congrFun h ⟨0, hm⟩
      norm_num at h0
    · funext i
      exact Fin.elim0 i
  | n + 1, m, L, hnm => by
    let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun c => L c ⟨n, Nat.lt_succ_self n⟩
        map_add' := fun a b => by simp
        map_smul' := fun r a => by simp }
    let L' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun c i => L c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        map_add' := fun a b => by funext i; simp
        map_smul' := fun r a => by funext i; simp }
    by_cases hφ0 : ∀ k : Fin m, φ (Pi.single k 1) = 0
    · obtain ⟨c, hc_ne, hcL'⟩ := exists_ne_zero_ker_fin L' (by omega)
      refine ⟨c, hc_ne, ?_⟩
      funext i
      by_cases hi : i.val < n
      · have h := congrFun hcL' ⟨i.val, hi⟩
        have heq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (n + 1)) = i := Fin.ext rfl
        simpa [L', heq] using h
      · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by omega)
        rw [hieq]
        have hc_decomp : c = ∑ k : Fin m, c k • Pi.single k (1 : ℝ) := by
          funext j
          rw [Finset.sum_apply]
          simp [Pi.single_apply]
        change φ c = 0
        rw [hc_decomp, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_smul, hφ0 k, smul_zero]
    · push_neg at hφ0
      obtain ⟨k, hk⟩ := hφ0
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      let idx (i : Fin m') : Fin (m' + 1) :=
        if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hidx_ne_k : ∀ j : Fin m', idx j ≠ k := by
        intro j h
        have hv := congrArg Fin.val h
        dsimp only [idx] at hv
        split_ifs at hv <;> omega
      have hidx_inj : ∀ i j : Fin m', idx i = idx j → i = j := by
        intro i j h
        have hv := congrArg Fin.val h
        dsimp only [idx] at hv
        split_ifs at hv <;> exact Fin.ext (by omega)
      let w (i : Fin m') : Fin (m' + 1) → ℝ :=
        Pi.single (idx i) 1 - (φ (Pi.single (idx i) 1) / φ (Pi.single k 1)) • Pi.single k 1
      have hφw : ∀ i : Fin m', φ (w i) = 0 := by
        intro i
        dsimp only [w]
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hk, sub_self]
      let emb : (Fin m' → ℝ) →ₗ[ℝ] (Fin (m' + 1) → ℝ) :=
        { toFun := fun a => ∑ i : Fin m', a i • w i
          map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
      have hemb_eval : ∀ (a : Fin m' → ℝ) (j : Fin m'), emb a (idx j) = a j := by
        intro a j
        dsimp only [emb]
        rw [Finset.sum_apply]
        have hterm : ∀ i : Fin m', (a i • w i) (idx j) = if i = j then a i else 0 := by
          intro i
          have hne_k : idx j ≠ k := hidx_ne_k j
          dsimp only [w]
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, hne_k,
            ↓reduceIte, mul_zero, sub_zero]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : idx j ≠ idx i := fun h => hij (hidx_inj j i h).symm
            simp [hij, hne]
        simp_rw [hterm]
        simp
      obtain ⟨a, ha_ne, haL⟩ := exists_ne_zero_ker_fin (L'.comp emb) (by omega)
      refine ⟨emb a, ?_, ?_⟩
      · intro h0
        apply ha_ne
        funext j
        have h := congrFun h0 (idx j)
        rw [hemb_eval] at h
        exact h
      · funext i
        by_cases hi : i.val < n
        · have h := congrFun haL ⟨i.val, hi⟩
          have heq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (n + 1)) = i := Fin.ext rfl
          simpa [L', heq] using h
        · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by omega)
          rw [hieq]
          change φ (emb a) = 0
          dsimp only [emb]
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul, hφw j, smul_zero]

private lemma dependent_exists_index {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (v : Fin m → E) (hdep : ¬ LinearIndependent ℝ v) :
    ∃ j : Fin m, v j ∈ Submodule.span ℝ
      (Set.range (fun i : Fin j.val => v ⟨i.val, lt_trans i.isLt j.isLt⟩)) := by
  rw [Fintype.linearIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨c, hsum, i₀, hi₀⟩ := hdep
  let S : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let j : Fin m := S.max' hSne
  have hjS : j ∈ S := Finset.max'_mem S hSne
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hjS).2
  have hzero_gt : ∀ i : Fin m, j < i → c i = 0 := by
    intro i hji
    by_contra hci
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
    have hle : i ≤ j := Finset.le_max' S i hiS
    exact not_lt_of_ge hle hji
  let L : Finset (Fin m) := Finset.univ.filter (fun i => i < j)
  have hsum_split : c j • v j + ∑ i ∈ L, c i • v i = 0 := by
    have hsub : ∑ i ∈ Finset.univ, c i • v i = ∑ i ∈ insert j L, c i • v i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hnot
      have hne : i ≠ j := fun h => hnot (h ▸ Finset.mem_insert_self j L)
      have hnlt : ¬ i < j := fun h =>
        hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hnlt) hne.symm
      rw [hzero_gt i hgt, zero_smul]
    have hjnotL : j ∉ L := by simp [L]
    rw [hsub, Finset.sum_insert hjnotL] at hsum
    exact hsum
  have hvj : v j = ∑ i ∈ L, (-(c j)⁻¹ * c i) • v i := by
    have h1 : c j • v j = -(∑ i ∈ L, c i • v i) := eq_neg_of_add_eq_zero_left hsum_split
    have h2 : (c j)⁻¹ • (c j • v j) = (c j)⁻¹ • (-(∑ i ∈ L, c i • v i)) :=
      congrArg ((c j)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hcj, one_smul, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, neg_mul, neg_smul]
  refine ⟨j, ?_⟩
  rw [hvj]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hij : i < j := (Finset.mem_filter.mp hi).2
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i.val, hij⟩, congrArg v (Fin.ext rfl)⟩

private theorem main_H1 :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro d U δ hδ hUne hbad
  let m : ℕ := (d + 2).choose 2
  let V := restrictTotalDegree (Fin 2) ℝ d
  let row (p : ℝ²) : V →ₗ[ℝ] ℝ :=
    (aeval (R := ℝ) (fun i => p i)).toLinearMap.comp V.subtype
  have hm_pos_nat : 0 < m := Nat.choose_pos (by omega : 2 ≤ d + 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hU_pos_nat : 0 < U.card := Finset.card_pos.mpr hUne
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_pos_nat
  let W (j : Fin m) (r : Fin m → U) : Submodule ℝ (V →ₗ[ℝ] ℝ) :=
    Submodule.span ℝ (Set.range (fun i : Fin j.val => row (r ⟨i.val, lt_trans i.isLt j.isLt⟩).val))
  let Bad := (Finset.univ : Finset (Fin m → U)).filter
    (fun t => ¬ LinearIndependent ℝ (fun j => row (t j).val))
  let BadAt (j : Fin m) := (Finset.univ : Finset (Fin m → U)).filter
    (fun t => row (t j).val ∈ W j t)
  have hBad_sub : Bad ⊆ Finset.univ.biUnion BadAt := by
    intro t ht
    have hdep : ¬ LinearIndependent ℝ (fun j => row (t j).val) := (Finset.mem_filter.mp ht).2
    obtain ⟨j, hj⟩ := dependent_exists_index (fun j => row (t j).val) hdep
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hBad_le : (Bad.card : ℝ) ≤ ∑ j : Fin m, ((BadAt j).card : ℝ) := by
    have hnat : Bad.card ≤ ∑ j : Fin m, (BadAt j).card :=
      (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hex_j : ∃ j : Fin m, δ * (U.card : ℝ) ^ m / (m : ℝ) ≤ ((BadAt j).card : ℝ) := by
    by_contra hno
    push_neg at hno
    have hsum_lt : ∑ j : Fin m, ((BadAt j).card : ℝ) <
        ∑ _j : Fin m, (δ * (U.card : ℝ) ^ m / (m : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun j _ => hno j
      exact ⟨⟨0, hm_pos_nat⟩, Finset.mem_univ _⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hm_pos)] at hsum_lt
    have hbad' : δ * (U.card : ℝ) ^ m ≤ (Bad.card : ℝ) := hbad
    linarith
  obtain ⟨j, hj_card⟩ := hex_j
  have hW_update : ∀ (r : Fin m → U) (u : U), W j (Function.update r j u) = W j r := by
    intro r u
    dsimp only [W]
    congr 1
    ext φ
    simp only [Set.mem_range]
    constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
    · have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ j := by
        intro h; exact ne_of_lt i.isLt (congrArg Fin.val h)
      simp [hne]
    · have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ j := by
        intro h; exact ne_of_lt i.isLt (congrArg Fin.val h)
      simp [hne]
  have hcard_U_filter : ∀ r : Fin m → U,
      (U.filter (fun p => row p ∈ W j r)).card =
      ((Finset.univ : Finset U).filter (fun u => row u.val ∈ W j r)).card := by
    intro r
    symm
    refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨u.2, hu.2⟩
    · intro u₁ _ u₂ _ heq
      exact Subtype.ext heq
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
  have hpair_eq :
      ((Finset.univ : Finset ((Fin m → U) × U)).filter (fun ru => row ru.2.val ∈ W j ru.1)).card =
      ((BadAt j) ×ˢ (Finset.univ : Finset U)).card := by
    refine Finset.card_bij (fun ru _ => (Function.update ru.1 j ru.2, ru.1 j)) ?_ ?_ ?_
    · intro ru hru
      rw [Finset.mem_filter] at hru
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hW_update]
      simpa using hru.2
    · intro a _ b _ heq
      have h1 : Function.update a.1 j a.2 = Function.update b.1 j b.2 := congrArg Prod.fst heq
      have h2 : a.1 j = b.1 j := congrArg Prod.snd heq
      have ha2 : a.2 = b.2 := by
        have := congrFun h1 j
        simpa using this
      have ha1 : a.1 = b.1 := by
        funext i
        by_cases hij : i = j
        · subst hij; exact h2
        · have := congrFun h1 i
          simpa [hij] using this
      exact Prod.ext ha1 ha2
    · intro tw htw
      rw [Finset.mem_product] at htw
      have ht := (Finset.mem_filter.mp htw.1).2
      refine ⟨(Function.update tw.1 j tw.2, tw.1 j), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hW_update]
        exact ht
      · apply Prod.ext
        · funext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        · simp
  have hsum_rows_nat :
      ∑ r : Fin m → U, (U.filter (fun p => row p ∈ W j r)).card = (BadAt j).card * U.card := by
    calc ∑ r : Fin m → U, (U.filter (fun p => row p ∈ W j r)).card
        = ∑ r : Fin m → U, ((Finset.univ : Finset U).filter (fun u => row u.val ∈ W j r)).card :=
          Finset.sum_congr rfl fun r _ => hcard_U_filter r
      _ = ((Finset.univ : Finset ((Fin m → U) × U)).filter
            (fun ru => row ru.2.val ∈ W j ru.1)).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.card_filter]
      _ = ((BadAt j) ×ˢ (Finset.univ : Finset U)).card := hpair_eq
      _ = (BadAt j).card * U.card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_coe]
  have hsum_rows :
      ∑ r : Fin m → U, ((U.filter (fun p => row p ∈ W j r)).card : ℝ) =
      ((BadAt j).card : ℝ) * (U.card : ℝ) := by
    exact_mod_cast hsum_rows_nat
  have hex_r : ∃ r : Fin m → U,
      δ * (U.card : ℝ) / (m : ℝ) ≤ ((U.filter (fun p => row p ∈ W j r)).card : ℝ) := by
    by_contra hno
    push_neg at hno
    have hne_fun : (Finset.univ : Finset (Fin m → U)).Nonempty := by
      obtain ⟨u0, hu0⟩ := hUne
      exact ⟨fun _ => ⟨u0, hu0⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ r : Fin m → U, ((U.filter (fun p => row p ∈ W j r)).card : ℝ) <
        ∑ _r : Fin m → U, (δ * (U.card : ℝ) / (m : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne_fun fun r _ => hno r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, hsum_rows] at hsum_lt
    have hmul : (U.card : ℝ) ^ m * (δ * (U.card : ℝ) / (m : ℝ)) ≤
        ((BadAt j).card : ℝ) * (U.card : ℝ) := by
      have hl : (δ * (U.card : ℝ) ^ m / (m : ℝ)) * (U.card : ℝ) ≤
          ((BadAt j).card : ℝ) * (U.card : ℝ) :=
        mul_le_mul_of_nonneg_right hj_card (le_of_lt hU_pos)
      have heq : (U.card : ℝ) ^ m * (δ * (U.card : ℝ) / (m : ℝ)) =
          (δ * (U.card : ℝ) ^ m / (m : ℝ)) * (U.card : ℝ) := by ring
      linarith
    linarith
  obtain ⟨r, hr_card⟩ := hex_r
  let I : Finset (ℕ × ℕ) := triSet d
  have hIcard : I.card = m := triSet_card d
  let eI : I ≃ Fin m := (Fintype.equivFin I).trans (finCongr (by rw [Fintype.card_coe, hIcard]))
  let monV (p : I) : V :=
    ⟨MvPolynomial.monomial (expFn p.1.1 p.1.2) (1 : ℝ), by
      rw [MvPolynomial.mem_restrictTotalDegree,
        MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : ℝ) ≠ 0), expFn_sum]
      exact (Finset.mem_filter.mp p.2).2⟩
  let toV : (Fin m → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c => ∑ p : I, c (eI p) • monV p
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin j.val → ℝ) :=
    { toFun := fun c i => row (r ⟨i.val, lt_trans i.isLt j.isLt⟩).val (toV c)
      map_add' := fun c₁ c₂ => by
        funext i
        simp only [Pi.add_apply, map_add]
      map_smul' := fun a c => by
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_eq_mul] }
  obtain ⟨c, hc_ne, hLc⟩ := exists_ne_zero_ker_fin L j.isLt
  let F_V : V := toV c
  let F : MvPolynomial (Fin 2) ℝ := F_V.val
  have hF_eq : F = ∑ p : I, c (eI p) • MvPolynomial.monomial (expFn p.1.1 p.1.2) (1 : ℝ) := by
    have hsub : V.subtype F_V = ∑ p : I, c (eI p) • V.subtype (monV p) := by
      dsimp only [F_V, toV]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul]
    exact hsub
  have hc_comp_ne : (fun p : I => c (eI p)) ≠ 0 := by
    intro h0
    apply hc_ne
    funext k
    have := congrFun h0 (eI.symm k)
    simpa using this
  have hF_ne : F ≠ 0 := by
    rw [hF_eq]
    exact mon_sum_ne_zero I (fun p => c (eI p)) hc_comp_ne
  have hF_deg : F.totalDegree ≤ d := MvPolynomial.mem_restrictTotalDegree.mp F_V.2
  let K : Submodule ℝ (V →ₗ[ℝ] ℝ) :=
    { carrier := {φ | φ F_V = 0}
      add_mem' := fun {φ ψ} hφ hψ => by
        change (φ + ψ) F_V = 0
        rw [LinearMap.add_apply, hφ, hψ, add_zero]
      zero_mem' := by
        change (0 : V →ₗ[ℝ] ℝ) F_V = 0
        rfl
      smul_mem' := fun a {φ} hφ => by
        change (a • φ) F_V = 0
        rw [LinearMap.smul_apply, hφ, smul_zero] }
  have hW_le : W j r ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact congrFun hLc i
  have hsub_zero : U.filter (fun p => row p ∈ W j r) ⊆
      U.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have h0 : row p F_V = 0 := hW_le hp.2
    have hev : row p F_V = MvPolynomial.eval (fun i => p i) F := by
      dsimp only [row, F]
      exact congrFun (MvPolynomial.coe_aeval_eq_eval (fun i => p i)) F_V.val
    rw [← hev]
    exact h0
  refine ⟨F, hF_ne, hF_deg, ?_⟩
  have hcard_le : ((U.filter (fun p => row p ∈ W j r)).card : ℝ) ≤
      ((U.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_zero
  exact hr_card.trans hcard_le

end OMA.Erdos101_R1_H1_Proof

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1.H1 :=
  OMA.Erdos101_R1_H1_Proof.main_H1
