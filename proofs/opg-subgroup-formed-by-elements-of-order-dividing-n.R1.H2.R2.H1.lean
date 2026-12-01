import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.H1 := by
  intro G _ _ K hK n _ hcop
  refine ⟨?_, ?_⟩
  · -- Part 1: Root lifting via Bezout's identity for coprime |K| and n
    let k : ℕ := Nat.card K
    let u : ℤ := Nat.gcdA k n
    let v : ℤ := Nat.gcdB k n
    have hbez : (1 : ℤ) = (k : ℤ) * u + (n : ℤ) * v := by
      have hg : (Nat.gcd k n : ℤ) = (k : ℤ) * u + (n : ℤ) * v := Nat.gcd_eq_gcd_ab k n
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      exact hg
    let lift : G ⧸ K → G := fun y => (QuotientGroup.mk'_surjective (N := K) y).choose
    have hlift : ∀ y : G ⧸ K, QuotientGroup.mk' K (lift y) = y :=
      fun y => (QuotientGroup.mk'_surjective (N := K) y).choose_spec
    let f : G ⧸ K → G := fun y => (lift y) ^ ((k : ℤ) * u)
    have hmk : ∀ y : G ⧸ K, y ^ n = 1 → QuotientGroup.mk' K (f y) = y := by
      intro y hy
      change QuotientGroup.mk' K ((lift y) ^ ((k : ℤ) * u)) = y
      rw [map_zpow, hlift y]
      have h1 : y ^ (1 : ℤ) = y ^ ((k : ℤ) * u + (n : ℤ) * v) := congrArg (y ^ ·) hbez
      rw [zpow_one, zpow_add, zpow_mul y (n : ℤ) v, zpow_natCast, hy, one_zpow, mul_one] at h1
      exact h1.symm
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_
    · intro y hy
      change (f y) ^ n = 1
      have hy' : y ^ n = 1 := hy
      have hgn : (lift y) ^ n ∈ K := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' K ((lift y) ^ n) = 1
        rw [map_pow, hlift y]
        exact hy')
      have hgnk : ((lift y) ^ n) ^ k = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard hgn)
      have hexp : ((k : ℤ) * u) * (n : ℤ) = ((n : ℤ) * (k : ℤ)) * u := by ring
      calc
        ((lift y) ^ ((k : ℤ) * u)) ^ n
            = ((lift y) ^ ((k : ℤ) * u)) ^ (n : ℤ) := (zpow_natCast _ n).symm
        _ = (lift y) ^ (((k : ℤ) * u) * (n : ℤ)) := (zpow_mul _ _ _).symm
        _ = (lift y) ^ (((n : ℤ) * (k : ℤ)) * u) := by rw [hexp]
        _ = ((lift y) ^ ((n : ℤ) * (k : ℤ))) ^ u := zpow_mul _ _ _
        _ = (((lift y) ^ (n : ℤ)) ^ (k : ℤ)) ^ u := by rw [zpow_mul (lift y) (n : ℤ) (k : ℤ)]
        _ = (((lift y) ^ n) ^ k) ^ u := by rw [zpow_natCast, zpow_natCast]
        _ = (1 : G) ^ u := by rw [hgnk]
        _ = 1 := one_zpow u
    · intro y₁ hy₁ y₂ hy₂ hfeq
      rw [← hmk y₁ hy₁, ← hmk y₂ hy₂, hfeq]
  · -- Part 2: Subgroup lifting via Schur-Zassenhaus in the preimage subgroup P
    intro J hJ
    let P : Subgroup G := J.comap (QuotientGroup.mk' K)
    have hKP : K ≤ P := by
      intro x hx
      show QuotientGroup.mk' K x ∈ J
      have hx1 : QuotientGroup.mk' K x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [hx1]
      exact J.one_mem
    let N : Subgroup P := K.subgroupOf P
    haveI hN_norm : N.Normal :=
      ⟨fun x hx y => hK.conj_mem x.1 hx y.1⟩
    have hcardN : Nat.card N = Nat.card K := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hKP x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hcardP : Nat.card P = Nat.card K * n := by
      calc
        Nat.card P = Nat.card K * Nat.card J :=
          OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.card_preimage K (J : Set (G ⧸ K))
        _ = Nat.card K * n := congrArg (Nat.card K * ·) hJ
    have hN_idx : N.index = n := by
      have hlag : Nat.card P = N.index * Nat.card N := by
        rw [Subgroup.index_eq_card]
        exact N.card_eq_card_quotient_mul_card_subgroup
      rw [hcardP, hcardN] at hlag
      have hpos : 0 < Nat.card K := Nat.card_pos
      exact Nat.eq_of_mul_eq_mul_right hpos (hlag.symm.trans (mul_comm _ _))
    have hcopN : (Nat.card N).Coprime N.index := by
      rw [hcardN, hN_idx]
      exact hcop
    obtain ⟨H', hH'⟩ := Subgroup.exists_right_complement'_of_coprime (N := N) hcopN
    have hH'_card : Nat.card H' = n := hH'.symm.index_eq_card.symm.trans hN_idx
    have hmap_card : Nat.card (H'.map P.subtype) = Nat.card H' := by
      symm
      refine Nat.card_congr (Equiv.ofBijective
        (fun x : H' => (⟨x.1.1, Subgroup.mem_map_of_mem P.subtype x.2⟩ : H'.map P.subtype))
        ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h)),
         fun ⟨g, hg⟩ => by
           rcases Subgroup.mem_map.mp hg with ⟨y, hy, rfl⟩
           exact ⟨⟨y, hy⟩, rfl⟩⟩)
    exact ⟨H'.map P.subtype, hmap_card.trans hH'_card⟩
