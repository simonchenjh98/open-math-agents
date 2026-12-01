import OMAReductions.R_erdos_558_R1
import Mathlib

open OMA.S_erdos_558

theorem OMA.solution : OMA.R_erdos_558_R1.H1 := by
  intro k s t hk hs ht
  have hnonempty : {m : ℕ | Forces k s t m}.Nonempty := by
    let a : ℕ := k * s
    let b : ℕ := (t - 1) * (k * 2 ^ a) + 1
    let m : ℕ := a + b
    refine ⟨m, ?_⟩
    intro c
    let L : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => x.val < a)
    let Rset : Finset (Fin m) := Finset.univ.filter (fun y : Fin m => a ≤ y.val)
    have hL_card : L.card = a := by
      let embL : Fin a ↪ Fin m :=
        ⟨fun i => ⟨i.val, by omega⟩, fun i j hij => Fin.ext (congrArg Fin.val hij)⟩
      have hLeq : L = Finset.univ.map embL := by
        ext x
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embL,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.isLt
      rw [hLeq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hR_card : Rset.card = b := by
      let embR : Fin b ↪ Fin m :=
        ⟨fun i => ⟨a + i.val, by omega⟩, fun i j hij => Fin.ext (by
          have hval : a + i.val = a + j.val := congrArg Fin.val hij
          omega)⟩
      have hReq : Rset = Finset.univ.map embR := by
        ext y
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embR,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hy
          refine ⟨⟨y.val - a, by omega⟩, Fin.ext ?_⟩
          dsimp
          omega
        · rintro ⟨i, rfl⟩
          dsimp
          omega
      rw [hReq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hstep1 : ∀ y ∈ Rset, ∃ p : Fin k × Finset (Fin m),
        p.2 ⊆ L ∧ p.2.card = s ∧ ∀ x ∈ p.2, c s(x, y) = p.1 := by
      intro y _
      have hmul : (Finset.univ : Finset (Fin k)).card * (s - 1) < L.card := by
        rw [Finset.card_univ, Fintype.card_fin, hL_card]
        have hks : k * (s - 1) + k = k * s := by
          calc k * (s - 1) + k = k * (s - 1 + 1) := by ring
            _ = k * s := by rw [Nat.sub_add_cancel hs]
        dsimp [a]
        omega
      obtain ⟨i, _, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := L) (t := (Finset.univ : Finset (Fin k))) (f := fun x => c s(x, y))
        (fun _ _ => Finset.mem_univ _) hmul
      have hge : s ≤ (L.filter (fun x => c s(x, y) = i)).card := by omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
      refine ⟨(i, S), Finset.Subset.trans hSsub (Finset.filter_subset _ L), hScard, ?_⟩
      intro x hx
      exact (Finset.mem_filter.mp (hSsub hx)).2
    let pick : Fin m → Fin k × Finset (Fin m) := fun y =>
      if hy : y ∈ Rset then (hstep1 y hy).choose else (⟨0, by omega⟩, ∅)
    let U : Finset (Fin k × Finset (Fin m)) := Finset.univ ×ˢ L.powerset
    have hpick_mem : ∀ y ∈ Rset, pick y ∈ U := by
      intro y hy
      dsimp [pick, U]
      rw [dif_pos hy, Finset.mem_product]
      exact ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (hstep1 y hy).choose_spec.1⟩
    have hU_card : U.card = k * 2 ^ a := by
      dsimp [U]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_powerset, hL_card]
    have hmul2 : U.card * (t - 1) < Rset.card := by
      rw [hU_card, hR_card]
      dsimp [b]
      rw [mul_comm]
      exact Nat.lt_succ_self _
    obtain ⟨⟨i, S⟩, _, hF⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      hpick_mem hmul2
    have hF_ge : t ≤ (Rset.filter (fun y => pick y = (i, S))).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hF_ge
    have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀T⟩ := hT_nonempty
    have hy₀F := hTsub hy₀T
    have hy₀R : y₀ ∈ Rset := (Finset.mem_filter.mp hy₀F).1
    have hy₀eq : pick y₀ = (i, S) := (Finset.mem_filter.mp hy₀F).2
    have hS_spec := (hstep1 y₀ hy₀R).choose_spec
    have hpick_y₀ : (hstep1 y₀ hy₀R).choose = (i, S) := by
      dsimp [pick] at hy₀eq
      rwa [dif_pos hy₀R] at hy₀eq
    have hS_sub_L : S ⊆ L := by
      have h1 := hS_spec.1
      rw [hpick_y₀] at h1
      exact h1
    have hS_card : S.card = s := by
      have h1 := hS_spec.2.1
      rw [hpick_y₀] at h1
      exact h1
    have hT_sub_R : T ⊆ Rset := Finset.Subset.trans hTsub (Finset.filter_subset _ Rset)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      have hxL : x.val < a := (Finset.mem_filter.mp (hS_sub_L hxS)).2
      have hxR : a ≤ x.val := (Finset.mem_filter.mp (hT_sub_R hxT)).2
      omega
    refine ⟨i, S, T, hdisj, hS_card, hTcard, ?_⟩
    intro u huS v hvT
    have hvF := hTsub hvT
    have hvR : v ∈ Rset := (Finset.mem_filter.mp hvF).1
    have hveq : pick v = (i, S) := (Finset.mem_filter.mp hvF).2
    have hpick_v : (hstep1 v hvR).choose = (i, S) := by
      dsimp [pick] at hveq
      rwa [dif_pos hvR] at hveq
    have hv_spec := (hstep1 v hvR).choose_spec.2.2
    rw [hpick_v] at hv_spec
    exact hv_spec u huS
  exact Nat.sInf_mem hnonempty
