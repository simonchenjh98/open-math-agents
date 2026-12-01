import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2
import Mathlib

open Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2.H1 := by
  intro α β ι I E W hI
  let B : Finset β := I.biUnion (fun i => (E i).biUnion W)
  have hmemB : ∀ i ∈ I, ∀ p ∈ E i, ∀ a ∈ W p, a ∈ B := by
    intro i hi p hp a ha
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨p, hp, ha⟩⟩
  let Good : (B → Fin 4) → ι → Prop := fun f i =>
    ∃ label : α → Fin 4, Set.InjOn label (E i) ∧
      ∀ p ∈ E i, ∀ a ∈ W p, ∀ (haB : a ∈ B), f ⟨a, haB⟩ = label p
  have hgood_count : ∀ i ∈ I, 4 ^ B.card ≤ 4 ^ 16 * (Finset.univ.filter (fun f : B → Fin 4 => Good f i)).card := by
    intro i hi
    obtain ⟨hEcard, hdisj, hWcard⟩ := hI i hi
    let e := (E i).equivFin
    let label₀ : α → Fin 4 := fun p =>
      if hp : p ∈ E i then ⟨(e ⟨p, hp⟩).val, lt_of_lt_of_le (e ⟨p, hp⟩).isLt hEcard⟩ else 0
    have hinj : Set.InjOn label₀ (E i) := by
      intro p hp q hq heq
      have hp' : p ∈ E i := hp
      have hq' : q ∈ E i := hq
      simp only [label₀, dif_pos hp', dif_pos hq', Fin.mk.injEq] at heq
      have hfin : e ⟨p, hp'⟩ = e ⟨q, hq'⟩ := Fin.ext heq
      exact congrArg Subtype.val (e.injective hfin)
    let U : Finset β := (E i).biUnion W
    have hUsub : U ⊆ B := by
      intro a ha
      obtain ⟨p, hp, haW⟩ := Finset.mem_biUnion.mp ha
      exact hmemB i hi p hp a haW
    have hUcard : U.card ≤ 16 := by
      calc U.card ≤ ∑ p ∈ E i, (W p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ E i, 4 := Finset.sum_le_sum (fun p hp => hWcard p hp)
        _ = (E i).card * 4 := by simp
        _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 hEcard
        _ = 16 := by norm_num
    let target : β → Fin 4 := fun a =>
      if ha : ∃ p ∈ E i, a ∈ W p then label₀ (Classical.choose ha) else 0
    have htarget : ∀ p ∈ E i, ∀ a ∈ W p, target a = label₀ p := by
      intro p hp a haW
      have hex : ∃ q ∈ E i, a ∈ W q := ⟨p, hp, haW⟩
      simp only [target, dif_pos hex]
      obtain ⟨hq, haWq⟩ := Classical.choose_spec hex
      have hqp : Classical.choose hex = p := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hq hp hne) haWq haW
      rw [hqp]
    let S : Finset (B → Fin 4) :=
      Finset.univ.filter (fun f => ∀ x : B, x.val ∈ U → f x = target x.val)
    have hSsub : S ⊆ Finset.univ.filter (fun f : B → Fin 4 => Good f i) := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ⟨label₀, hinj, ?_⟩⟩
      intro p hp a haW haB
      have haU : a ∈ U := Finset.mem_biUnion.mpr ⟨p, hp, haW⟩
      rw [hf' ⟨a, haB⟩ haU, htarget p hp a haW]
    let R : Finset B := Finset.univ.filter (fun x : B => x.val ∉ U)
    let U' : Finset B := Finset.univ.filter (fun x : B => x.val ∈ U)
    have hU'_card : U'.card = U.card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq
        exact Subtype.ext heq
      · intro a haU
        refine ⟨⟨a, hUsub haU⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haU⟩
    have hBRU : U'.card + R.card = B.card := by
      have h := Finset.card_filter_add_card_filter_not (Finset.univ : Finset B) (fun x : B => x.val ∈ U)
      simpa only [Finset.card_univ, Fintype.card_coe] using h
    have hScard : S.card = 4 ^ R.card := by
      have hbij : S.card = (Finset.univ : Finset (R → Fin 4)).card := by
        refine Finset.card_bij (fun f _ => fun y : R => f y.val) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (Finset.mem_filter.mp hf₁).2
          have h2 := (Finset.mem_filter.mp hf₂).2
          funext x
          by_cases hx : x.val ∈ U
          · rw [h1 x hx, h2 x hx]
          · have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
            exact congrFun heq ⟨x, hxR⟩
        · intro g _
          let f : B → Fin 4 := fun x =>
            if hx : x.val ∈ U then target x.val
            else g ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
          refine ⟨f, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
            intro x hx
            simp only [f, dif_pos hx]
          · funext y
            have hy : y.val.val ∉ U := (Finset.mem_filter.mp y.property).2
            change (if hx : y.val.val ∈ U then target y.val.val
              else g ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ y.val, hx⟩⟩) = g y
            rw [dif_neg hy]
      rw [hbij]
      simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hBle : B.card ≤ R.card + 16 := by omega
    have hpow : 4 ^ B.card ≤ 4 ^ 16 * S.card := by
      calc 4 ^ B.card ≤ 4 ^ (R.card + 16) := Nat.pow_le_pow_right (by omega) hBle
        _ = 4 ^ 16 * 4 ^ R.card := by rw [pow_add, mul_comm]
        _ = 4 ^ 16 * S.card := by rw [hScard]
    exact le_trans hpow (Nat.mul_le_mul_left _ (Finset.card_le_card hSsub))
  have hdouble : I.card * 4 ^ B.card ≤ ∑ f : B → Fin 4, 4 ^ 16 * (I.filter (fun i => Good f i)).card := by
    calc I.card * 4 ^ B.card
        = ∑ _i ∈ I, 4 ^ B.card := by simp
      _ ≤ ∑ i ∈ I, 4 ^ 16 * (Finset.univ.filter (fun f : B → Fin 4 => Good f i)).card :=
          Finset.sum_le_sum hgood_count
      _ = 4 ^ 16 * ∑ i ∈ I, (Finset.univ.filter (fun f : B → Fin 4 => Good f i)).card := by
          rw [Finset.mul_sum]
      _ = 4 ^ 16 * ∑ i ∈ I, ∑ f : B → Fin 4, (if Good f i then 1 else 0) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_filter]
      _ = 4 ^ 16 * ∑ f : B → Fin 4, ∑ i ∈ I, (if Good f i then 1 else 0) := by
          rw [Finset.sum_comm]
      _ = 4 ^ 16 * ∑ f : B → Fin 4, (I.filter (fun i => Good f i)).card := by
          congr 1
          apply Finset.sum_congr rfl
          intro f _
          rw [Finset.card_filter]
      _ = ∑ f : B → Fin 4, 4 ^ 16 * (I.filter (fun i => Good f i)).card := by
          rw [Finset.mul_sum]
  have hsum_const : ∑ _f : B → Fin 4, I.card = I.card * 4 ^ B.card := by
    simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, mul_comm]
  have hex_f : ∃ f : B → Fin 4, I.card ≤ 4 ^ 16 * (I.filter (fun i => Good f i)).card := by
    by_contra! hlt
    have hne : (Finset.univ : Finset (B → Fin 4)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
    have hstrict := Finset.sum_lt_sum_of_nonempty hne (fun f _ => hlt f)
    omega
  obtain ⟨f, hf⟩ := hex_f
  let color : β → Fin 4 := fun b => if hb : b ∈ B then f ⟨b, hb⟩ else 0
  let J : Finset ι := I.filter (fun i => Good f i)
  refine ⟨color, J, Finset.filter_subset _ I, hf, ?_⟩
  intro i hiJ
  have hiI : i ∈ I := (Finset.mem_filter.mp hiJ).1
  obtain ⟨label, hinj, hmatch⟩ := (Finset.mem_filter.mp hiJ).2
  refine ⟨label, hinj, ?_⟩
  intro p hp a haW
  have haB : a ∈ B := hmemB i hiI p hp a haW
  simp only [color, dif_pos haB]
  exact hmatch p hp a haW haB
