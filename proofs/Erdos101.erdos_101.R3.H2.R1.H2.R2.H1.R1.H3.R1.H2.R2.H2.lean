import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R1.H3.R1.H2.R2.H2`

Induction on `r`: for `r = 0`, `finrank ℝ W ≤ 0` forces `W = ⊥`, so `count 0 W = 0`.
For the step `r + 1`, if `W = ⊥` then `count (r + 1) W = 0`; otherwise pick a nonzero
vector `v ∈ W` and split the sum over `i : ι` into `{i | v ∈ K i}` (cardinality `≤ b`,
each term `≤ |ι| ^ r`) and `{i | v ∉ K i}` (strictly smaller subspace `W ⊓ K i < W` of
dimension `≤ r`, bounded by the induction hypothesis).
-/

namespace Erdos101SampleH2Proof

open Finset
open scoped Classical BigOperators

private lemma count_bot {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (K : ι → Submodule ℝ E) (count : ℕ → Submodule ℝ E → ℕ)
    (h0 : ∀ W : Submodule ℝ E, count 0 W = if W = ⊥ then 0 else 1)
    (hsucc : ∀ (r : ℕ) (W : Submodule ℝ E), count (r + 1) W = ∑ i : ι, count r (W ⊓ K i)) :
    ∀ r : ℕ, count r ⊥ = 0 := by
  intro r
  induction r with
  | zero =>
    rw [h0 ⊥]
    simp
  | succ r ih =>
    rw [hsucc r ⊥]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [bot_inf_eq]
    exact ih

private lemma count_le_pow {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (K : ι → Submodule ℝ E) (count : ℕ → Submodule ℝ E → ℕ)
    (h0 : ∀ W : Submodule ℝ E, count 0 W = if W = ⊥ then 0 else 1)
    (hsucc : ∀ (r : ℕ) (W : Submodule ℝ E), count (r + 1) W = ∑ i : ι, count r (W ⊓ K i)) :
    ∀ (r : ℕ) (W : Submodule ℝ E), count r W ≤ Fintype.card ι ^ r := by
  intro r
  induction r with
  | zero =>
    intro W
    rw [h0 W, pow_zero]
    split_ifs <;> omega
  | succ r ih =>
    intro W
    rw [hsucc r W]
    calc ∑ i : ι, count r (W ⊓ K i)
        ≤ ∑ _i : ι, Fintype.card ι ^ r := Finset.sum_le_sum fun i _ => ih (W ⊓ K i)
      _ = Fintype.card ι * Fintype.card ι ^ r := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card ι ^ (r + 1) := (pow_succ' _ _).symm

end Erdos101SampleH2Proof

open Finset Erdos101SampleH2Proof
open scoped Classical BigOperators

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H2 := by
  intro ι E _ _ _ _ K count h0 hsucc b hb hbv r
  induction r with
  | zero =>
    intro W hW
    have hbot : W = ⊥ := by
      have h0dim : Module.finrank ℝ ↥W = 0 := Nat.eq_zero_of_le_zero hW
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hall := (Module.finrank_eq_zero_iff (R := ℝ) (M := ↥W)).mp h0dim ⟨w, hw⟩
      obtain ⟨a, ha0, haw⟩ := hall
      have haw' : a • w = 0 := congrArg Subtype.val haw
      exact (smul_eq_zero.mp haw').resolve_left ha0
    rw [hbot, count_bot K count h0 hsucc 0]
    simp
  | succ r ih =>
    intro W hW
    by_cases hWbot : W = ⊥
    · rw [hWbot, count_bot K count h0 hsucc (r + 1), Nat.cast_zero, mul_zero]
      positivity
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
      let S : Finset ι := Finset.univ.filter (fun i : ι => v ∈ K i)
      let T : Finset ι := Finset.univ.filter (fun i : ι => v ∉ K i)
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro i hiS hiT
        exact (Finset.mem_filter.mp hiT).2 (Finset.mem_filter.mp hiS).2
      have hunion : S ∪ T = Finset.univ := by
        ext i
        simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact em (v ∈ K i)
      have hsplit_nat : ∑ i : ι, count r (W ⊓ K i) =
          (∑ i ∈ S, count r (W ⊓ K i)) + (∑ i ∈ T, count r (W ⊓ K i)) := by
        rw [← Finset.sum_union hdisj, hunion]
      have hS_le : (∑ i ∈ S, (count r (W ⊓ K i) : ℝ)) ≤ b * (Fintype.card ι : ℝ) ^ r := by
        calc ∑ i ∈ S, (count r (W ⊓ K i) : ℝ)
            ≤ ∑ _i ∈ S, (Fintype.card ι : ℝ) ^ r := by
              apply Finset.sum_le_sum
              intro i _
              exact_mod_cast count_le_pow K count h0 hsucc r (W ⊓ K i)
          _ = (S.card : ℝ) * (Fintype.card ι : ℝ) ^ r := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ b * (Fintype.card ι : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right (hbv v hv0) (pow_nonneg (Nat.cast_nonneg _) r)
      have hS_mul : (Fintype.card ι : ℝ) * (∑ i ∈ S, (count r (W ⊓ K i) : ℝ)) ≤
          b * (Fintype.card ι : ℝ) ^ (r + 1) := by
        calc (Fintype.card ι : ℝ) * (∑ i ∈ S, (count r (W ⊓ K i) : ℝ))
            ≤ (Fintype.card ι : ℝ) * (b * (Fintype.card ι : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg _)
          _ = b * (Fintype.card ι : ℝ) ^ (r + 1) := by
              rw [pow_succ']
              ring
      have hT_le : (Fintype.card ι : ℝ) * (∑ i ∈ T, (count r (W ⊓ K i) : ℝ)) ≤
          (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by
        rw [Finset.mul_sum]
        calc ∑ i ∈ T, (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ)
            ≤ ∑ _i ∈ T, ((r : ℝ) * b * (Fintype.card ι : ℝ) ^ r) := by
              apply Finset.sum_le_sum
              intro i hiT
              have hvK : v ∉ K i := (Finset.mem_filter.mp hiT).2
              have hlt : W ⊓ K i < W := lt_of_le_of_ne inf_le_left fun heq =>
                hvK (Submodule.mem_inf.mp (heq.symm ▸ hvW)).2
              have hdim : Module.finrank ℝ (W ⊓ K i : Submodule ℝ E) < Module.finrank ℝ W :=
                Submodule.finrank_lt_finrank_of_lt hlt
              exact ih (W ⊓ K i) (by omega)
          _ = (T.card : ℝ) * ((r : ℝ) * b * (Fintype.card ι : ℝ) ^ r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card ι : ℝ) * ((r : ℝ) * b * (Fintype.card ι : ℝ) ^ r) := by
              have hTcard : (T.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
                exact_mod_cast Finset.card_le_univ T
              have hfac_nn : 0 ≤ (r : ℝ) * b * (Fintype.card ι : ℝ) ^ r := by positivity
              exact mul_le_mul_of_nonneg_right hTcard hfac_nn
          _ = (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by
              rw [pow_succ']
              ring
      rw [hsucc r W, hsplit_nat, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, mul_add]
      have hr1 : ((r + 1 : ℕ) : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) =
          b * (Fintype.card ι : ℝ) ^ (r + 1) + (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by
        push_cast
        ring
      linarith
