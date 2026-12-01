import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R1.H3.R1.H2.R2.H1`

Consider the ℝ-linear evaluation map
`φ : restrictTotalDegree (Fin 2) ℝ d →ₗ[ℝ] (Fin t × Fin 4 → ℝ)` sending `F` to
`(i, k) ↦ eval (point i k) F.val`. Its kernel is `W`. For each `(i₀, k₀)`, the
Lagrange product
`(∏ j ∈ univ.erase i₀, lineEq j) * (∏ k ∈ univ.erase k₀, (X 0 - C (point i₀ k 0)))`
has total degree at most `(t - 1) + 3 = t + 2 ≤ d`, vanishes at every `(i, k) ≠ (i₀, k₀)`,
and is nonzero at `(i₀, k₀)`. Hence `φ` is surjective, and rank-nullity gives
`Module.finrank ℝ W + 4 * t = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d)`.
-/

namespace Erdos101LagrangeH1Proof

open MvPolynomial Finset
open scoped Classical BigOperators

private lemma totalDegree_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  induction s using Finset.induction_on with
  | empty =>
    simp [MvPolynomial.totalDegree_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_X_sub_C_le (c : ℝ) :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← map_neg MvPolynomial.C]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_X]
  · rw [MvPolynomial.totalDegree_C]
    omega

end Erdos101LagrangeH1Proof

open MvPolynomial Finset Erdos101LagrangeH1Proof
open scoped Classical BigOperators

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H1 := by
  intro t d htd point lineEq hdeg hon hoff hinj W hW
  let φ : restrictTotalDegree (Fin 2) ℝ d →ₗ[ℝ] (Fin t × Fin 4 → ℝ) :=
    { toFun := fun F p => MvPolynomial.eval (point p.1 p.2) F.val
      map_add' := fun F G => by
        ext p
        change MvPolynomial.eval (point p.1 p.2) (F.val + G.val) =
          MvPolynomial.eval (point p.1 p.2) F.val + MvPolynomial.eval (point p.1 p.2) G.val
        exact map_add (MvPolynomial.eval (point p.1 p.2)) F.val G.val
      map_smul' := fun c F => by
        ext p
        change MvPolynomial.eval (point p.1 p.2) (c • F.val) =
          c * MvPolynomial.eval (point p.1 p.2) F.val
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] }
  let P (i₀ : Fin t) (k₀ : Fin 4) : MvPolynomial (Fin 2) ℝ :=
    (∏ j ∈ Finset.univ.erase i₀, lineEq j) *
      (∏ k ∈ Finset.univ.erase k₀, (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (point i₀ k 0)))
  have hPdeg : ∀ (i₀ : Fin t) (k₀ : Fin 4), P i₀ k₀ ∈ restrictTotalDegree (Fin 2) ℝ d := by
    intro i₀ k₀
    rw [MvPolynomial.mem_restrictTotalDegree]
    have h1 : (∏ j ∈ Finset.univ.erase i₀, lineEq j).totalDegree ≤ t - 1 := by
      calc (∏ j ∈ Finset.univ.erase i₀, lineEq j).totalDegree
          ≤ ∑ j ∈ Finset.univ.erase i₀, (lineEq j).totalDegree := totalDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i₀, (1 : ℕ) := Finset.sum_le_sum fun j _ => hdeg j
        _ = (Finset.univ.erase i₀).card := by simp
        _ = t - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have h2 :
        (∏ k ∈ Finset.univ.erase k₀,
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (point i₀ k 0))).totalDegree ≤ 3 := by
      calc (∏ k ∈ Finset.univ.erase k₀,
              (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (point i₀ k 0))).totalDegree
          ≤ ∑ k ∈ Finset.univ.erase k₀,
              (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (point i₀ k 0)).totalDegree :=
            totalDegree_prod_le _ _
        _ ≤ ∑ _k ∈ Finset.univ.erase k₀, (1 : ℕ) :=
            Finset.sum_le_sum fun k _ => totalDegree_X_sub_C_le _
        _ = (Finset.univ.erase k₀).card := by simp
        _ = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
    have ht1 : 1 ≤ t := by
      have := i₀.isLt
      omega
    have h3 : (P i₀ k₀).totalDegree ≤ (t - 1) + 3 :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)
    omega
  have hPeval_diag : ∀ (i₀ : Fin t) (k₀ : Fin 4),
      MvPolynomial.eval (point i₀ k₀) (P i₀ k₀) ≠ 0 := by
    intro i₀ k₀
    dsimp only [P]
    rw [map_mul, map_prod, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
      (Finset.prod_ne_zero_iff.mpr fun k hk => ?_)
    · have hij : i₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact hoff i₀ j hij k₀
    · have hkk : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact sub_ne_zero.mpr fun heq => hkk (hinj i₀ heq.symm)
  have hPeval_off : ∀ (i₀ i : Fin t) (k₀ k : Fin 4),
      (i, k) ≠ (i₀, k₀) → MvPolynomial.eval (point i k) (P i₀ k₀) = 0 := by
    intro i₀ i k₀ k hne
    dsimp only [P]
    rw [map_mul, map_prod, map_prod]
    by_cases hi : i = i₀
    · subst hi
      have hk : k ≠ k₀ := fun h => hne (by rw [h])
      have hzero :
          ∏ k' ∈ Finset.univ.erase k₀,
            MvPolynomial.eval (point i k)
              (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (point i k' 0)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) ?_
        rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
      rw [hzero, mul_zero]
    · have hzero :
          ∏ j ∈ Finset.univ.erase i₀, MvPolynomial.eval (point i k) (lineEq j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) ?_
        exact hon i k
      rw [hzero, zero_mul]
  have hsurj : Function.Surjective φ := by
    intro y
    let F : restrictTotalDegree (Fin 2) ℝ d :=
      ∑ p : Fin t × Fin 4,
        (y p / MvPolynomial.eval (point p.1 p.2) (P p.1 p.2)) •
          (⟨P p.1 p.2, hPdeg p.1 p.2⟩ : restrictTotalDegree (Fin 2) ℝ d)
    refine ⟨F, ?_⟩
    ext q
    dsimp only [F]
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q]
    · change (y q / MvPolynomial.eval (point q.1 q.2) (P q.1 q.2)) *
          MvPolynomial.eval (point q.1 q.2) (P q.1 q.2) = y q
      exact div_mul_cancel₀ (y q) (hPeval_diag q.1 q.2)
    · intro p _ hpq
      have hne : (q.1, q.2) ≠ (p.1, p.2) := fun h =>
        hpq (Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm)
      have h0 : φ ⟨P p.1 p.2, hPdeg p.1 p.2⟩ q = 0 := hPeval_off p.1 q.1 p.2 q.2 hne
      rw [h0, mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  have hker : LinearMap.ker φ = W := by
    ext F
    rw [LinearMap.mem_ker, hW F]
    constructor
    · intro h i k
      exact congrFun h (i, k)
    · intro h
      funext p
      exact h p.1 p.2
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim_range : Module.finrank ℝ (LinearMap.range φ) = 4 * t := by
    rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hdim_range, hker] at hrn
  omega
