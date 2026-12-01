import OMAReductions.R_arxiv_1809_08324_R1_H2_R1
import Mathlib

namespace OMA_CauchyDavenportBipartiteCycle

open scoped Pointwise

private def Reachable {p : ℕ} (R T : Finset (ZMod p)) (m : ℕ) (x : ZMod p) : Prop :=
  ∃ j : ℕ, j ≤ m ∧ ∃ (a b : ℕ → ZMod p),
    a 0 = 0 ∧ b j = x ∧
    (∀ i : ℕ, i < j → b i - a i ∈ R ∧ a (i + 1) - b i ∈ T) ∧
    b j - a j ∈ R

private lemma step_to_A {p : ℕ} {R T : Finset (ZMod p)} {m : ℕ} {x t : ZMod p}
    (hx : Reachable R T m x) (ht : t ∈ T) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ m + 1 ∧ ∃ (a b : ℕ → ZMod p),
      a 0 = 0 ∧ a j = x + t ∧
      ∀ i : ℕ, i < j → b i - a i ∈ R ∧ a (i + 1) - b i ∈ T := by
  obtain ⟨j, hj, a, b, ha0, hbj, hwalk, hlast⟩ := hx
  refine ⟨j + 1, by omega, by omega, fun i => if i ≤ j then a i else x + t, b, ?_, ?_, ?_⟩
  · rw [if_pos (Nat.zero_le j)]
    exact ha0
  · rw [if_neg (by omega)]
  · intro i hi
    by_cases hij : i < j
    · have hi1 : i ≤ j := by omega
      have hi2 : i + 1 ≤ j := by omega
      rw [if_pos hi1, if_pos hi2]
      exact hwalk i hij
    · have hieq : i = j := by omega
      subst hieq
      rw [if_pos le_rfl, if_neg (by omega)]
      refine ⟨hlast, ?_⟩
      rw [hbj, add_sub_cancel_left]
      exact ht

theorem main_proof : OMA.R_arxiv_1809_08324_R1_H2_R1.H1 := by
  intro k p hk hp R T hR hT hcard
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r₀, hr₀⟩ := hR
  by_contra hno
  let B : ℕ → Finset (ZMod p) :=
    Nat.rec R (fun _ S => (insert (0 : ZMod p) (S + T)).image (· + r₀))
  have hB0 : B 0 = R := rfl
  have hBs : ∀ m : ℕ, B (m + 1) = (insert (0 : ZMod p) (B m + T)).image (· + r₀) := fun _ => rfl
  have hind : ∀ m : ℕ, m ≤ k →
      (∀ x ∈ B m, Reachable R T m x) ∧ (B m).Nonempty ∧ R.card + m * T.card ≤ (B m).card := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [hB0] at hx
        exact ⟨0, le_rfl, fun _ => 0, fun _ => x, rfl, rfl,
          fun i hi => absurd hi (Nat.not_lt_zero i), by rw [sub_zero]; exact hx⟩
      · rw [hB0]
        exact ⟨r₀, hr₀⟩
      · rw [hB0]
        simp
    | succ m ih =>
      intro hm1
      obtain ⟨hReach_m, hNe_m, hCard_m⟩ := ih (by omega)
      have h0 : (0 : ZMod p) ∉ B m + T := by
        intro h0in
        obtain ⟨x, hx, t, ht, hxt⟩ := Finset.mem_add.mp h0in
        obtain ⟨j, hj1, hjm, a, b, ha0, haj, hwalk⟩ := step_to_A (hReach_m x hx) ht
        exact hno ⟨j, hj1, by omega, a, b, by rw [haj, hxt, ha0], hwalk⟩
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rw [hBs m] at hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ⟨0, Nat.zero_le _, fun _ => 0, fun _ => 0 + r₀, rfl, rfl,
            fun i hi => absurd hi (Nat.not_lt_zero i), by rw [zero_add, sub_zero]; exact hr₀⟩
        · obtain ⟨x, hx, t, ht, rfl⟩ := Finset.mem_add.mp hy'
          obtain ⟨j, _, hjm, a, b, ha0, haj, hwalk⟩ := step_to_A (hReach_m x hx) ht
          refine ⟨j, hjm, a, fun i => if i < j then b i else x + t + r₀, ha0, ?_, ?_, ?_⟩
          · rw [if_neg (lt_irrefl j)]
          · intro i hi
            rw [if_pos hi]
            exact hwalk i hi
          · rw [if_neg (lt_irrefl j), haj, add_sub_cancel_left]
            exact hr₀
      · rw [hBs m]
        exact ⟨0 + r₀, Finset.mem_image.mpr ⟨0, Finset.mem_insert_self (0 : ZMod p) (B m + T), rfl⟩⟩
      · have hCD : min p ((B m).card + T.card - 1) ≤ (B m + T).card :=
          ZMod.cauchy_davenport hp hNe_m hT
        have hInsCard : (insert (0 : ZMod p) (B m + T)).card = (B m + T).card + 1 :=
          Finset.card_insert_of_notMem h0
        have hInsLe : (insert (0 : ZMod p) (B m + T)).card ≤ p := by
          simpa [ZMod.card p] using Finset.card_le_univ (insert (0 : ZMod p) (B m + T))
        have hCD' : p ≤ (B m + T).card ∨ (B m).card + T.card - 1 ≤ (B m + T).card :=
          min_le_iff.mp hCD
        have hPos : 0 < (B m).card := hNe_m.card_pos
        have hImgCard : (B (m + 1)).card = (insert (0 : ZMod p) (B m + T)).card := by
          rw [hBs m]
          exact Finset.card_image_of_injective (insert (0 : ZMod p) (B m + T))
            (fun (x y : ZMod p) (h : x + r₀ = y + r₀) => add_right_cancel h)
        rw [Nat.succ_mul]
        omega
  obtain ⟨_, _, hCard_k⟩ := hind k le_rfl
  have hBk_le : (B k).card ≤ p := by
    simpa [ZMod.card p] using Finset.card_le_univ (B k)
  omega

end OMA_CauchyDavenportBipartiteCycle

theorem OMA.solution : OMA.R_arxiv_1809_08324_R1_H2_R1.H1 :=
  OMA_CauchyDavenportBipartiteCycle.main_proof
