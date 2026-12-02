import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro k p hk A hA hAfree
  by_cases hAe : A = ∅
  · subst hAe
    refine ⟨∅, rfl, ?_⟩
    intro t ht ⟨_, _, hcard, _⟩
    have hte : t = ((∅ : Finset (ZMod p)) : Set (ZMod p)) := by
      rw [Finset.coe_empty]
      exact Set.subset_empty_iff.mp ht
    rw [hte, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, Finset.card_empty] at hcard
    have hk0 : 0 = k := ENat.natCast_inj.mp hcard
    omega
  obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
  have hp_pos : 0 < p := by
    have := hA a0 ha0
    omega
  haveI : NeZero p := ⟨hp_pos.ne'⟩
  set B : Finset (ZMod p) := A.image (fun a : ℕ => (a : ZMod p))
  have hcardB : B.card = A.card := by
    refine Finset.card_image_of_injOn fun a1 ha1 a2 ha2 heq => ?_
    have h1 : a1 < p := by have := hA a1 ha1; omega
    have h2 : a2 < p := by have := hA a2 ha2; omega
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  refine ⟨B, hcardB, ?_⟩
  intro t ht ⟨s, d, hcard, hteq⟩
  let u : ℕ → ℕ := fun i => (s + i • d).val
  have hu_mem : ∀ i : ℕ, i < k → u i ∈ A ∧ 2 * u i < p ∧ (u i : ZMod p) = s + i • d := by
    intro i hi
    have hmemt : s + i • d ∈ t := by
      rw [hteq]
      exact ⟨i, ENat.natCast_lt_natCast.mpr hi, rfl⟩
    have hmemB : s + i • d ∈ B := Finset.mem_coe.mp (ht hmemt)
    rcases Finset.mem_image.mp hmemB with ⟨a, haA, haeq⟩
    have halt : a < p := by have := hA a haA; omega
    have hua : u i = a := by
      dsimp only [u]
      rw [← haeq, ZMod.val_natCast_of_lt halt]
    exact ⟨hua ▸ haA, hua ▸ hA a haA, hua ▸ haeq⟩
  have hd0 : d ≠ 0 := by
    intro hdz
    subst hdz
    have hts : t = (({s} : Finset (ZMod p)) : Set (ZMod p)) := by
      ext x
      rw [hteq]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_setOf_eq,
        smul_zero, add_zero]
      constructor
      · rintro ⟨_, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, ENat.natCast_lt_natCast.mpr (by omega : 0 < k), rfl⟩
    rw [hts, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_singleton] at hcard
    have hk1 : 1 = k := ENat.natCast_inj.mp hcard
    omega
  have hu01 : u 0 ≠ u 1 := by
    intro heq
    have h0 := (hu_mem 0 (by omega)).2.2
    have h1 := (hu_mem 1 (by omega)).2.2
    rw [zero_smul, add_zero] at h0
    rw [one_smul] at h1
    have hsd : s = s + d := by rw [← h0, heq, h1]
    exact hd0 (self_eq_add_right.mp hsd).symm
  have hu_ap : ∀ i : ℕ, i + 2 < k → u (i + 2) + u i = 2 * u (i + 1) := by
    intro i hi
    have hm0 := hu_mem i (by omega)
    have hm1 := hu_mem (i + 1) (by omega)
    have hm2 := hu_mem (i + 2) (by omega)
    have hz : ((u (i + 2) + u i : ℕ) : ZMod p) = ((2 * u (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hm2.2.2, hm0.2.2, hm1.2.2]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have hv := congrArg ZMod.val hz
    have h20 : 2 * u i < p := hm0.2.1
    have h22 : 2 * u (i + 2) < p := hm2.2.1
    have hlt1 : u (i + 2) + u i < p := by omega
    have hlt2 : 2 * u (i + 1) < p := hm1.2.1
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  have hmk : ∀ b0 step : ℕ, 0 < step → (∀ i : ℕ, i < k → b0 + i * step ∈ A) →
      (k : ℕ∞) ≤ 1 := by
    intro b0 step hstep hmem
    set T : Set ℕ := {b0 + n • step | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}
    have hTsub : T ⊆ (A : Set ℕ) := by
      rintro x ⟨n, hn, rfl⟩
      have hnk : n < k := ENat.natCast_lt_natCast.mp hn
      simpa only [smul_eq_mul] using hmem n hnk
    have hTfin : T = (((Finset.range k).image (fun n => b0 + n * step) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [T, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
        Set.mem_setOf_eq, smul_eq_mul, ENat.natCast_lt_natCast, exists_prop]
    have hTcard : ENat.card T = (k : ℕ∞) := by
      rw [hTfin, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
      have hinj : Function.Injective (fun n : ℕ => b0 + n * step) := by
        intro n1 n2 heq
        have h1 : n1 * step = n2 * step := Nat.add_left_cancel heq
        exact Nat.mul_right_cancel hstep h1
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact hAfree T hTsub ⟨b0, step, hTcard, rfl⟩
  rcases lt_or_gt_of_ne hu01 with hinc | hdec
  · set step : ℕ := u 1 - u 0 with hstep_def
    have hstep : 0 < step := by omega
    have hform : ∀ i : ℕ, i < k → u i = u 0 + i * step := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => omega
        | j + 2 =>
          have hj0 := ih j (by omega) (by omega)
          have hj1 := ih (j + 1) (by omega) (by omega)
          have hap := hu_ap j hi
          have he1 : (j + 1) * step = j * step + step := by ring
          have he2 : (j + 2) * step = j * step + 2 * step := by ring
          omega
    exact hmk (u 0) step hstep fun i hi => by
      rw [← hform i hi]
      exact (hu_mem i hi).1
  · set step : ℕ := u 0 - u 1 with hstep_def
    have hstep : 0 < step := by omega
    have hform : ∀ i : ℕ, i < k → u i + i * step = u 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => omega
        | j + 2 =>
          have hj0 := ih j (by omega) (by omega)
          have hj1 := ih (j + 1) (by omega) (by omega)
          have hap := hu_ap j hi
          have he1 : (j + 1) * step = j * step + step := by ring
          have he2 : (j + 2) * step = j * step + 2 * step := by ring
          omega
    have hlast : u (k - 1) + (k - 1) * step = u 0 := hform (k - 1) (by omega)
    exact hmk (u (k - 1)) step hstep fun i hi => by
      have hj := hform (k - 1 - i) (by omega)
      have hmul : (k - 1 - i) * step + i * step = (k - 1) * step := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : i ≤ k - 1)]
      have heq : u (k - 1) + i * step = u (k - 1 - i) := by omega
      rw [heq]
      exact (hu_mem (k - 1 - i) (by omega)).1
