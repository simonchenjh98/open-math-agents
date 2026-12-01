import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R1
import Mathlib

open Filter Real Finset
open scoped BigOperators Classical

private def coverSet (N : ℕ) (S : Finset ℕ) (shift : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x => ∃ s ∈ S, x + shift = s + N)

private lemma coverSet_apFree {N k shift : ℕ} {S : Finset ℕ}
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) {C : Finset ℕ} (hC : C ⊆ coverSet N S shift) :
    (C : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  by_cases hk1 : k ≤ 1
  · exact_mod_cast hk1
  obtain ⟨a, d, hcard, hteq⟩ := hap
  have ha_mem : a ∈ t := by
    rw [hteq]
    refine ⟨0, ?_, by simp⟩
    exact_mod_cast (show 0 < k by omega)
  have ha_cov : a ∈ coverSet N S shift := hC (ht ha_mem)
  obtain ⟨s₀, hs₀S, ha_eq⟩ := (Finset.mem_filter.mp ha_cov).2
  let t' : Set ℕ := {s₀ + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}
  have ht'_sub : t' ⊆ (S : Set ℕ) := by
    rintro y ⟨n, hn, rfl⟩
    have hx_mem : a + n • d ∈ t := by
      rw [hteq]
      exact ⟨n, hn, rfl⟩
    have hx_cov : a + n • d ∈ coverSet N S shift := hC (ht hx_mem)
    obtain ⟨s, hsS, hxs⟩ := (Finset.mem_filter.mp hx_cov).2
    have hys : s₀ + n • d = s := by omega
    rw [hys]
    exact hsS
  have hequiv : ↥t ≃ ↥t' :=
    { toFun := fun x =>
        ⟨x.val + shift - N, by
          have hx : x.val ∈ t := x.property
          rw [hteq] at hx
          obtain ⟨n, hn, hxn⟩ := hx
          refine ⟨n, hn, ?_⟩
          omega⟩
      invFun := fun y =>
        ⟨y.val + N - shift, by
          obtain ⟨n, hn, hyn⟩ := y.property
          rw [hteq]
          refine ⟨n, hn, ?_⟩
          omega⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hx : x.val ∈ t := x.property
        rw [hteq] at hx
        obtain ⟨n, _, hxn⟩ := hx
        dsimp only
        omega
      right_inv := fun y => by
        apply Subtype.ext
        obtain ⟨n, _, hyn⟩ := y.property
        dsimp only
        omega }
  have ht'_card : ENat.card t' = (k : ℕ∞) := by
    rw [← ENat.card_congr hequiv, hcard]
  exact hfree t' ht'_sub ⟨s₀, d, ht'_card, rfl⟩

private lemma exists_good_shift {N : ℕ} (hN : 1 ≤ N) {S U : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ shift ∈ Finset.range (2 * N),
      ((U \ coverSet N S shift).card : ℝ) ≤
        (1 - (S.card : ℝ) / (2 * (N : ℝ))) * (U.card : ℝ) := by
  have hper_x : ∀ x ∈ U, S.card ≤ ((Finset.range (2 * N)).filter (fun shift => x ∈ coverSet N S shift)).card := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hU hx)
    have himg : S.image (fun s => s + N - x) ⊆ (Finset.range (2 * N)).filter (fun shift => x ∈ coverSet N S shift) := by
      intro shift hshift
      obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hshift
      have hsI := Finset.mem_Icc.mp (hS hsS)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_filter.mpr ⟨hU hx, ⟨s, hsS, by omega⟩⟩
    have hinj : Set.InjOn (fun s => s + N - x) (S : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 := Finset.mem_Icc.mp (hS hs₁)
      have h2 := Finset.mem_Icc.mp (hS hs₂)
      dsimp only at heq
      omega
    have hcard_eq : (S.image (fun s => s + N - x)).card = S.card := Finset.card_image_of_injOn hinj
    rw [← hcard_eq]
    exact Finset.card_le_card himg
  have hdouble : U.card * S.card ≤ ∑ shift ∈ Finset.range (2 * N), (U ∩ coverSet N S shift).card := by
    calc U.card * S.card
        = ∑ _x ∈ U, S.card := by simp
      _ ≤ ∑ x ∈ U, ((Finset.range (2 * N)).filter (fun shift => x ∈ coverSet N S shift)).card :=
          Finset.sum_le_sum hper_x
      _ = ∑ x ∈ U, ∑ shift ∈ Finset.range (2 * N), (if x ∈ coverSet N S shift then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.card_filter]
      _ = ∑ shift ∈ Finset.range (2 * N), ∑ x ∈ U, (if x ∈ coverSet N S shift then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ shift ∈ Finset.range (2 * N), (U ∩ coverSet N S shift).card := by
          apply Finset.sum_congr rfl
          intro shift _
          rw [← Finset.card_filter]
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_inter]
  have hex : ∃ shift ∈ Finset.range (2 * N), U.card * S.card ≤ 2 * N * (U ∩ coverSet N S shift).card := by
    by_contra! hlt
    have hne : (Finset.range (2 * N)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hstrict : ∑ shift ∈ Finset.range (2 * N), 2 * N * (U ∩ coverSet N S shift).card <
        ∑ _shift ∈ Finset.range (2 * N), U.card * S.card :=
      Finset.sum_lt_sum_of_nonempty hne (fun shift hsh => hlt shift hsh)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hstrict
    have hmul : 2 * N * (U.card * S.card) ≤ 2 * N * ∑ shift ∈ Finset.range (2 * N), (U ∩ coverSet N S shift).card :=
      Nat.mul_le_mul_left (2 * N) hdouble
    omega
  obtain ⟨shift, hshift, hgood⟩ := hex
  refine ⟨shift, hshift, ?_⟩
  have hsplit : (U \ coverSet N S shift).card + (U ∩ coverSet N S shift).card = U.card :=
    Finset.card_sdiff_add_card_inter U (coverSet N S shift)
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hgoodR : (U.card : ℝ) * (S.card : ℝ) ≤ (2 * (N : ℝ)) * ((U ∩ coverSet N S shift).card : ℝ) := by
    exact_mod_cast hgood
  have hsplitR : ((U \ coverSet N S shift).card : ℝ) + ((U ∩ coverSet N S shift).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hsplit
  have hdiv : (S.card : ℝ) / (2 * (N : ℝ)) * (U.card : ℝ) ≤ ((U ∩ coverSet N S shift).card : ℝ) := by
    have hmul_eq : (S.card : ℝ) / (2 * (N : ℝ)) * (U.card : ℝ) =
        ((U.card : ℝ) * (S.card : ℝ)) / (2 * (N : ℝ)) := by ring
    rw [hmul_eq, div_le_iff₀ h2Npos]
    linarith
  linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R1.H2 := by
  refine Filter.eventually_atTop.mpr ⟨3, ?_⟩
  intro N hN3 k S hSne hS hfree
  have hN1 : 1 ≤ N := by omega
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hSleN : S.card ≤ N := by
    have h := Finset.card_le_card hS
    simpa [Nat.card_Icc] using h
  let stepShift : Finset ℕ → ℕ := fun U =>
    if hU : U ⊆ Finset.Icc 1 N then Classical.choose (exists_good_shift hN1 hS hU) else 0
  let U : ℕ → Finset ℕ := fun m =>
    Nat.recOn m (Finset.Icc 1 N) (fun _ prev => prev \ coverSet N S (stepShift prev))
  have hU_sub : ∀ m : ℕ, U m ⊆ Finset.Icc 1 N := by
    intro m
    induction m with
    | zero => exact Finset.Subset.refl _
    | succ m ih => exact Finset.Subset.trans Finset.sdiff_subset ih
  have hU_decay : ∀ m : ℕ, ((U m).card : ℝ) ≤ (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ m * (N : ℝ) := by
    intro m
    induction m with
    | zero =>
      have hcard0 : (Finset.Icc 1 N).card = N := by simp
      simp [U, hcard0]
    | succ m ih =>
      have hstep_eq : U (m + 1) = U m \ coverSet N S (stepShift (U m)) := rfl
      rw [hstep_eq]
      have hspec := Classical.choose_spec (exists_good_shift hN1 hS (hU_sub m))
      have hsh : stepShift (U m) = Classical.choose (exists_good_shift hN1 hS (hU_sub m)) := by
        simp only [stepShift, dif_pos (hU_sub m)]
      rw [hsh]
      have hnonneg : (0 : ℝ) ≤ 1 - (S.card : ℝ) / (2 * (N : ℝ)) := by
        have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        have hle : (S.card : ℝ) ≤ 2 * (N : ℝ) := by
          have : S.card ≤ 2 * N := by omega
          exact_mod_cast this
        rw [sub_nonneg, div_le_one h2Npos]
        exact hle
      calc ((U m \ coverSet N S (Classical.choose (exists_good_shift hN1 hS (hU_sub m)))).card : ℝ)
          ≤ (1 - (S.card : ℝ) / (2 * (N : ℝ))) * ((U m).card : ℝ) := hspec.2
        _ ≤ (1 - (S.card : ℝ) / (2 * (N : ℝ))) * ((1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ m * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left ih hnonneg
        _ = (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ (m + 1) * (N : ℝ) := by ring
  have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by positivity
  have hexp1 : Real.exp 1 < (N : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3; linarith)
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1.le
  let y : ℝ := 2 * (N : ℝ) * Real.log (N : ℝ) / (S.card : ℝ)
  have hy_nonneg : 0 ≤ y := by positivity
  let r : ℕ := Nat.floor y + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_gt : y < (r : ℝ) := by
    have h := Nat.lt_floor_add_one y
    simpa [r] using h
  have hr_le : (r : ℝ) ≤ y + 1 := by
    have h := Nat.floor_le hy_nonneg
    have hcast : (r : ℝ) = (Nat.floor y : ℝ) + 1 := by simp [r]
    linarith
  have hrS_bound : (r : ℝ) * (S.card : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
    have h1 : (r : ℝ) * (S.card : ℝ) ≤ (y + 1) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hr_le hSposR.le
    have hyS : y * (S.card : ℝ) = 2 * (N : ℝ) * Real.log (N : ℝ) := by
      dsimp only [y]
      field_simp [hSposR.ne']
    have hSleNR : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSleN
    have hNle : (N : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith
    nlinarith
  have hUr_empty : U r = ∅ := by
    set x : ℝ := (S.card : ℝ) / (2 * (N : ℝ))
    have hx_le : 1 - x ≤ Real.exp (-x) := by
      have h := Real.add_one_le_exp (-x)
      linarith
    have hx_nonneg : 0 ≤ 1 - x := by
      have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      have hle : (S.card : ℝ) ≤ 2 * (N : ℝ) := by
        have : S.card ≤ 2 * N := by omega
        exact_mod_cast this
      dsimp only [x]
      rw [sub_nonneg, div_le_one h2Npos]
      exact hle
    have hpow_le : (1 - x) ^ r ≤ Real.exp (-(r : ℝ) * x) := by
      calc (1 - x) ^ r ≤ (Real.exp (-x)) ^ r := pow_le_pow_left₀ hx_nonneg hx_le r
        _ = Real.exp ((r : ℝ) * (-x)) := by rw [Real.exp_nat_mul]
        _ = Real.exp (-(r : ℝ) * x) := by ring_nf
    have hlog_lt : Real.log (N : ℝ) < (r : ℝ) * x := by
      have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      have hmul : y * (S.card : ℝ) < (r : ℝ) * (S.card : ℝ) := mul_lt_mul_of_pos_right hr_gt hSposR
      have hyS : y * (S.card : ℝ) = 2 * (N : ℝ) * Real.log (N : ℝ) := by
        dsimp only [y]
        field_simp [hSposR.ne']
      have hmul_eq : (r : ℝ) * x = ((r : ℝ) * (S.card : ℝ)) / (2 * (N : ℝ)) := by
        dsimp only [x]
        ring
      rw [hmul_eq, lt_div_iff₀ h2Npos]
      linarith
    have hexp_lt : Real.exp (-(r : ℝ) * x) < (N : ℝ)⁻¹ := by
      calc Real.exp (-(r : ℝ) * x) < Real.exp (-Real.log (N : ℝ)) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (N : ℝ)))⁻¹ := Real.exp_neg _
        _ = (N : ℝ)⁻¹ := by rw [Real.exp_log hNposR]
    have hcard_lt1 : ((U r).card : ℝ) < 1 := by
      calc ((U r).card : ℝ) ≤ (1 - x) ^ r * (N : ℝ) := hU_decay r
        _ ≤ Real.exp (-(r : ℝ) * x) * (N : ℝ) := mul_le_mul_of_nonneg_right hpow_le hNposR.le
        _ < (N : ℝ)⁻¹ * (N : ℝ) := mul_lt_mul_of_pos_right hexp_lt hNposR
        _ = 1 := inv_mul_cancel₀ hNposR.ne'
    have hcard0 : (U r).card = 0 := by
      have hlt : (U r).card < 1 := by exact_mod_cast hcard_lt1
      omega
    exact Finset.card_eq_zero.mp hcard0
  have hcovered : ∀ n ∈ Finset.Icc 1 N, ∃ i : Fin r, n ∈ coverSet N S (stepShift (U i.val)) := by
    have haux : ∀ m : ℕ, ∀ n ∈ Finset.Icc 1 N, n ∉ U m → ∃ j < m, n ∈ coverSet N S (stepShift (U j)) := by
      intro m
      induction m with
      | zero =>
        intro n hn hnot
        exact absurd hn hnot
      | succ m ih =>
        intro n hn hnot
        by_cases hmem : n ∈ U m
        · have hnot' : n ∉ U m \ coverSet N S (stepShift (U m)) := hnot
          have hcov : n ∈ coverSet N S (stepShift (U m)) := by
            by_contra hnc
            exact hnot' (Finset.mem_sdiff.mpr ⟨hmem, hnc⟩)
          exact ⟨m, Nat.lt_succ_self m, hcov⟩
        · obtain ⟨j, hj, hcov⟩ := ih n hn hmem
          exact ⟨j, Nat.lt_succ_of_lt hj, hcov⟩
    intro n hn
    have hnot : n ∉ U r := by rw [hUr_empty]; simp
    obtain ⟨j, hj, hcov⟩ := haux r n hn hnot
    exact ⟨⟨j, hj⟩, hcov⟩
  let c : ℕ → Fin r := fun n =>
    if h : ∃ i : Fin r, n ∈ coverSet N S (stepShift (U i.val)) then Classical.choose h else ⟨0, hr_pos⟩
  refine ⟨r, c, hrS_bound, ?_⟩
  intro i
  apply coverSet_apFree hfree (shift := stepShift (U i.val))
  intro n hn
  obtain ⟨hnI, hcn⟩ := Finset.mem_filter.mp hn
  have hex : ∃ j : Fin r, n ∈ coverSet N S (stepShift (U j.val)) := hcovered n hnI
  have hchoose : Classical.choose hex = i := by
    simpa only [c, dif_pos hex] using hcn
  have hspec := Classical.choose_spec hex
  rw [hchoose] at hspec
  exact hspec
