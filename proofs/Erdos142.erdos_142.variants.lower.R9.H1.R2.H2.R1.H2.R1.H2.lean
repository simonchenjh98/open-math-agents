import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1_H2_R1
import Mathlib

open Finset
open scoped BigOperators Classical

private def dyadicCol (n : ℕ) : Fin 4 :=
  ⟨2 * (Nat.log 2 n % 2) + (if 2 * n < 3 * 2 ^ Nat.log 2 n then 0 else 1), by
    split_ifs <;> omega⟩

private lemma dyadicCol_ne_of_ratio {u v : ℕ} (hu : 0 < u) (hlo : 7 * u < 4 * v) (hhi : v ≤ 2 * u) :
    dyadicCol u ≠ dyadicCol v := by
  set j : ℕ := Nat.log 2 u
  have hpow_le : 2 ^ j ≤ u := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : u < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) u
  have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
  have h2j2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_succ, h2j1]; ring
  have hv_pos : 0 < v := by omega
  have hv_lt2 : v < 2 ^ (j + 2) := by omega
  intro hcol
  have hval : (dyadicCol u).val = (dyadicCol v).val := congrArg Fin.val hcol
  simp only [dyadicCol] at hval
  by_cases hu_low : 2 * u < 3 * 2 ^ j
  · by_cases hv_low : v < 2 ^ (j + 1)
    · have hjv : Nat.log 2 v = j := by
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
        exact ⟨by omega, hv_low⟩
      have hv_ge : ¬ (2 * v < 3 * 2 ^ j) := by omega
      rw [hjv] at hval
      simp only [if_pos hu_low, if_neg hv_ge] at hval
      omega
    · have hjv : Nat.log 2 v = j + 1 := by
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
        exact ⟨by omega, hv_lt2⟩
      rw [hjv] at hval
      split_ifs at hval <;> omega
  · have hv_ge1 : 2 ^ (j + 1) ≤ v := by omega
    have hjv : Nat.log 2 v = j + 1 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
      exact ⟨hv_ge1, hv_lt2⟩
    rw [hjv] at hval
    split_ifs at hval <;> omega

private lemma glue_step {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hremote : ∀ L : ℕ, ∃ A : Finset ℕ, (∀ n ∈ A, L ≤ n) ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ δ < ∑ n ∈ A, (n : ℝ)⁻¹)
    (B : Finset ℕ) (hBfree : (B : Set ℕ).IsAPOfLengthFree k) :
    ∃ B' : Finset ℕ, (B' : Set ℕ).IsAPOfLengthFree k ∧
      ∑ n ∈ B, (n : ℝ)⁻¹ + δ / 4 < ∑ n ∈ B', (n : ℝ)⁻¹ := by
  let X : ℕ := B.sup id + 1
  have hBX : ∀ b ∈ B, b < X := by
    intro b hb
    have hle : b ≤ B.sup id := Finset.le_sup (f := id) hb
    dsimp only [X]
    omega
  have hXpos : 1 ≤ X := by dsimp only [X]; omega
  let L : ℕ := max (k * X + 1) (4 * X + 1)
  obtain ⟨A, hAL, hAfree, hAsum⟩ := hremote L
  have hpart : ∑ c : Fin 4, ∑ n ∈ A.filter (fun n => dyadicCol n = c), (n : ℝ)⁻¹ =
      ∑ n ∈ A, (n : ℝ)⁻¹ := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)))
        (fun c => A.filter (fun n => dyadicCol n = c)) := by
      intro c₁ _ c₂ _ hne
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
    have hbiU : (Finset.univ : Finset (Fin 4)).biUnion
        (fun c => A.filter (fun n => dyadicCol n = c)) = A := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨dyadicCol n, h, rfl⟩⟩
    rw [← Finset.sum_biUnion hdisj, hbiU]
  have hex_c : ∃ c₀ : Fin 4, δ / 4 < ∑ n ∈ A.filter (fun n => dyadicCol n = c₀), (n : ℝ)⁻¹ := by
    by_contra! hle
    have hsum_le : ∑ c : Fin 4, ∑ n ∈ A.filter (fun n => dyadicCol n = c), (n : ℝ)⁻¹ ≤ δ := by
      calc ∑ c : Fin 4, ∑ n ∈ A.filter (fun n => dyadicCol n = c), (n : ℝ)⁻¹
          ≤ ∑ _c : Fin 4, (δ / 4) := Finset.sum_le_sum (fun c _ => hle c)
        _ = 4 * (δ / 4) := by simp
        _ = δ := by ring
    linarith
  obtain ⟨c₀, hc₀⟩ := hex_c
  let A' : Finset ℕ := A.filter (fun n => dyadicCol n = c₀)
  have hA'L : ∀ n ∈ A', L ≤ n := fun n hn => hAL n (Finset.filter_subset _ A hn)
  have hdisjBA' : Disjoint B A' := by
    rw [Finset.disjoint_left]
    intro n hnB hnA'
    have h1 := hBX n hnB
    have h2 := hA'L n hnA'
    have h3 : 4 * X + 1 ≤ L := le_max_right _ _
    omega
  refine ⟨B ∪ A', ?_, ?_⟩
  · intro t ht hap
    exfalso
    obtain ⟨a, d, hcard, hteq⟩ := hap
    have hmem_t : ∀ i : ℕ, i < k → a + i * d ∈ t := by
      intro i hi
      rw [hteq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have htsing : t = {a} := by
        ext x
        rw [hteq]
        simp only [Set.mem_setOf_eq, smul_zero, add_zero, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
      have hap1 : t.IsAPOfLength 1 := Set.IsAPOfLength.one.mpr ⟨a, htsing⟩
      have hk1_enat : (k : ℕ∞) = 1 := Set.IsAPOfLength.congr ⟨a, 0, hcard, hteq⟩ hap1
      have hk1 : k = 1 := by exact_mod_cast hk1_enat
      omega
    have ha_mem : a ∈ B ∪ A' := by
      have h := ht (hmem_t 0 (by omega))
      simpa using h
    rcases Finset.mem_union.mp ha_mem with haB | haA'
    · have ha1_mem : a + d ∈ B ∪ A' := by
        have h := ht (hmem_t 1 (by omega))
        simpa using h
      rcases Finset.mem_union.mp ha1_mem with ha1B | ha1A'
      · have haX : a < X := hBX a haB
        have ha1X : a + d < X := hBX (a + d) ha1B
        have hdX : d < X := by omega
        have htB : t ⊆ (B : Set ℕ) := by
          intro x hx
          have hxBA : x ∈ B ∪ A' := ht hx
          rcases Finset.mem_union.mp hxBA with hxB | hxA'
          · exact hxB
          · exfalso
            rw [hteq] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            have hi' : i < k := by exact_mod_cast hi
            have hL1 : k * X + 1 ≤ L := le_max_left _ _
            have hxL : L ≤ a + i • d := hA'L _ hxA'
            have hmul : i * d ≤ (k - 1) * X := Nat.mul_le_mul (by omega) (by omega)
            have hsmul : i • d = i * d := smul_eq_mul i d
            have hbound : a + i * d < k * X := by
              have hkX : k * X = X + (k - 1) * X := by
                have hk1 : k = 1 + (k - 1) := by omega
                conv_lhs => rw [hk1, add_mul, one_mul]
              omega
            omega
        have hk1_enat : (k : ℕ∞) ≤ 1 := hBfree t htB ⟨a, d, hcard, hteq⟩
        have hk1 : k ≤ 1 := by exact_mod_cast hk1_enat
        omega
      · have haX : a < X := hBX a haB
        have ha1L : L ≤ a + d := hA'L (a + d) ha1A'
        have hL4 : 4 * X + 1 ≤ L := le_max_right _ _
        have ha2_mem : a + 2 * d ∈ B ∪ A' := ht (hmem_t 2 (by omega))
        have ha2A' : a + 2 * d ∈ A' := by
          rcases Finset.mem_union.mp ha2_mem with ha2B | ha2A'
          · exfalso
            have ha2X := hBX (a + 2 * d) ha2B
            omega
          · exact ha2A'
        have hcol_eq : dyadicCol (a + d) = dyadicCol (a + 2 * d) :=
          (Finset.mem_filter.mp ha1A').2.trans (Finset.mem_filter.mp ha2A').2.symm
        exact dyadicCol_ne_of_ratio (by omega) (by omega) (by omega) hcol_eq
    · have haL : L ≤ a := hA'L a haA'
      have hL4 : 4 * X + 1 ≤ L := le_max_right _ _
      have htA : t ⊆ (A : Set ℕ) := by
        intro x hx
        have hxBA : x ∈ B ∪ A' := ht hx
        rcases Finset.mem_union.mp hxBA with hxB | hxA'
        · exfalso
          rw [hteq] at hx
          obtain ⟨i, _, rfl⟩ := hx
          have hxX := hBX _ hxB
          omega
        · exact Finset.filter_subset _ A hxA'
      have hk1_enat : (k : ℕ∞) ≤ 1 := hAfree t htA ⟨a, d, hcard, hteq⟩
      have hk1 : k ≤ 1 := by exact_mod_cast hk1_enat
      omega
  · rw [Finset.sum_union hdisjBA']
    linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1_H2_R1.H2 := by
  intro k hk δ hδ hremote M
  have hsteps : ∀ m : ℕ, ∃ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k ∧
      (m : ℝ) * (δ / 4) ≤ ∑ n ∈ B, (n : ℝ)⁻¹ := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, ?_, by simp⟩
      intro t ht hap
      exfalso
      obtain ⟨a, d, _, hteq⟩ := hap
      have ha : a ∈ t := by
        rw [hteq]
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
      have hmem : a ∈ (↑(∅ : Finset ℕ) : Set ℕ) := ht ha
      simp at hmem
    | succ m ih =>
      obtain ⟨B, hBfree, hBsum⟩ := ih
      obtain ⟨B', hB'free, hB'sum⟩ := glue_step hk hδ hremote B hBfree
      refine ⟨B', hB'free, ?_⟩
      push_cast
      rw [add_mul, one_mul]
      linarith
  let m : ℕ := Nat.floor (max 0 M / (δ / 4)) + 1
  obtain ⟨B, hBfree, hBsum⟩ := hsteps m
  refine ⟨B, hBfree, ?_⟩
  have hδ4 : 0 < δ / 4 := by linarith
  have hm_gt : max 0 M / (δ / 4) < (m : ℝ) := by
    have h := Nat.lt_floor_add_one (max 0 M / (δ / 4))
    simpa [m] using h
  have hmul : max 0 M < (m : ℝ) * (δ / 4) := (div_lt_iff₀ hδ4).mp hm_gt
  have hMle : M ≤ max 0 M := le_max_right 0 M
  linarith
