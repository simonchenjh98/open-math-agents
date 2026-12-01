import OMAReductions.R_Erdos420_erdos_420_parts_iii_R2

-- Step Erdos420.erdos_420.parts.iii.R2.H1: hypothesis H1 of reduction Erdos420.erdos_420.parts.iii.R2
-- Credit: @simonchenjh98

private lemma Ioi_one_subset_closure_range (num den : ℕ → ℕ)
    (h : ∀ a b k : ℕ, 0 < b → b < a → ∃ n : ℕ,
      ((k : ℤ) + 1) * |((num n : ℕ) : ℤ) * (b : ℤ) - (a : ℤ) * ((den n : ℕ) : ℤ)| <
        (b : ℤ) * ((den n : ℕ) : ℤ)) :
    Set.Ioi (1 : ℝ) ⊆ closure (Set.range (fun n : ℕ => (num n : ℝ) / (den n : ℝ))) := by
  intro x hx
  rw [Set.mem_Ioi] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (x - 1) ε
  have hδ_pos : 0 < δ := lt_min (by linarith) hε
  have hδ_x : δ ≤ x - 1 := min_le_left _ _
  have hδ_ε : δ ≤ ε := min_le_right _ _
  set b : ℕ := Nat.ceil (4 / δ) + 1
  have hb_pos : 0 < b := Nat.succ_pos _
  have hb_gt : 4 / δ < (b : ℝ) := by
    have h1 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (b : ℝ) = (Nat.ceil (4 / δ) : ℝ) + 1 := by dsimp only [b]; push_cast; rfl
    linarith
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hbδ : 4 < (b : ℝ) * δ := by
    have hm := mul_lt_mul_of_pos_right hb_gt hδ_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at hm
  set t : ℝ := (x - δ / 4) * (b : ℝ)
  have ht_pos : 0 ≤ t := by
    have hx4 : (1 : ℝ) < x - δ / 4 := by linarith
    exact mul_nonneg (by linarith) (le_of_lt hb0)
  have ht_gt : (b : ℝ) + 3 < t := by
    dsimp only [t]
    have h1 : (1 + 3 * δ / 4) * (b : ℝ) ≤ (x - δ / 4) * (b : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hb0)
    have h2 : (1 + 3 * δ / 4) * (b : ℝ) = (b : ℝ) + 3 / 4 * ((b : ℝ) * δ) := by ring
    linarith
  set a : ℕ := Nat.floor t
  have ha_le : (a : ℝ) ≤ t := Nat.floor_le ht_pos
  have ha_gt : t < (a : ℝ) + 1 := Nat.lt_floor_add_one t
  have hbaR : (b : ℝ) < (a : ℝ) := by linarith
  have hba : b < a := (Nat.cast_lt (α := ℝ)).mp hbaR
  set k : ℕ := Nat.ceil (2 / ε)
  have hk_ge : 2 / ε ≤ (k : ℝ) := Nat.le_ceil _
  have hk1_gt : 2 / ε < (k : ℝ) + 1 := by linarith
  have hkeps : 2 < ((k : ℝ) + 1) * ε := by
    have hm := mul_lt_mul_of_pos_right hk1_gt hε
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hm
  obtain ⟨n, hn⟩ := h a b k hb_pos hba
  refine ⟨(num n : ℝ) / (den n : ℝ), ⟨n, rfl⟩, ?_⟩
  have hposk : (0 : ℤ) < (k : ℤ) + 1 := by omega
  have hnonneg : (0 : ℤ) ≤ ((k : ℤ) + 1) * |((num n : ℕ) : ℤ) * (b : ℤ) - (a : ℤ) * ((den n : ℕ) : ℤ)| :=
    mul_nonneg (le_of_lt hposk) (abs_nonneg _)
  have hbd_posZ : (0 : ℤ) < (b : ℤ) * (den n : ℤ) := by linarith
  have hden_posZ : (0 : ℤ) < (den n : ℤ) := by
    by_contra hle
    push_neg at hle
    have h0 : (den n : ℤ) = 0 := by omega
    rw [h0, mul_zero] at hbd_posZ
    omega
  have hden0 : (0 : ℝ) < (den n : ℝ) := by exact_mod_cast hden_posZ
  have hbd0 : (0 : ℝ) < (b : ℝ) * (den n : ℝ) := mul_pos hb0 hden0
  have hZ1 : -((b : ℤ) * (den n : ℤ)) < ((k : ℤ) + 1) * ((num n : ℤ) * (b : ℤ) - (a : ℤ) * (den n : ℤ)) ∧
      ((k : ℤ) + 1) * ((num n : ℤ) * (b : ℤ) - (a : ℤ) * (den n : ℤ)) < (b : ℤ) * (den n : ℤ) := by
    have habs : |((k : ℤ) + 1) * ((num n : ℤ) * (b : ℤ) - (a : ℤ) * (den n : ℤ))| < (b : ℤ) * (den n : ℤ) := by
      rw [abs_mul, abs_of_pos hposk]
      exact hn
    exact abs_lt.mp habs
  have hR1 : -((b : ℝ) * (den n : ℝ)) < ((k : ℝ) + 1) * ((num n : ℝ) * (b : ℝ) - (a : ℝ) * (den n : ℝ)) := by
    have hc : ((-((b : ℤ) * (den n : ℤ)) : ℤ) : ℝ) <
        ((((k : ℤ) + 1) * ((num n : ℤ) * (b : ℤ) - (a : ℤ) * (den n : ℤ)) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.1
    push_cast at hc
    exact hc
  have hR2 : ((k : ℝ) + 1) * ((num n : ℝ) * (b : ℝ) - (a : ℝ) * (den n : ℝ)) < (b : ℝ) * (den n : ℝ) := by
    have hc : ((((k : ℤ) + 1) * ((num n : ℤ) * (b : ℤ) - (a : ℤ) * (den n : ℤ)) : ℤ) : ℝ) <
        (((b : ℤ) * (den n : ℤ) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.2
    push_cast at hc
    exact hc
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbd_lt : (b : ℝ) * (den n : ℝ) < ((k : ℝ) + 1) * ((ε / 2) * ((b : ℝ) * (den n : ℝ))) := by
    have hkeps2 : 1 < ((k : ℝ) + 1) * (ε / 2) := by linarith
    have hm := mul_lt_mul_of_pos_right hkeps2 hbd0
    rw [one_mul, mul_assoc] at hm
    exact hm
  have hfrac_bound : |(num n : ℝ) / (den n : ℝ) - (a : ℝ) / (b : ℝ)| < ε / 2 := by
    have hdiff : (num n : ℝ) / (den n : ℝ) - (a : ℝ) / (b : ℝ) =
        ((num n : ℝ) * (b : ℝ) - (a : ℝ) * (den n : ℝ)) / ((b : ℝ) * (den n : ℝ)) := by
      apply mul_right_cancel₀ (ne_of_gt hbd0)
      calc ((num n : ℝ) / (den n : ℝ) - (a : ℝ) / (b : ℝ)) * ((b : ℝ) * (den n : ℝ))
          = (b : ℝ) * ((num n : ℝ) / (den n : ℝ) * (den n : ℝ)) -
            (den n : ℝ) * ((a : ℝ) / (b : ℝ) * (b : ℝ)) := by ring
        _ = (b : ℝ) * (num n : ℝ) - (den n : ℝ) * (a : ℝ) := by
            rw [div_mul_cancel₀ _ (ne_of_gt hden0), div_mul_cancel₀ _ (ne_of_gt hb0)]
        _ = (num n : ℝ) * (b : ℝ) - (a : ℝ) * (den n : ℝ) := by ring
        _ = ((num n : ℝ) * (b : ℝ) - (a : ℝ) * (den n : ℝ)) / ((b : ℝ) * (den n : ℝ)) * ((b : ℝ) * (den n : ℝ)) :=
            (div_mul_cancel₀ _ (ne_of_gt hbd0)).symm
    rw [hdiff, abs_div, abs_of_pos hbd0, div_lt_iff₀ hbd0, abs_lt]
    constructor
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      rw [mul_neg]
      linarith
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      linarith
  have hab_x : |(a : ℝ) / (b : ℝ) - x| < ε / 2 := by
    have hdiff : (a : ℝ) / (b : ℝ) - x = ((a : ℝ) - x * (b : ℝ)) / (b : ℝ) := by
      apply mul_right_cancel₀ (ne_of_gt hb0)
      calc ((a : ℝ) / (b : ℝ) - x) * (b : ℝ)
          = (a : ℝ) / (b : ℝ) * (b : ℝ) - x * (b : ℝ) := by ring
        _ = (a : ℝ) - x * (b : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hb0)]
        _ = ((a : ℝ) - x * (b : ℝ)) / (b : ℝ) * (b : ℝ) := (div_mul_cancel₀ _ (ne_of_gt hb0)).symm
    rw [hdiff, abs_div, abs_of_pos hb0, div_lt_iff₀ hb0, abs_lt]
    have hδb_le : (b : ℝ) * δ ≤ (b : ℝ) * ε := mul_le_mul_of_nonneg_left hδ_ε (le_of_lt hb0)
    have hεb_eq : ε / 2 * (b : ℝ) = (b : ℝ) * ε / 2 := by ring
    have ht_def : t = x * (b : ℝ) - (b : ℝ) * δ / 4 := by dsimp only [t]; ring
    constructor <;> linarith
  rw [Real.dist_eq, abs_lt]
  have h1 := abs_lt.mp hfrac_bound
  have h2 := abs_lt.mp hab_x
  constructor <;> linarith

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_iii_R2.H1 := by
  unfold OMA.R_Erdos420_erdos_420_parts_iii_R2.H1 Erdos420.F
  intro h f hmono hle htend
  exact Ioi_one_subset_closure_range _ _ (h f hmono hle htend)
