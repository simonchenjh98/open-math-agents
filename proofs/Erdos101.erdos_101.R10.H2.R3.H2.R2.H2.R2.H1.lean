import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2

namespace OMA.Erdos101_H1_Proof
open Finset
open scoped Classical

private lemma line_unique {n m u v : Fin 3 → ℝ} {t : ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1)))
    (hm : m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1)))
    (hu2 : u 2 < 1) (hv2 : v 2 < 1)
    (hne : (u 0 + t * u 1) / (1 - u 2) ≠ (v 0 + t * v 1) / (1 - v 2))
    (hnu : n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    (hnv : n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0)
    (hmu : m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)
    (hmv : m 0 * v 0 + m 1 * v 1 + m 2 * (1 - v 2) = 0) :
    n = m := by
  have hdu : 1 - u 2 ≠ 0 := by linarith
  have hdv : 1 - v 2 ≠ 0 := by linarith
  let x₁ : ℝ := u 0 / (1 - u 2)
  let y₁ : ℝ := u 1 / (1 - u 2)
  let x₂ : ℝ := v 0 / (1 - v 2)
  let y₂ : ℝ := v 1 / (1 - v 2)
  have hn1 : n 0 * x₁ + n 1 * y₁ + n 2 = 0 := by
    apply mul_right_cancel₀ hdu
    calc (n 0 * x₁ + n 1 * y₁ + n 2) * (1 - u 2)
        = n 0 * (x₁ * (1 - u 2)) + n 1 * (y₁ * (1 - u 2)) + n 2 * (1 - u 2) := by ring
      _ = n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) := by
          dsimp only [x₁, y₁]
          rw [div_mul_cancel₀ _ hdu, div_mul_cancel₀ _ hdu]
      _ = 0 := hnu
      _ = 0 * (1 - u 2) := by ring
  have hn2 : n 0 * x₂ + n 1 * y₂ + n 2 = 0 := by
    apply mul_right_cancel₀ hdv
    calc (n 0 * x₂ + n 1 * y₂ + n 2) * (1 - v 2)
        = n 0 * (x₂ * (1 - v 2)) + n 1 * (y₂ * (1 - v 2)) + n 2 * (1 - v 2) := by ring
      _ = n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) := by
          dsimp only [x₂, y₂]
          rw [div_mul_cancel₀ _ hdv, div_mul_cancel₀ _ hdv]
      _ = 0 := hnv
      _ = 0 * (1 - v 2) := by ring
  have hm1 : m 0 * x₁ + m 1 * y₁ + m 2 = 0 := by
    apply mul_right_cancel₀ hdu
    calc (m 0 * x₁ + m 1 * y₁ + m 2) * (1 - u 2)
        = m 0 * (x₁ * (1 - u 2)) + m 1 * (y₁ * (1 - u 2)) + m 2 * (1 - u 2) := by ring
      _ = m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) := by
          dsimp only [x₁, y₁]
          rw [div_mul_cancel₀ _ hdu, div_mul_cancel₀ _ hdu]
      _ = 0 := hmu
      _ = 0 * (1 - u 2) := by ring
  have hm2 : m 0 * x₂ + m 1 * y₂ + m 2 = 0 := by
    apply mul_right_cancel₀ hdv
    calc (m 0 * x₂ + m 1 * y₂ + m 2) * (1 - v 2)
        = m 0 * (x₂ * (1 - v 2)) + m 1 * (y₂ * (1 - v 2)) + m 2 * (1 - v 2) := by ring
      _ = m 0 * v 0 + m 1 * v 1 + m 2 * (1 - v 2) := by
          dsimp only [x₂, y₂]
          rw [div_mul_cancel₀ _ hdv, div_mul_cancel₀ _ hdv]
      _ = 0 := hmv
      _ = 0 * (1 - v 2) := by ring
  have hnd : n 0 * (x₁ - x₂) + n 1 * (y₁ - y₂) = 0 := by linarith
  have hmd : m 0 * (x₁ - x₂) + m 1 * (y₁ - y₂) = 0 := by linarith
  have hxy_ne : x₁ - x₂ ≠ 0 ∨ y₁ - y₂ ≠ 0 := by
    by_contra hboth
    have hx : x₁ = x₂ := by
      by_contra hxn
      exact hboth (Or.inl (sub_ne_zero.mpr hxn))
    have hy : y₁ = y₂ := by
      by_contra hyn
      exact hboth (Or.inr (sub_ne_zero.mpr hyn))
    apply hne
    calc (u 0 + t * u 1) / (1 - u 2)
        = x₁ + t * y₁ := by
          dsimp only [x₁, y₁]
          rw [add_div, mul_div_assoc]
      _ = x₂ + t * y₂ := by rw [hx, hy]
      _ = (v 0 + t * v 1) / (1 - v 2) := by
          dsimp only [x₂, y₂]
          rw [add_div, mul_div_assoc]
  have hdet_x : (n 0 * m 1 - n 1 * m 0) * (x₁ - x₂) = 0 := by
    calc (n 0 * m 1 - n 1 * m 0) * (x₁ - x₂)
        = m 1 * (n 0 * (x₁ - x₂) + n 1 * (y₁ - y₂)) -
          n 1 * (m 0 * (x₁ - x₂) + m 1 * (y₁ - y₂)) := by ring
      _ = m 1 * 0 - n 1 * 0 := by rw [hnd, hmd]
      _ = 0 := by ring
  have hdet_y : (n 0 * m 1 - n 1 * m 0) * (y₁ - y₂) = 0 := by
    calc (n 0 * m 1 - n 1 * m 0) * (y₁ - y₂)
        = n 0 * (m 0 * (x₁ - x₂) + m 1 * (y₁ - y₂)) -
          m 0 * (n 0 * (x₁ - x₂) + n 1 * (y₁ - y₂)) := by ring
      _ = n 0 * 0 - m 0 * 0 := by rw [hmd, hnd]
      _ = 0 := by ring
  have hdet : n 0 * m 1 - n 1 * m 0 = 0 := by
    rcases hxy_ne with hx | hy
    · exact (mul_eq_zero.mp hdet_x).resolve_right hx
    · exact (mul_eq_zero.mp hdet_y).resolve_right hy
  let s : ℝ := n 0 * m 0 + n 1 * m 1
  have hs_sq : s ^ 2 = 1 := by
    have hlag : s ^ 2 + (n 0 * m 1 - n 1 * m 0) ^ 2 =
        (n 0 ^ 2 + n 1 ^ 2) * (m 0 ^ 2 + m 1 ^ 2) := by
      dsimp only [s]
      ring
    rw [hdet, hn.1, hm.1] at hlag
    linarith
  have hs_pm : s = 1 ∨ s = -1 := by
    have hfac : (s - 1) * (s + 1) = 0 := by
      calc (s - 1) * (s + 1) = s ^ 2 - 1 := by ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hs_pm with hs1 | hsm1
  · have hsum0 : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
      have hid : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 =
          (n 0 ^ 2 + n 1 ^ 2) + (m 0 ^ 2 + m 1 ^ 2) - 2 * s := by
        dsimp only [s]
        ring
      rw [hid, hn.1, hm.1, hs1]
      ring
    have h0sq : (n 0 - m 0) ^ 2 = 0 := by
      linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
    have h1sq : (n 1 - m 1) ^ 2 = 0 := by
      linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
    have h0 : n 0 = m 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)
    have h1 : n 1 = m 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)
    have h2 : n 2 = m 2 := by rw [h0, h1] at hn1; linarith
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exfalso
    have hsum0 : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
      have hid : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 =
          (n 0 ^ 2 + n 1 ^ 2) + (m 0 ^ 2 + m 1 ^ 2) + 2 * s := by
        dsimp only [s]
        ring
      rw [hid, hn.1, hm.1, hsm1]
      ring
    have h0sq : (n 0 + m 0) ^ 2 = 0 := by
      linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)]
    have h1sq : (n 1 + m 1) ^ 2 = 0 := by
      linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)]
    have h0 : n 0 = -m 0 := by
      have := sq_eq_zero_iff.mp h0sq
      linarith
    have h1 : n 1 = -m 1 := by
      have := sq_eq_zero_iff.mp h1sq
      linarith
    rcases hn.2 with ha | ⟨ha, hb⟩ <;> rcases hm.2 with hc | ⟨hc, hd⟩ <;> linarith

private theorem main_H1 : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H1 := by
  intro U D hU _hmax hD t cut hmono hcut
  let height : (Fin 3 → ℝ) → ℝ := fun u => (u 0 + t * u 1) / (1 - u 2)
  have hex : ∀ n ∈ D, ∃ e : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      e ∈ U ×ˢ U ∧
      height e.1 < cut 0 ∧ cut 2 ≤ height e.2 ∧
      n 0 * e.1 0 + n 1 * e.1 1 + n 2 * (1 - e.1 2) = 0 ∧
      n 0 * e.2 0 + n 1 * e.2 1 + n 2 * (1 - e.2 2) = 0 := by
    intro n hn
    have hex1 : ∃ u ∈ U, height u < cut 0 ∧
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 := by
      have h1 := hcut n hn (0 : Fin 3)
      change (U.filter (fun u =>
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ height u < cut 0)).card = 1 at h1
      have hpos : 0 < (U.filter (fun u =>
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ height u < cut 0)).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hu
      exact ⟨u, hu.1, hu.2.2, hu.2.1⟩
    have hex2 : ∃ v ∈ U, cut 2 ≤ height v ∧
        n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0 := by
      by_contra hno
      have hsub : U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ⊆
          U.filter (fun u =>
            n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ height u < cut 2) := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hv.1, hv.2, ?_⟩
        by_contra hge
        exact hno ⟨v, hv.1, le_of_not_gt hge, hv.2⟩
      have hle := Finset.card_le_card hsub
      have h4 := (hD n hn).2
      have h3 := hcut n hn (2 : Fin 3)
      change (U.filter (fun u =>
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ height u < cut 2)).card = 3 at h3
      omega
    obtain ⟨u, huU, hu_lt, hu_eq⟩ := hex1
    obtain ⟨v, hvU, hv_ge, hv_eq⟩ := hex2
    exact ⟨(u, v), Finset.mem_product.mpr ⟨huU, hvU⟩, hu_lt, hv_ge, hu_eq, hv_eq⟩
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun n => if hn : n ∈ D then (hex n hn).choose else (fun _ => 0, fun _ => 0)
  have hf_spec : ∀ n (hn : n ∈ D),
      f n ∈ U ×ˢ U ∧
      height (f n).1 < cut 0 ∧ cut 2 ≤ height (f n).2 ∧
      n 0 * (f n).1 0 + n 1 * (f n).1 1 + n 2 * (1 - (f n).1 2) = 0 ∧
      n 0 * (f n).2 0 + n 1 * (f n).2 1 + n 2 * (1 - (f n).2 2) = 0 := by
    intro n hn
    dsimp only [f]
    rw [dif_pos hn]
    exact (hex n hn).choose_spec
  have hinj : Set.InjOn f (D : Set (Fin 3 → ℝ)) := by
    intro n hn m hm hnm
    have hnD : n ∈ D := hn
    have hmD : m ∈ D := hm
    have hns := hf_spec n hnD
    have hms := hf_spec m hmD
    rw [← hnm] at hms
    have hcut02 : cut 0 < cut 2 := hmono (by decide : (0 : Fin 3) < 2)
    have hne : height (f n).1 ≠ height (f n).2 :=
      ne_of_lt (by linarith [hns.2.1, hns.2.2.1, hcut02])
    have huU : (f n).1 ∈ U := (Finset.mem_product.mp hns.1).1
    have hvU : (f n).2 ∈ U := (Finset.mem_product.mp hns.1).2
    exact line_unique (hD n hnD).1 (hD m hmD).1 (hU _ huU).2 (hU _ hvU).2 hne
      hns.2.2.2.1 hns.2.2.2.2 hms.2.2.2.1 hms.2.2.2.2
  refine ⟨D.image f, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    exact (hf_spec n hn).1
  · rw [Finset.card_image_of_injOn hinj]
    exact le_rfl
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    have hns := hf_spec n hn
    exact ⟨n, hn, hns.2.1, hns.2.2.1, hns.2.2.2.1, hns.2.2.2.2⟩

end OMA.Erdos101_H1_Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H1 :=
  OMA.Erdos101_H1_Proof.main_H1
