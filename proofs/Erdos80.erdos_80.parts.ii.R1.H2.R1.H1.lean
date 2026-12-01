import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1_H2_R1
import Mathlib

-- Step Erdos80.erdos_80.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos80.erdos_80.parts.ii.R1.H2.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1.H1 := by
  intro h c hc0 hc4
  obtain ⟨M, _hM, hev⟩ := h c hc0 hc4
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  rw [Asymptotics.isBigO_iff]
  refine ⟨(M : ℝ) * Real.log 2, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  obtain ⟨hex, hall⟩ := hN₀ n hnN
  classical
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin n),
      Erdos80.Admissible c G ∧ Erdos80.bookNumber G = m}.Nonempty := by
    obtain ⟨G₀, inst₀, hG₀⟩ := hex
    have hinst : inst₀ = Classical.decRel G₀.Adj := Subsingleton.elim _ _
    subst hinst
    exact ⟨Erdos80.bookNumber G₀, G₀, hG₀, rfl⟩
  have hmem : Erdos80.f c n ∈ {m : ℕ | ∃ G : SimpleGraph (Fin n),
      Erdos80.Admissible c G ∧ Erdos80.bookNumber G = m} :=
    Nat.sInf_mem hne
  obtain ⟨G, hG_adm, hG_eq⟩ := hmem
  have hlt : n < 2 ^ (M * Erdos80.f c n) := by
    rw [← hG_eq]
    exact hall G hG_adm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_real : (n : ℝ) < (2 : ℝ) ^ (M * Erdos80.f c n) := by
    have hc : (n : ℝ) < ((2 ^ (M * Erdos80.f c n) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    rw [Nat.cast_pow, Nat.cast_ofNat] at hc
    exact hc
  have hlog_lt : Real.log (n : ℝ) < ((M * Erdos80.f c n : ℕ) : ℝ) * Real.log 2 := by
    have h1 := (Real.log_lt_log_iff hn_pos (by positivity)).mpr hlt_real
    rwa [Real.log_pow] at h1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [Nat.cast_mul] at hlog_lt
  have hring : (M : ℝ) * (Erdos80.f c n : ℝ) * Real.log 2 =
      (M : ℝ) * Real.log 2 * (Erdos80.f c n : ℝ) := by ring
  linarith
