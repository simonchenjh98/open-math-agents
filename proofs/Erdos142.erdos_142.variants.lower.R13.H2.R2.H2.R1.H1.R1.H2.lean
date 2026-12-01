import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1.H2 := by
  intro N k x d hd hd4 hmem
  have hy : ∀ i < k, 1 ≤ (x + i * d) % (4 * N) ∧ (x + i * d) % (4 * N) ≤ N :=
    fun i hi => Finset.mem_Icc.mp (hmem i hi)
  by_cases hk0 : k = 0
  · exact ⟨0, 1, by omega, fun i hi => by omega⟩
  by_cases hk1 : k = 1
  · refine ⟨x % (4 * N), 1, by omega, fun i hi => ⟨0, by omega, ?_⟩⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  have hk2 : 2 ≤ k := by omega
  have hstep : ∀ i : ℕ, (x + (i + 1) * d) % (4 * N) = ((x + i * d) % (4 * N) + d) % (4 * N) := by
    intro i
    rw [show x + (i + 1) * d = (x + i * d) + d by ring, Nat.mod_add_mod]
  set y0 : ℕ := x % (4 * N)
  set y1 : ℕ := (x + d) % (4 * N)
  have hy0 : 1 ≤ y0 ∧ y0 ≤ N := by
    simpa [y0] using hy 0 (by omega)
  have hy1 : 1 ≤ y1 ∧ y1 ≤ N := by
    simpa [y1] using hy 1 (by omega)
  have hy1_eq : y1 = (y0 + d) % (4 * N) := by
    simp only [y0, y1, Nat.mod_add_mod]
  by_cases hlt : y0 + d < 4 * N
  · have hy1_val : y1 = y0 + d := by
      rw [hy1_eq, Nat.mod_eq_of_lt hlt]
    have hdN : d < N := by omega
    have hclaim : ∀ i < k, (x + i * d) % (4 * N) = y0 + i * d := by
      intro i
      induction i with
      | zero =>
        intro _
        simp [y0]
      | succ i ih =>
        intro hi
        have hi' : i < k := by omega
        have heq := ih hi'
        have hbi := hy i hi'
        rw [hstep i, heq]
        have hsmall : y0 + i * d + d < 4 * N := by omega
        rw [Nat.mod_eq_of_lt hsmall]
        ring
    exact ⟨y0, d, hd, fun i hi => ⟨i, hi, (hclaim i hi).symm⟩⟩
  · have hge : 4 * N ≤ y0 + d := by omega
    have hrem_lt : y0 + d - 4 * N < 4 * N := by omega
    have hy1_val : y1 = y0 + d - 4 * N := by
      rw [hy1_eq]
      have hdecomp : y0 + d = (y0 + d - 4 * N) + 4 * N := by omega
      rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt hrem_lt]
    set e : ℕ := 4 * N - d
    have he_pos : 0 < e := by omega
    have he_lt : e < N := by omega
    have hclaim : ∀ i < k, (x + i * d) % (4 * N) + i * e = y0 := by
      intro i
      induction i with
      | zero =>
        intro _
        simp [y0]
      | succ i ih =>
        intro hi
        have hi' : i < k := by omega
        have heq := ih hi'
        have hbi := hy i hi'
        have hbi1 := hy (i + 1) hi
        set yi : ℕ := (x + i * d) % (4 * N)
        set yi1 : ℕ := (x + (i + 1) * d) % (4 * N)
        have hst : yi1 = (yi + d) % (4 * N) := hstep i
        by_cases hwrap : yi + d < 4 * N
        · have hyi1_eq : yi1 = yi + d := by rw [hst, Nat.mod_eq_of_lt hwrap]
          omega
        · have hge_i : 4 * N ≤ yi + d := by omega
          have hrem_i : yi + d - 4 * N < 4 * N := by omega
          have hyi1_eq : yi1 = yi + d - 4 * N := by
            rw [hst]
            have hdecomp : yi + d = (yi + d - 4 * N) + 4 * N := by omega
            rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt hrem_i]
          have hmul : (i + 1) * e = i * e + e := by ring
          omega
    set a : ℕ := (x + (k - 1) * d) % (4 * N)
    refine ⟨a, e, he_pos, ?_⟩
    intro i hi
    refine ⟨k - 1 - i, by omega, ?_⟩
    have ha := hclaim (k - 1) (by omega)
    have ht := hclaim (k - 1 - i) (by omega)
    have hmul : (k - 1 - i) * e + i * e = (k - 1) * e := by
      rw [← add_mul]
      congr 1
      omega
    omega
