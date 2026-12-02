import OMAReductions.R_Erdos727_erdos_727_R1_H4_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R2.H2 := by
  intro n i p _hp hi h2i hdvd
  have h2_ndvd : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide) h
    omega
  have h2_fac : (2 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2_ndvd
  have hstep : ∀ k : ℕ, k < i →
      (n + k).centralBinom.factorization p =
        (n + k + 1).factorization p + (n + k + 1).centralBinom.factorization p := by
    intro k hk
    set m : ℕ := n + k with hm
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hfac := congrArg (fun x : ℕ => x.factorization p) hrec
    have hne1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hne2 : (m + 1).centralBinom ≠ 0 := Nat.centralBinom_ne_zero (m + 1)
    have hne3 : 2 * (2 * m + 1) ≠ 0 := by omega
    have hne4 : m.centralBinom ≠ 0 := Nat.centralBinom_ne_zero m
    have hne5 : (2 : ℕ) ≠ 0 := by decide
    have hne6 : 2 * m + 1 ≠ 0 := by omega
    rw [Nat.factorization_mul hne1 hne2, Nat.factorization_mul hne3 hne4,
      Nat.factorization_mul hne5 hne6] at hfac
    simp only [Finsupp.add_apply] at hfac
    have hodd_ndvd : ¬ p ∣ 2 * m + 1 := by
      intro hd
      have h2ni : p ∣ 2 * (n + i) := dvd_mul_of_dvd_right hdvd 2
      have hsub : p ∣ 2 * (n + i) - (2 * m + 1) := Nat.dvd_sub h2ni hd
      have hpos : 0 < 2 * (n + i) - (2 * m + 1) := by omega
      have hle := Nat.le_of_dvd hpos hsub
      omega
    have hodd_fac : (2 * m + 1).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hodd_ndvd
    rw [h2_fac, hodd_fac] at hfac
    omega
  have hconst : ∀ k : ℕ, k ≤ i - 1 →
      n.centralBinom.factorization p = (n + k).centralBinom.factorization p := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < i := by omega
      have hmid_ndvd : ¬ p ∣ n + k + 1 := by
        intro hd
        have hsub : p ∣ (n + i) - (n + k + 1) := Nat.dvd_sub hdvd hd
        have hpos : 0 < (n + i) - (n + k + 1) := by omega
        have hle := Nat.le_of_dvd hpos hsub
        omega
      have hmid_fac : (n + k + 1).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hmid_ndvd
      have hst := hstep k hk_lt
      rw [hmid_fac, zero_add] at hst
      rw [ih (by omega), hst]
      rfl
  have h1 := hconst (i - 1) le_rfl
  have h2 := hstep (i - 1) (by omega)
  have heq : n + (i - 1) + 1 = n + i := by omega
  rw [heq] at h2
  rw [h1, h2]
