import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro C d hd S hS
  have h2d_ge2 : 2 ≤ 2 ^ d := by
    have h : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using h
  by_cases hC0 : C = 0
  · subst hC0
    have hcard0 : S.card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hle := (hS p hp).2.2
      simp only [pow_zero] at hle
      omega
    omega
  have hp_dvd : ∀ p ∈ S, p ∣ 2 ^ d - 1 := by
    intro p hp
    obtain ⟨_, hord, _⟩ := hS p hp
    have h1 : (2 : ZMod p) ^ d = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (2 : ZMod p)
    have h1le : 1 ≤ 2 ^ d := by omega
    have hz : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h1, sub_self]
    exact (ZMod.natCast_eq_zero_iff (2 ^ d - 1) p).mp hz
  have hprod_dvd : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p ∧ p ∣ 2 ^ d - 1) → (∏ p ∈ T, p) ∣ 2 ^ d - 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert p T hpT ih =>
      intro hT
      rw [Finset.prod_insert hpT]
      have hpP : p.Prime := (hT p (Finset.mem_insert_self p T)).1
      have hpD : p ∣ 2 ^ d - 1 := (hT p (Finset.mem_insert_self p T)).2
      have hTD : (∏ q ∈ T, q) ∣ 2 ^ d - 1 := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
      have hcop : p.Coprime (∏ q ∈ T, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hqP : q.Prime := (hT q (Finset.mem_insert_of_mem hq)).1
        have hne : p ≠ q := fun h => hpT (h ▸ hq)
        exact (Nat.coprime_primes hpP hqP).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd hpD hTD
  have hS_dvd : (∏ p ∈ S, p) ∣ 2 ^ d - 1 :=
    hprod_dvd S (fun p hp => ⟨(hS p hp).1, hp_dvd p hp⟩)
  have hprod_lt : ∏ p ∈ S, p < 2 ^ d := by
    have hpos : 0 < 2 ^ d - 1 := by omega
    have hle := Nat.le_of_dvd hpos hS_dvd
    omega
  have hpow_le : (2 ^ d) ^ S.card ≤ (∏ p ∈ S, p) ^ C := by
    rw [← Finset.prod_pow]
    calc (2 ^ d) ^ S.card = ∏ _p ∈ S, 2 ^ d := by simp
      _ ≤ ∏ p ∈ S, p ^ C := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hS p hp).2.2)
  have hpow_lt : (∏ p ∈ S, p) ^ C < (2 ^ d) ^ C := Nat.pow_lt_pow_left hprod_lt hC0
  have hlt : (2 ^ d) ^ S.card < (2 ^ d) ^ C := lt_of_le_of_lt hpow_le hpow_lt
  have hcard_lt : S.card < C := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2 ^ d)).mp hlt
  omega
