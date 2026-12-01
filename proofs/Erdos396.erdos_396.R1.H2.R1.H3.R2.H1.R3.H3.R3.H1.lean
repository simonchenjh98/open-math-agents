import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3
import Mathlib

namespace Erdos396R1H2R1H3R2H1R3H3R3H1

open Finset
open scoped Classical

private lemma telescoping_inv_sum (B : ℕ) (hB : 0 < B) :
    ∀ K : ℕ,
      (∑ p ∈ Finset.Ioc B K, ((1 : ℚ) / ((p : ℚ) - 1) - (1 : ℚ) / (p : ℚ))) ≤
        (1 : ℚ) / (B : ℚ) := by
  intro K
  induction K with
  | zero =>
    have hemp : Finset.Ioc B 0 = ∅ := by
      ext x
      simp only [Finset.mem_Ioc]
      constructor
      · intro h; omega
      · intro h; simp at h
    rw [hemp, Finset.sum_empty]
    positivity
  | succ K _ =>
    by_cases hBK : B ≤ K
    · have hexact : ∀ n : ℕ, B ≤ n →
          (∑ p ∈ Finset.Ioc B n, ((1 : ℚ) / ((p : ℚ) - 1) - (1 : ℚ) / (p : ℚ))) =
            (1 : ℚ) / (B : ℚ) - (1 : ℚ) / (n : ℚ) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ n ihn =>
          intro hBn
          by_cases hEq : B = n + 1
          · subst hEq
            have hemp : Finset.Ioc (n + 1) (n + 1) = ∅ := by
              ext x
              simp only [Finset.mem_Ioc]
              constructor
              · intro h; omega
              · intro h; simp at h
            rw [hemp, Finset.sum_empty, sub_self]
          · have hBn' : B ≤ n := by omega
            have hIoc' : Finset.Ioc B (n + 1) = insert (n + 1) (Finset.Ioc B n) := by
              ext x
              simp only [Finset.mem_Ioc, Finset.mem_insert]
              omega
            have hnot' : n + 1 ∉ Finset.Ioc B n := by
              simp only [Finset.mem_Ioc]
              omega
            rw [hIoc', Finset.sum_insert hnot', ihn hBn']
            have hsub : ((n + 1 : ℕ) : ℚ) - 1 = (n : ℚ) := by push_cast; ring
            rw [hsub]
            ring
      rw [hexact (K + 1) (by omega)]
      have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / ((K + 1 : ℕ) : ℚ) := by positivity
      linarith
    · have hemp : Finset.Ioc B (K + 1) = ∅ := by
        ext x
        simp only [Finset.mem_Ioc]
        constructor
        · intro h; omega
        · intro h; simp at h
      rw [hemp, Finset.sum_empty]
      positivity

private lemma sum_div_sq_le (B K T : ℕ) (hB : 0 < B) :
    (∑ p ∈ Finset.Ioc B K, T / p ^ 2) ≤ T / B := by
  have hq : ((∑ p ∈ Finset.Ioc B K, T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
    rw [Nat.cast_sum]
    calc
      ∑ p ∈ Finset.Ioc B K, ((T / p ^ 2 : ℕ) : ℚ)
          ≤ ∑ p ∈ Finset.Ioc B K, (T : ℚ) * ((1 : ℚ) / ((p : ℚ) - 1) - (1 : ℚ) / (p : ℚ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpB : B < p := (Finset.mem_Ioc.mp hp).1
        have hp2 : 2 ≤ p := by omega
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
        have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
          have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
          linarith
        have hdiv_le : ((T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / ((p : ℚ) ^ 2) := by
          have hmul : (T / p ^ 2) * p ^ 2 ≤ T := Nat.div_mul_le_self T (p ^ 2)
          have hmulq : ((T / p ^ 2 : ℕ) : ℚ) * (p : ℚ) ^ 2 ≤ (T : ℚ) := by exact_mod_cast hmul
          exact (le_div_iff₀ (pow_pos hp_pos 2)).mpr hmulq
        have hdiff : (1 : ℚ) / ((p : ℚ) - 1) - (1 : ℚ) / (p : ℚ) =
            (1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) := by
          field_simp [ne_of_gt hpm1_pos, ne_of_gt hp_pos]
          ring
        have hcomp : (1 : ℚ) / ((p : ℚ) ^ 2) ≤ (1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) := by
          rw [div_le_div_iff₀ (pow_pos hp_pos 2) (mul_pos hpm1_pos hp_pos)]
          nlinarith
        have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
        calc
          ((T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / ((p : ℚ) ^ 2) := hdiv_le
          _ = (T : ℚ) * ((1 : ℚ) / ((p : ℚ) ^ 2)) := by ring
          _ ≤ (T : ℚ) * ((1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ))) :=
            mul_le_mul_of_nonneg_left hcomp hT0
          _ = (T : ℚ) * ((1 : ℚ) / ((p : ℚ) - 1) - (1 : ℚ) / (p : ℚ)) := by rw [hdiff]
      _ = (T : ℚ) * ∑ p ∈ Finset.Ioc B K, ((1 : ℚ) / ((p : ℚ) - 1) - (1 : ℚ) / (p : ℚ)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (T : ℚ) * ((1 : ℚ) / (B : ℚ)) :=
        mul_le_mul_of_nonneg_left (telescoping_inv_sum B hB K) (Nat.cast_nonneg T)
      _ = (T : ℚ) / (B : ℚ) := by ring
  have hBpos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
  have hmulq : ((∑ p ∈ Finset.Ioc B K, T / p ^ 2 : ℕ) : ℚ) * (B : ℚ) ≤ (T : ℚ) :=
    (le_div_iff₀ hBpos).mp hq
  have hmul : (∑ p ∈ Finset.Ioc B K, T / p ^ 2) * B ≤ T := by exact_mod_cast hmulq
  exact (Nat.le_div_iff_mul_le hB).mpr hmul

private lemma not_dvd_factorial_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ B : ℕ, B < p → ¬ p ∣ B.factorial := by
  intro B
  induction B with
  | zero => intro _ hd; exact hp.not_dvd_one hd
  | succ B ih =>
    intro hlt hd
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have hle : p ≤ B + 1 := Nat.le_of_dvd (Nat.succ_pos B) h1
      omega
    · exact ih (by omega) h2

private lemma prime_sq_coprime_fac_pow {p B m : ℕ} (hp : p.Prime) (hpB : B < p) :
    (p ^ 2).Coprime (B.factorial ^ (m + 1)) := by
  have hnd : ¬ p ∣ B.factorial := not_dvd_factorial_of_lt hp B hpB
  have hcop1 : p.Coprime B.factorial := hp.coprime_iff_not_dvd.mpr hnd
  exact (hcop1.pow_left 2).pow_right (m + 1)

private lemma single_prime_fiber_card_le {M T p c : ℕ} (hp_pos : 0 < p)
    (hcop : (p ^ 2).Coprime M) (hc : c < M) :
    ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - c)).card ≤ T / p ^ 2 + 1 := by
  let S : Finset ℕ := (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - c)
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have hmod_eq : ∀ t1 ∈ S, ∀ t2 ∈ S, t1 % p ^ 2 = t2 % p ^ 2 := by
    intro t1 ht1 t2 ht2
    have h1 : p ^ 2 ∣ M * (t1 + 1) - c := (Finset.mem_filter.mp ht1).2
    have h2 : p ^ 2 ∣ M * (t2 + 1) - c := (Finset.mem_filter.mp ht2).2
    have hc1 : c ≤ M * (t1 + 1) := by
      have : M ≤ M * (t1 + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t1)
      omega
    have hc2 : c ≤ M * (t2 + 1) := by
      have : M ≤ M * (t2 + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t2)
      omega
    have hdvd_diff : ∀ a b : ℕ, a ≤ b → c ≤ M * (a + 1) →
        p ^ 2 ∣ M * (a + 1) - c → p ^ 2 ∣ M * (b + 1) - c → p ^ 2 ∣ b - a := by
      intro a b hab hca ha hb
      have hsub : M * (b + 1) - c - (M * (a + 1) - c) = M * (b - a) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 : M * (b + 1) = M * b + M := by ring
        have h2 : M * (a + 1) = M * a + M := by ring
        have hle : M * a ≤ M * b := Nat.mul_le_mul_left M hab
        omega
      have hdvdM : p ^ 2 ∣ M * (b - a) := by
        rw [← hsub]
        exact Nat.dvd_sub hb ha
      exact hcop.dvd_of_dvd_mul_left hdvdM
    rcases le_total t1 t2 with hle | hle
    · have hd : p ^ 2 ∣ t2 - t1 := hdvd_diff t1 t2 hle hc1 h1 h2
      obtain ⟨q, hq⟩ := hd
      have ht2_eq : t2 = t1 + p ^ 2 * q := by omega
      rw [ht2_eq, Nat.add_mul_mod_self_left]
    · have hd : p ^ 2 ∣ t1 - t2 := hdvd_diff t2 t1 hle hc2 h2 h1
      obtain ⟨q, hq⟩ := hd
      have ht1_eq : t1 = t2 + p ^ 2 * q := by omega
      rw [ht1_eq, Nat.add_mul_mod_self_left]
  have hinj : Set.InjOn (fun t : ℕ => t / p ^ 2) (S : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    have hm : t1 % p ^ 2 = t2 % p ^ 2 := hmod_eq t1 ht1 t2 ht2
    have h1 := Nat.div_add_mod t1 (p ^ 2)
    have h2 := Nat.div_add_mod t2 (p ^ 2)
    dsimp only at heq
    rw [← h1, ← h2, heq, hm]
  have hmaps : S.image (fun t : ℕ => t / p ^ 2) ⊆ Finset.range (T / p ^ 2 + 1) := by
    intro y hy
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hy
    have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp htS).1
    have hle : t / p ^ 2 ≤ T / p ^ 2 := Nat.div_le_div_right htT.le
    exact Finset.mem_range.mpr (by omega)
  calc
    S.card = (S.image (fun t : ℕ => t / p ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / p ^ 2 + 1)).card := Finset.card_le_card hmaps
    _ = T / p ^ 2 + 1 := Finset.card_range _

private theorem main_H1 :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3.H1 := by
  intro m B T hB
  dsimp only
  let M : ℕ := B.factorial ^ (m + 1)
  have hBpos : 0 < B := by omega
  have hBM : B ≤ M :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega : m + 1 ≠ 0) _)
  let K : ℕ := Nat.sqrt (M * T)
  let badI (i : ℕ) : Finset ℕ :=
    (Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)
  have hsub_all :
      (Finset.range T).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      (Finset.range (m + 1)).biUnion badI := by
    intro t ht
    obtain ⟨htT, p, hp, hpB, i, him, hdvd⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htT, p, hp, hpB, hdvd⟩⟩
  have hbadI_le : ∀ i ∈ Finset.range (m + 1), (badI i).card ≤ T / B + K + 1 := by
    intro i hi
    have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
    let fiberP (p : ℕ) : Finset ℕ :=
      (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - (i + 1))
    have hsub_i : badI i ⊆ ((Finset.Ioc B K).filter Nat.Prime).biUnion fiberP := by
      intro t ht
      obtain ⟨htT, p, hp, hpB, hdvd⟩ := Finset.mem_filter.mp ht
      have hsub_eq : (M * (t + 1) - 1) - i = M * (t + 1) - (i + 1) := by omega
      rw [hsub_eq] at hdvd
      have ht_lt : t < T := Finset.mem_range.mp htT
      have hpos : 0 < M * (t + 1) - (i + 1) := by
        have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        omega
      have hp2_le : p ^ 2 ≤ M * (t + 1) - (i + 1) := Nat.le_of_dvd hpos hdvd
      have hMT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      have hp_le_K : p ≤ K := Nat.le_sqrt.mpr (by rw [← sq]; omega)
      exact Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpB, hp_le_K⟩, hp⟩,
        Finset.mem_filter.mpr ⟨htT, hdvd⟩⟩
    calc
      (badI i).card
          ≤ (((Finset.Ioc B K).filter Nat.Prime).biUnion fiberP).card :=
        Finset.card_le_card hsub_i
      _ ≤ ∑ p ∈ (Finset.Ioc B K).filter Nat.Prime, (fiberP p).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.Ioc B K).filter Nat.Prime, (T / p ^ 2 + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpIoc, hpPrime⟩ := Finset.mem_filter.mp hp
        have hpB : B < p := (Finset.mem_Ioc.mp hpIoc).1
        exact single_prime_fiber_card_le hpPrime.pos (prime_sq_coprime_fac_pow hpPrime hpB)
          (by omega)
      _ ≤ ∑ p ∈ Finset.Ioc B K, (T / p ^ 2 + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = (∑ p ∈ Finset.Ioc B K, T / p ^ 2) + (Finset.Ioc B K).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ T / B + K + 1 := by
        have h1 : (∑ p ∈ Finset.Ioc B K, T / p ^ 2) ≤ T / B := sum_div_sq_le B K T hBpos
        have h2 : (Finset.Ioc B K).card ≤ K := by rw [Nat.card_Ioc]; omega
        omega
  calc
    ((Finset.range T).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
        ≤ ((Finset.range (m + 1)).biUnion badI).card := Finset.card_le_card hsub_all
    _ ≤ ∑ i ∈ Finset.range (m + 1), (badI i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (m + 1), (T / B + K + 1) := Finset.sum_le_sum hbadI_le
    _ = (m + 1) * (T / B + K + 1) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end Erdos396R1H2R1H3R2H1R3H3R3H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3.H1 :=
  Erdos396R1H2R1H3R2H1R3H3R3H1.main_H1
