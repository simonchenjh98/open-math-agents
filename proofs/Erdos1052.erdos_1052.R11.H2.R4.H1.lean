import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

namespace OMA.P_Erdos1052_R11_H2_R4_H1

private lemma pow_two_mod_five : ∀ a : ℕ,
    (2 ^ a) % 5 =
      if a % 4 = 0 then 1
      else if a % 4 = 1 then 2
      else if a % 4 = 2 then 4
      else 3
  | 0 => by decide
  | a + 1 => by
    have ih := pow_two_mod_five a
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma two_pow_add_one_dvd_five (a : ℕ) :
    a % 4 = 2 ↔ 5 ∣ 2 ^ a + 1 := by
  have h := pow_two_mod_five a
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
  split_ifs <;> omega

private lemma one_le_fac_five {m : ℕ} (hm : m ≠ 0) (hd : 5 ∣ m) :
    1 ≤ m.factorization 5 := by
  have hmem : 5 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hm⟩
  have hne : m.factorization 5 ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  omega

theorem main_H1 : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 := by
  intro n hn h5 hbal
  have hn0 : n ≠ 0 := hn.2.ne'
  refine ⟨one_le_fac_five hn0 h5, two_pow_add_one_dvd_five (padicValNat 2 n), ?_⟩
  have h2_le : (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤
      (1 + 2 ^ padicValNat 2 n).factorization 5 := by
    split_ifs with hmod
    · have hd : 5 ∣ 1 + 2 ^ padicValNat 2 n := by
        rw [add_comm]
        exact (two_pow_add_one_dvd_five (padicValNat 2 n)).mp hmod
      exact one_le_fac_five (by omega) hd
    · exact Nat.zero_le _
  let S : Finset ℕ := (n.primeFactors.erase 2).erase 5
  let F : Finset ℕ := S.filter (fun p => p ^ n.factorization p % 5 = 4)
  have hF_le : F.card ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 5 := by
    calc F.card = ∑ _p ∈ F, 1 := by simp
      _ ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 5 := by
        apply Finset.sum_le_sum
        intro p hp
        have hmod4 : p ^ n.factorization p % 5 = 4 := (Finset.mem_filter.mp hp).2
        have hd5 : 5 ∣ 1 + p ^ n.factorization p := by
          rw [Nat.dvd_iff_mod_eq_zero]
          omega
        exact one_le_fac_five (by omega) hd5
  have hsum_le : ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 5 ≤
      ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun p => p ^ n.factorization p % 5 = 4) S)]
    exact Nat.le_add_left _ _
  have hS_le : F.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 :=
    hF_le.trans hsum_le
  change F.card + (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤ n.factorization 5
  change n.factorization 5 = (1 + 2 ^ padicValNat 2 n).factorization 5 +
      ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 at hbal
  omega

end OMA.P_Erdos1052_R11_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 :=
  OMA.P_Erdos1052_R11_H2_R4_H1.main_H1
