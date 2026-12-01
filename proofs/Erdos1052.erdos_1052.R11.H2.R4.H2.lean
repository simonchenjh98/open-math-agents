import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

namespace OMA.P_Erdos1052_R11_H2_R4_H2

private lemma pow_mod_five_of_mod_two (p : ℕ) (hp : p % 5 = 2) : ∀ e : ℕ,
    (p ^ e) % 5 =
      if e % 4 = 0 then 1
      else if e % 4 = 1 then 2
      else if e % 4 = 2 then 4
      else 3
  | 0 => by decide
  | e + 1 => by
    have ih := pow_mod_five_of_mod_two p hp e
    rw [pow_succ, Nat.mul_mod, ih, hp]
    split_ifs <;> omega

private lemma pow_mod_five_of_mod_three (p : ℕ) (hp : p % 5 = 3) : ∀ e : ℕ,
    (p ^ e) % 5 =
      if e % 4 = 0 then 1
      else if e % 4 = 1 then 3
      else if e % 4 = 2 then 4
      else 2
  | 0 => by decide
  | e + 1 => by
    have ih := pow_mod_five_of_mod_three p hp e
    rw [pow_succ, Nat.mul_mod, ih, hp]
    split_ifs <;> omega

private lemma pow_mod_five_of_mod_four (p : ℕ) (hp : p % 5 = 4) : ∀ e : ℕ,
    (p ^ e) % 5 = if e % 2 = 0 then 1 else 4
  | 0 => by decide
  | e + 1 => by
    have ih := pow_mod_five_of_mod_four p hp e
    rw [pow_succ, Nat.mul_mod, ih, hp]
    split_ifs <;> omega

private lemma odd_pow_of_odd (p : ℕ) (hp : p % 2 = 1) : ∀ e : ℕ, (p ^ e) % 2 = 1
  | 0 => by decide
  | e + 1 => by
    have ih := odd_pow_of_odd p hp e
    rw [pow_succ, Nat.mul_mod, ih, hp]

theorem main_H2 : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := by
  intro n _hn h5 hne4 p hp
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hpPF : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpPF
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpPF
  have hp5 : p ≠ 5 := fun h => h5 (h ▸ hpdvd)
  have hp_odd : p % 2 = 1 := by
    rcases hpPrime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · exact hodd
  have hpow_odd : p ^ n.factorization p % 2 = 1 :=
    odd_pow_of_odd p hp_odd (n.factorization p)
  have hpow_ne0 : p ^ n.factorization p % 5 ≠ 0 := by
    intro h0
    have hd5 : 5 ∣ p ^ n.factorization p := Nat.dvd_of_mod_eq_zero h0
    have h5p : 5 ∣ p := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow hd5
    have heq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hpPrime).mp h5p
    exact hp5 heq.symm
  have hpow_ne4 : p ^ n.factorization p % 5 ≠ 4 := hne4 p hpPF hp2
  refine ⟨?_, ?_, ?_⟩
  · omega
  · rintro (h2 | h3) he2
    · have h := pow_mod_five_of_mod_two p h2 (n.factorization p)
      split_ifs at h <;> omega
    · have h := pow_mod_five_of_mod_three p h3 (n.factorization p)
      split_ifs at h <;> omega
  · intro h4
    have h := pow_mod_five_of_mod_four p h4 (n.factorization p)
    have hev : n.factorization p % 2 = 0 := by
      split_ifs at h <;> omega
    exact Nat.even_iff.mpr hev

end OMA.P_Erdos1052_R11_H2_R4_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 :=
  OMA.P_Erdos1052_R11_H2_R4_H2.main_H2
