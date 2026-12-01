import OMAReductions.R_oeis_a309358_R1
import Mathlib

namespace OMA_GenFermatBase10

private def sqMod (m a : ℕ) : ℕ → ℕ
  | 0 => a % m
  | t + 1 =>
    let x := sqMod m a t
    (x * x) % m

private lemma sqMod_eq (m a : ℕ) : ∀ t : ℕ, sqMod m a t = a ^ (2 ^ t) % m
  | 0 => by simp [sqMod]
  | t + 1 => by
    calc
      sqMod m a (t + 1) = (sqMod m a t * sqMod m a t) % m := rfl
      _ = (a ^ (2 ^ t) % m * (a ^ (2 ^ t) % m)) % m := by rw [sqMod_eq m a t]
      _ = (a ^ (2 ^ t) * a ^ (2 ^ t)) % m := (Nat.mul_mod (a ^ (2 ^ t)) (a ^ (2 ^ t)) m).symm
      _ = (a ^ (2 ^ t)) ^ 2 % m := by rw [← pow_two]
      _ = a ^ (2 ^ t * 2) % m := by rw [← pow_mul]
      _ = a ^ (2 ^ (t + 1)) % m := by rw [← pow_succ]

private lemma not_prime_of_sqMod (t p : ℕ) (hp1 : 1 < p) (hp_lt : p < 10 ^ (2 ^ t) + 1)
    (hmod : (sqMod p 10 t + 1) % p = 0) : ¬ (10 ^ 2 ^ t + 1).Prime := by
  have hdvd : p ∣ 10 ^ 2 ^ t + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← sqMod_eq p 10 t, Nat.mod_eq_of_lt hp1]
    exact hmod
  exact Nat.not_prime_of_dvd_of_lt hdvd hp1 hp_lt

private lemma lt_pow_of_le (t p k : ℕ) (hk : k ≤ 2 ^ t) (hp : p ≤ 10 ^ k) :
    p < 10 ^ (2 ^ t) + 1 := by
  have h1 : 10 ^ k ≤ 10 ^ (2 ^ t) := Nat.pow_le_pow_right (by omega) hk
  omega

theorem main_proof : OMA.R_oeis_a309358_R1.H2 := by
  intro t ht2 ht10
  have hcases : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_sqMod 2 73 (by omega) (lt_pow_of_le 2 73 4 (by norm_num) (by norm_num)) rfl
  · exact not_prime_of_sqMod 3 17 (by omega) (lt_pow_of_le 3 17 4 (by norm_num) (by norm_num)) rfl
  · exact not_prime_of_sqMod 4 353 (by omega) (lt_pow_of_le 4 353 4 (by norm_num) (by norm_num)) rfl
  · exact not_prime_of_sqMod 5 19841 (by omega) (lt_pow_of_le 5 19841 10 (by norm_num) (by norm_num)) rfl
  · exact not_prime_of_sqMod 6 1265011073 (by omega) (lt_pow_of_le 6 1265011073 10 (by norm_num) (by norm_num)) rfl
  · exact not_prime_of_sqMod 7 257 (by omega) (lt_pow_of_le 7 257 10 (by norm_num) (by norm_num)) rfl
  · exact not_prime_of_sqMod 8 10753 (by omega) (lt_pow_of_le 8 10753 10 (by norm_num) (by norm_num)) rfl
  · exact not_prime_of_sqMod 9 1514497 (by omega) (lt_pow_of_le 9 1514497 10 (by norm_num) (by norm_num)) rfl

end OMA_GenFermatBase10

theorem OMA.solution : OMA.R_oeis_a309358_R1.H2 :=
  OMA_GenFermatBase10.main_proof
