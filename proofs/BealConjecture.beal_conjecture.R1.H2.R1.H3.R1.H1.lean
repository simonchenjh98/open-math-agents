import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1

/-!
# Common Prime Factor for Non-Coprime Quartic Beal Solutions (`BealConjecture...R1.H1`)

If `A, B, C` are nonzero natural numbers satisfying `A ^ 4 + B ^ p = C ^ q` with `2 < p`
and `Nat.gcd A B ≠ 1`, then `r = (Nat.gcd A B).minFac` is a prime dividing `A`, `B`,
and `C ^ q = A ^ 4 + B ^ p`, hence dividing `C`.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro A B C p q _hA _hB _hC hp _hpprime _hq _hqprime heq hgcd
  let r : ℕ := (Nat.gcd A B).minFac
  have hrp : r.Prime := Nat.minFac_prime hgcd
  have hrg : r ∣ Nat.gcd A B := Nat.minFac_dvd (Nat.gcd A B)
  have hrA : r ∣ A := dvd_trans hrg (Nat.gcd_dvd_left A B)
  have hrB : r ∣ B := dvd_trans hrg (Nat.gcd_dvd_right A B)
  have hrA4 : r ∣ A ^ 4 := dvd_pow hrA (by decide : (4 : ℕ) ≠ 0)
  have hrBp : r ∣ B ^ p := dvd_pow hrB (by omega : p ≠ 0)
  have hrCq : r ∣ C ^ q := by
    rw [← heq]
    exact dvd_add hrA4 hrBp
  exact ⟨r, hrp, hrA, hrB, hrp.dvd_of_dvd_pow hrCq⟩
