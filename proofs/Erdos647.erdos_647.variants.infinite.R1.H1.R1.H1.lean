import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H1 := by
  intro h2 K
  obtain ⟨t, hKt, hprimes, hbound⟩ := h2 K
  refine ⟨t, hKt, hprimes, ?_⟩
  intro j hj0 hjK hjnot
  obtain ⟨B, hB⟩ := hbound j hj0 hjK hjnot
  let m : ℕ := 2520 * t - j
  have hm_ne : m ≠ 0 := by
    dsimp [m]
    omega
  have hpow_le : ∀ e : ℕ, e + 1 ≤ 2 ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ']
      omega
  have hprod_split :
      (∏ p ∈ m.primeFactors, (m.factorization p + 1)) =
      (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
      (∏ p ∈ m.primeFactors.filter (B < ·), (m.factorization p + 1)) := by
    have h1 := (Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => p ≤ B)
      (fun p => m.factorization p + 1)).symm
    have hfilt : m.primeFactors.filter (fun p => ¬ p ≤ B) = m.primeFactors.filter (B < ·) := by
      ext p
      simp only [Finset.mem_filter, not_le]
    rw [hfilt] at h1
    exact h1
  have hprod_pow : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∏ p ∈ S, 2 ^ f p) = 2 ^ (∑ p ∈ S, f p) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
  have hsecond :
      (∏ p ∈ m.primeFactors.filter (B < ·), (m.factorization p + 1)) ≤
      2 ^ (∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) := by
    rw [← hprod_pow]
    exact Finset.prod_le_prod' (fun p _ => hpow_le (m.factorization p))
  have hcard : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
    Nat.card_divisors hm_ne
  change m.divisors.card ≤ j + 2
  rw [hcard, hprod_split]
  exact le_trans (Nat.mul_le_mul_left _ hsecond) hB
