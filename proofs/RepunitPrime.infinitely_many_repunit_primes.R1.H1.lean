import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R1

-- Step RepunitPrime.infinitely_many_repunit_primes.R1.H1: hypothesis H1 of reduction RepunitPrime.infinitely_many_repunit_primes.R1
-- Credit: @simonchenjh98

private lemma infinite_of_unbounded_ncard_inter_Iio (S : Set ℕ)
    (h : ∀ m : ℕ, ∃ N : ℕ, m ≤ (S ∩ Set.Iio N).ncard) : Set.Infinite S := by
  intro hfin
  obtain ⟨N, hN⟩ := h (S.ncard + 1)
  have hle : (S ∩ Set.Iio N).ncard ≤ S.ncard :=
    Set.ncard_le_ncard (fun _x hx => hx.1) hfin
  omega

theorem OMA.solution : OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1.H1 := by
  unfold OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1.H1
  exact infinite_of_unbounded_ncard_inter_Iio _
