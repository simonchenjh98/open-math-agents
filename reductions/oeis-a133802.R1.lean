import OMAStatements.S_oeis_a133802

/-!
Split the cousin-prime Goldbach exception set equality in OEIS A133802 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a133802_R1

def H1 : Prop :=
  {n : ℕ | 0 < n ∧ Even n ∧ ¬ ∃ p q : ℕ, OMA.S_oeis_a133802.IsCousinPrime p ∧ OMA.S_oeis_a133802.IsCousinPrime q ∧ n = p + q} ⊆
    {2, 4, 8, 12, 68, 72, 76, 278, 282, 286, 638, 642, 644, 648, 652, 908, 912, 916, 1058,
      1062, 1066, 1328, 1332, 1336, 1418, 1422, 2114, 2118, 2122, 2294, 2298, 2302, 2528, 2532,
      2536, 2948, 2952}

def H2 : Prop :=
  {2, 4, 8, 12, 68, 72, 76, 278, 282, 286, 638, 642, 644, 648, 652, 908, 912, 916, 1058,
      1062, 1066, 1328, 1332, 1336, 1418, 1422, 2114, 2118, 2122, 2294, 2298, 2302, 2528, 2532,
      2536, 2948, 2952} ⊆
    {n : ℕ | 0 < n ∧ Even n ∧ ¬ ∃ p q : ℕ, OMA.S_oeis_a133802.IsCousinPrime p ∧ OMA.S_oeis_a133802.IsCousinPrime q ∧ n = p + q}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133802.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a133802_R1
