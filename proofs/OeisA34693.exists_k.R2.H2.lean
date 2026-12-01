import OMAReductions.R_OeisA34693_exists_k_R2

namespace OMA.OeisA34693_R2_H2

/-! ### Part 0: Small-prime exclusion helpers via `Fin` decidability -/

private lemma prime_ge5_of_ne23 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) : 5 ≤ q := by
  have hcheck : ∀ r : Fin 5, r.val.Prime → r.val ≠ 2 → r.val ≠ 3 → False := by decide
  by_contra hlt
  exact hcheck ⟨q, by omega⟩ hq h2 h3

private lemma prime_ge11_of_not_2357 {q : ℕ} (hq : q.Prime)
    (h2 : q ≠ 2) (h3 : q ≠ 3) (h5 : q ≠ 5) (h7 : q ≠ 7) : 11 ≤ q := by
  have hcheck : ∀ r : Fin 11,
      r.val.Prime → r.val ≠ 2 → r.val ≠ 3 → r.val ≠ 5 → r.val ≠ 7 → False := by decide
  by_contra hlt
  exact hcheck ⟨q, by omega⟩ hq h2 h3 h5 h7

private lemma prime_ge31_of_mod3_eq1 {q : ℕ} (hq : q.Prime) (hm : q % 3 = 1)
    (h7 : q ≠ 7) (h13 : q ≠ 13) (h19 : q ≠ 19) : 31 ≤ q := by
  have hcheck : ∀ r : Fin 31,
      r.val.Prime → r.val % 3 = 1 → r.val ≠ 7 → r.val ≠ 13 → r.val ≠ 19 → False := by decide
  by_contra hlt
  exact hcheck ⟨q, by omega⟩ hq hm h7 h13 h19

private lemma prime_ge31_of_not_le29 {q : ℕ} (hq : q.Prime)
    (h2 : q ≠ 2) (h3 : q ≠ 3) (h5 : q ≠ 5) (h7 : q ≠ 7) (h11 : q ≠ 11)
    (h13 : q ≠ 13) (h17 : q ≠ 17) (h19 : q ≠ 19) (h23 : q ≠ 23) (h29 : q ≠ 29) : 31 ≤ q := by
  have hcheck : ∀ r : Fin 31,
      r.val.Prime → r.val ≠ 2 → r.val ≠ 3 → r.val ≠ 5 → r.val ≠ 7 → r.val ≠ 11 →
      r.val ≠ 13 → r.val ≠ 17 → r.val ≠ 19 → r.val ≠ 23 → r.val ≠ 29 → False := by decide
  by_contra hlt
  exact hcheck ⟨q, by omega⟩ hq h2 h3 h5 h7 h11 h13 h17 h19 h23 h29

/-! ### Part 1: Wheel-mod-6 upper bound on primes up to `s` -/

private lemma prime_mod_six {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5 := by
  by_cases h2 : 2 ∣ p
  · rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
    · omega
    · exact Or.inl h.symm
  · by_cases h3 : 3 ∣ p
    · rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h
      · omega
      · exact Or.inr (Or.inl h.symm)
    · have hm2 : p % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
      have hm3 : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      omega

private lemma card_wheel6_Icc_le :
    ∀ s : ℕ, ((Finset.Icc 2 s).filter (fun p => p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5)).card ≤
      s / 3 + 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s < 10
    · interval_cases s <;> decide
    · let t : ℕ := s - 6
      have ht4 : 4 ≤ t := by omega
      have hts : s = t + 6 := by omega
      rw [hts]
      have hunion : Finset.Icc 2 (t + 6) = Finset.Icc 2 t ∪ Finset.Icc (t + 1) (t + 6) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      rw [hunion, Finset.filter_union]
      have hle_u := Finset.card_union_le
        ((Finset.Icc 2 t).filter (fun p => p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5))
        ((Finset.Icc (t + 1) (t + 6)).filter (fun p => p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5))
      have hih : ((Finset.Icc 2 t).filter (fun p => p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5)).card ≤
          t / 3 + 2 := ih t (by omega)
      have hblk : ((Finset.Icc (t + 1) (t + 6)).filter
          (fun p => p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5)).card ≤ 2 := by
        have hinj : ((Finset.Icc (t + 1) (t + 6)).filter
            (fun p => p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5)).card ≤ ({1, 5} : Finset ℕ).card := by
          apply Finset.card_le_card_of_injOn (fun x => x % 6)
          · intro x hx
            obtain ⟨hxI, hxP⟩ := Finset.mem_filter.mp hx
            obtain ⟨hlo, _⟩ := Finset.mem_Icc.mp hxI
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          · intro x hx y hy hxy
            obtain ⟨hxI, _⟩ := Finset.mem_filter.mp hx
            obtain ⟨hyI, _⟩ := Finset.mem_filter.mp hy
            obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxI
            obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hyI
            omega
        have h2 : ({1, 5} : Finset ℕ).card = 2 := by decide
        omega
      omega

private lemma card_primes_Icc_le (s : ℕ) :
    ((Finset.Icc 2 s).filter Nat.Prime).card ≤ s / 3 + 2 := by
  refine (Finset.card_le_card ?_).trans (card_wheel6_Icc_le s)
  intro p hp
  obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpI, prime_mod_six hpP⟩

/-! ### Part 2: Solution counts for `x^2 ≡ 1` and `x^3 ≡ 1` mod `n` -/

private def sol2 (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun x => x ^ 2 ≡ 1 [MOD n])

private def sol3 (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun x => x ^ 3 ≡ 1 [MOD n])

private lemma card_sol_mul_le {a b d : ℕ} (hcop : Nat.Coprime a b) :
    ((Finset.range (a * b)).filter (fun x => x ^ d ≡ 1 [MOD a * b])).card ≤
      ((Finset.range a).filter (fun x => x ^ d ≡ 1 [MOD a])).card *
      ((Finset.range b).filter (fun x => x ^ d ≡ 1 [MOD b])).card := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hb0 : b = 0
  · subst hb0; simp
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x => (x % a, x % b))
  · intro x hx
    obtain ⟨_, hmod⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x ha), ?_⟩
      exact (Nat.ModEq.pow d (Nat.mod_modEq x a)).trans (hmod.of_dvd (dvd_mul_right a b))
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hb), ?_⟩
      exact (Nat.ModEq.pow d (Nat.mod_modEq x b)).trans (hmod.of_dvd (dvd_mul_left b a))
  · intro x hx y hy hxy
    have hxr : x < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hyr : y < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hxa : x % a = y % a := congrArg Prod.fst hxy
    have hxb : x % b = y % b := congrArg Prod.snd hxy
    have hdvd_diff : ∀ {u v : ℕ}, u ≤ v → v < a * b → u % a = v % a → u % b = v % b → u = v := by
      intro u v huv hv hua hub
      have ha_dvd : a ∣ v - u := by
        refine ⟨v / a - u / a, ?_⟩
        have h1 := Nat.div_add_mod u a
        have h2 := Nat.div_add_mod v a
        have hdiv : u / a ≤ v / a := Nat.div_le_div_right huv
        rw [Nat.mul_sub_left_distrib]
        omega
      have hb_dvd : b ∣ v - u := by
        refine ⟨v / b - u / b, ?_⟩
        have h1 := Nat.div_add_mod u b
        have h2 := Nat.div_add_mod v b
        have hdiv : u / b ≤ v / b := Nat.div_le_div_right huv
        rw [Nat.mul_sub_left_distrib]
        omega
      have hab_dvd : a * b ∣ v - u := hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
      have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hab_dvd (by omega)
      omega
    rcases le_total x y with hle | hle
    · exact hdvd_diff hle hyr hxa hxb
    · exact (hdvd_diff hle hxr hxa.symm hxb.symm).symm

private lemma dvd_pow_sub_one_of_modEq {m x d : ℕ} (hm : 1 < m) (h : x ^ d ≡ 1 [MOD m]) :
    1 ≤ x ^ d ∧ m ∣ x ^ d - 1 := by
  change x ^ d % m = 1 % m at h
  rw [Nat.mod_eq_of_lt hm] at h
  have h1 : 1 ≤ x ^ d := by
    by_contra h0
    have hz : x ^ d = 0 := by omega
    rw [hz, Nat.zero_mod] at h
    omega
  refine ⟨h1, ?_⟩
  refine ⟨x ^ d / m, ?_⟩
  have hd := Nat.div_add_mod (x ^ d) m
  omega

private lemma card_sol2_two_pow (e : ℕ) (he : 1 ≤ e) :
    (sol2 (2 ^ e)).card ≤ if e = 1 then 1 else if e = 2 then 2 else 4 := by
  by_cases he1 : e = 1
  · subst he1; decide
  by_cases he2 : e = 2
  · subst he2; decide
  simp only [he1, he2, ↓reduceIte]
  have he3 : 3 ≤ e := by omega
  let m : ℕ := 2 ^ (e - 1)
  have hm4 : 4 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [m] using this
  have h2m : 2 ^ e = 2 * m := by
    rw [show e = (e - 1) + 1 by omega, pow_succ']
  have hsub : sol2 (2 ^ e) ⊆ ({1, m - 1, m + 1, 2 * m - 1} : Finset ℕ) := by
    intro x hx
    obtain ⟨hxr, hmod⟩ := Finset.mem_filter.mp hx
    have hxl : x < 2 * m := by
      rw [Finset.mem_range, h2m] at hxr
      exact hxr
    obtain ⟨hsq1, hdvd⟩ := dvd_pow_sub_one_of_modEq (by omega : 1 < 2 ^ e) hmod
    have hx1 : 1 ≤ x := by
      by_contra h0
      have hz : x = 0 := by omega
      subst hz
      simp at hsq1
    have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by
      have : (x - 1) * (x + 1) + 1 = x ^ 2 := by
        zify [hx1]
        ring
      omega
    rw [hfac, h2m] at hdvd
    have hxodd : x % 2 = 1 := by
      by_contra hne
      have hev : x % 2 = 0 := by omega
      have h2dvd : 2 ∣ (x - 1) * (x + 1) := dvd_trans (dvd_mul_right 2 m) hdvd
      have hrem : ((x - 1) * (x + 1)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
      have h1 : (x - 1) % 2 = 1 := by omega
      have h2 : (x + 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, h1, h2] at hrem
      omega
    let t : ℕ := x / 2
    have hxt : x = 2 * t + 1 := by omega
    have h4fac : (x - 1) * (x + 1) = 4 * (t * (t + 1)) := by
      rw [hxt]
      have : 2 * t + 1 - 1 = 2 * t := by omega
      rw [this]
      ring
    let m2 : ℕ := 2 ^ (e - 2)
    have hm_eq : m = 2 * m2 := by
      dsimp only [m, m2]
      rw [show e - 1 = (e - 2) + 1 by omega, pow_succ']
    have h2m_eq : 2 * m = 4 * m2 := by omega
    rw [h4fac, h2m_eq] at hdvd
    have hm2_dvd : m2 ∣ t * (t + 1) := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 4) hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases ht : t % 2 = 0
    · have hcop : Nat.Coprime m2 (t + 1) := by
        have h2nd : ¬ 2 ∣ t + 1 := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).pow_left (e - 2)
      have htdvd : m2 ∣ t := hcop.dvd_of_dvd_mul_right hm2_dvd
      obtain ⟨q, hq⟩ := htdvd
      have hxm : x - 1 = m * q := by omega
      have hqlt : q < 2 := by nlinarith
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · have hcop : Nat.Coprime m2 t := by
        have h2nd : ¬ 2 ∣ t := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).pow_left (e - 2)
      have htdvd : m2 ∣ t + 1 := hcop.dvd_of_dvd_mul_left hm2_dvd
      obtain ⟨q, hq⟩ := htdvd
      have hxm : x + 1 = m * q := by omega
      have hqpos : 1 ≤ q := by nlinarith
      have hqle : q ≤ 2 := by nlinarith
      rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  refine (Finset.card_le_card hsub).trans ?_
  calc ({1, m - 1, m + 1, 2 * m - 1} : Finset ℕ).card
      ≤ ({m - 1, m + 1, 2 * m - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({m + 1, 2 * m - 1} : Finset ℕ).card + 1 + 1 := by
        have := Finset.card_insert_le (m - 1) ({m + 1, 2 * m - 1} : Finset ℕ); omega
    _ ≤ ({2 * m - 1} : Finset ℕ).card + 1 + 1 + 1 := by
        have := Finset.card_insert_le (m + 1) ({2 * m - 1} : Finset ℕ); omega
    _ = 4 := by simp

private lemma card_sol2_odd_prime_pow {q e : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (he : 1 ≤ e) :
    (sol2 (q ^ e)).card ≤ 2 := by
  have hqe1 : 1 < q ^ e := Nat.one_lt_pow (by omega) (by omega)
  have hsub : sol2 (q ^ e) ⊆ ({1, q ^ e - 1} : Finset ℕ) := by
    intro x hx
    obtain ⟨hxr, hmod⟩ := Finset.mem_filter.mp hx
    have hxl : x < q ^ e := Finset.mem_range.mp hxr
    obtain ⟨hsq1, hdvd⟩ := dvd_pow_sub_one_of_modEq hqe1 hmod
    have hx1 : 1 ≤ x := by
      by_contra h0
      have hz : x = 0 := by omega
      subst hz
      simp at hsq1
    have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by
      have : (x - 1) * (x + 1) + 1 = x ^ 2 := by
        zify [hx1]
        ring
      omega
    rw [hfac] at hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hqd : q ∣ x - 1
    · have hnd : ¬ q ∣ x + 1 := by
        intro h2
        have hdiff : q ∣ (x + 1) - (x - 1) := Nat.dvd_sub h2 hqd
        have heq2 : (x + 1) - (x - 1) = 2 := by omega
        rw [heq2] at hdiff
        have := Nat.le_of_dvd (by omega) hdiff
        omega
      have hcop : Nat.Coprime (q ^ e) (x + 1) :=
        (hq.coprime_iff_not_dvd.mpr hnd).pow_left e
      have h1dvd : q ^ e ∣ x - 1 := hcop.dvd_of_dvd_mul_right hdvd
      have hz : x - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h1dvd (by omega)
      exact Or.inl (by omega)
    · have hcop : Nat.Coprime (q ^ e) (x - 1) :=
        (hq.coprime_iff_not_dvd.mpr hqd).pow_left e
      have h2dvd : q ^ e ∣ x + 1 := hcop.dvd_of_dvd_mul_left hdvd
      obtain ⟨k, hk⟩ := h2dvd
      have hk1 : k = 1 := by nlinarith
      exact Or.inr (by omega)
  refine (Finset.card_le_card hsub).trans ?_
  exact (Finset.card_insert_le _ _).trans (by simp)

private lemma card_sol3_two_pow (e : ℕ) (he : 1 ≤ e) :
    (sol3 (2 ^ e)).card ≤ 1 := by
  have h2e1 : 1 < 2 ^ e := Nat.one_lt_pow (by omega) (by omega)
  have hsub : sol3 (2 ^ e) ⊆ ({1} : Finset ℕ) := by
    intro x hx
    obtain ⟨hxr, hmod⟩ := Finset.mem_filter.mp hx
    have hxl : x < 2 ^ e := Finset.mem_range.mp hxr
    obtain ⟨hcu1, hdvd⟩ := dvd_pow_sub_one_of_modEq h2e1 hmod
    have hx1 : 1 ≤ x := by
      by_contra h0
      have hz : x = 0 := by omega
      subst hz
      simp at hcu1
    have hfac : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by
      have : (x - 1) * (x ^ 2 + x + 1) + 1 = x ^ 3 := by
        zify [hx1]
        ring
      omega
    rw [hfac] at hdvd
    have hodd : ¬ 2 ∣ x ^ 2 + x + 1 := by
      intro h2
      have hrem : (x ^ 2 + x + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      have hsq : x ^ 2 + x + 1 = x * (x + 1) + 1 := by ring
      rw [hsq] at hrem
      have hpar : (x * (x + 1)) % 2 = 0 := by
        rw [Nat.mul_mod]
        rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h0 | h1 <;> simp [h0, h1]
      omega
    have hcop : Nat.Coprime (2 ^ e) (x ^ 2 + x + 1) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left e
    have h1dvd : 2 ^ e ∣ x - 1 := hcop.dvd_of_dvd_mul_right hdvd
    have hz : x - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h1dvd (by omega)
    simp only [Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma card_sol3_three_pow (e : ℕ) (he : 1 ≤ e) :
    (sol3 (3 ^ e)).card ≤ if e = 1 then 1 else 3 := by
  by_cases he1 : e = 1
  · subst he1; decide
  simp only [he1, ↓reduceIte]
  have he2 : 2 ≤ e := by omega
  let m : ℕ := 3 ^ (e - 1)
  have hm3 : 3 ≤ m := by
    have : 3 ^ 1 ≤ 3 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [m] using this
  have h3m : 3 ^ e = 3 * m := by
    rw [show e = (e - 1) + 1 by omega, pow_succ']
  have hsub : sol3 (3 ^ e) ⊆ ({1, m + 1, 2 * m + 1} : Finset ℕ) := by
    intro x hx
    obtain ⟨hxr, hmod⟩ := Finset.mem_filter.mp hx
    have hxl : x < 3 * m := by
      rw [Finset.mem_range, h3m] at hxr
      exact hxr
    obtain ⟨hcu1, hdvd⟩ := dvd_pow_sub_one_of_modEq (by omega : 1 < 3 ^ e) hmod
    have hx1 : 1 ≤ x := by
      by_contra h0
      have hz : x = 0 := by omega
      subst hz
      simp at hcu1
    have hxmod3 : x % 3 = 1 := by
      have h3dvd : 3 ∣ x ^ 3 - 1 := dvd_trans (by rw [h3m]; exact dvd_mul_right 3 m) hdvd
      have h3m' : (x ^ 3) % 3 = 1 := by
        have := Nat.mod_eq_zero_of_dvd h3dvd
        omega
      have hcu : (x ^ 3) % 3 = ((x % 3) * (x % 3) * (x % 3)) % 3 := by
        rw [show x ^ 3 = x * x * x by ring, Nat.mul_mod, Nat.mul_mod x x 3]
        simp [Nat.mod_mod]
      rw [hcu] at h3m'
      rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h0 | h1 | h2
      · rw [h0] at h3m'; omega
      · exact h1
      · rw [h2] at h3m'; omega
    let t : ℕ := x / 3
    have hxt : x = 3 * t + 1 := by omega
    have hfac : x ^ 3 - 1 = 3 * ((x - 1) * (3 * t ^ 2 + 3 * t + 1)) := by
      have : 3 * ((x - 1) * (3 * t ^ 2 + 3 * t + 1)) + 1 = x ^ 3 := by
        have hx1' : x - 1 = 3 * t := by omega
        rw [hx1', hxt]
        ring
      omega
    rw [hfac, h3m] at hdvd
    have hmdvd : m ∣ (x - 1) * (3 * t ^ 2 + 3 * t + 1) :=
      Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 3) hdvd
    have h3nd : ¬ 3 ∣ 3 * t ^ 2 + 3 * t + 1 := by
      intro h3
      have hrem := Nat.mod_eq_zero_of_dvd h3
      have : (3 * t ^ 2 + 3 * t + 1) % 3 = 1 := by
        rw [show 3 * t ^ 2 + 3 * t + 1 = 3 * (t ^ 2 + t) + 1 by ring]
        omega
      omega
    have hcop : Nat.Coprime m (3 * t ^ 2 + 3 * t + 1) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3nd).pow_left (e - 1)
    have h1dvd : m ∣ x - 1 := hcop.dvd_of_dvd_mul_right hmdvd
    obtain ⟨q, hq⟩ := h1dvd
    have hqlt : q < 3 := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  refine (Finset.card_le_card hsub).trans ?_
  calc ({1, m + 1, 2 * m + 1} : Finset ℕ).card
      ≤ ({m + 1, 2 * m + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({2 * m + 1} : Finset ℕ).card + 1 + 1 := by
        have := Finset.card_insert_le (m + 1) ({2 * m + 1} : Finset ℕ); omega
    _ = 3 := by simp

private lemma card_sol3_prime_pow_ge5 {q e : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (he : 1 ≤ e) :
    (sol3 (q ^ e)).card ≤ if q % 3 = 1 then 3 else 1 := by
  have hqe1 : 1 < q ^ e := Nat.one_lt_pow (by omega) (by omega)
  have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by
    by_cases h3 : 3 ∣ q
    · rcases hq.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
    · have : q % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      omega
  have hnot_both : ∀ x : ℕ, 1 ≤ x → ¬ (q ∣ x - 1 ∧ q ∣ x ^ 2 + x + 1) := by
    intro x hx1 ⟨h1, h2⟩
    have hid : x ^ 2 + x + 1 = (x - 1) * (x + 2) + 3 := by
      zify [hx1]; ring
    have hprod : q ∣ (x - 1) * (x + 2) := dvd_mul_of_dvd_left h1 (x + 2)
    have h3 : q ∣ 3 := by
      have hsub := Nat.dvd_sub h2 hprod
      have heq3 : (x ^ 2 + x + 1) - (x - 1) * (x + 2) = 3 := by omega
      rwa [heq3] at hsub
    have := Nat.le_of_dvd (by omega) h3
    omega
  by_cases hq1 : q % 3 = 1
  · simp only [hq1, ↓reduceIte]
    let S : Finset ℕ := (Finset.range (q ^ e)).filter (fun x => q ^ e ∣ x ^ 2 + x + 1)
    have hsub : sol3 (q ^ e) ⊆ insert 1 S := by
      intro x hx
      obtain ⟨hxr, hmod⟩ := Finset.mem_filter.mp hx
      have hxl : x < q ^ e := Finset.mem_range.mp hxr
      obtain ⟨hcu1, hdvd⟩ := dvd_pow_sub_one_of_modEq hqe1 hmod
      have hx1 : 1 ≤ x := by
        by_contra h0
        have hz : x = 0 := by omega
        subst hz
        simp at hcu1
      have hfac : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by
        have : (x - 1) * (x ^ 2 + x + 1) + 1 = x ^ 3 := by
          zify [hx1]; ring
        omega
      rw [hfac] at hdvd
      rw [Finset.mem_insert]
      by_cases hqd : q ∣ x - 1
      · have hnd : ¬ q ∣ x ^ 2 + x + 1 := fun h2 => hnot_both x hx1 ⟨hqd, h2⟩
        have hcop : Nat.Coprime (q ^ e) (x ^ 2 + x + 1) :=
          (hq.coprime_iff_not_dvd.mpr hnd).pow_left e
        have h1dvd : q ^ e ∣ x - 1 := hcop.dvd_of_dvd_mul_right hdvd
        have hz : x - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h1dvd (by omega)
        exact Or.inl (by omega)
      · have hcop : Nat.Coprime (q ^ e) (x - 1) :=
          (hq.coprime_iff_not_dvd.mpr hqd).pow_left e
        have h2dvd : q ^ e ∣ x ^ 2 + x + 1 := hcop.dvd_of_dvd_mul_left hdvd
        exact Or.inr (Finset.mem_filter.mpr ⟨hxr, h2dvd⟩)
    have hS : S.card ≤ 2 := by
      by_cases hSe : S.Nonempty
      · obtain ⟨a, ha⟩ := hSe
        obtain ⟨har, ha_dvd⟩ := Finset.mem_filter.mp ha
        have hal : a < q ^ e := Finset.mem_range.mp har
        have hSsub : S ⊆ ({a, q ^ e - 1 - a} : Finset ℕ) := by
          intro b hb
          obtain ⟨hbr, hb_dvd⟩ := Finset.mem_filter.mp hb
          have hbl : b < q ^ e := Finset.mem_range.mp hbr
          have hpair : ∀ {u v : ℕ}, u ≤ v → v < q ^ e →
              q ^ e ∣ u ^ 2 + u + 1 → q ^ e ∣ v ^ 2 + v + 1 →
              u = v ∨ u + v + 1 = q ^ e := by
            intro u v huv hv hu_dvd hv_dvd
            have hdiff : q ^ e ∣ (v - u) * (u + v + 1) := by
              have hsub_dvd : q ^ e ∣ (v ^ 2 + v + 1) - (u ^ 2 + u + 1) :=
                Nat.dvd_sub hv_dvd hu_dvd
              have heq : (v ^ 2 + v + 1) - (u ^ 2 + u + 1) = (v - u) * (u + v + 1) := by
                have hle_sq : u ^ 2 + u + 1 ≤ v ^ 2 + v + 1 := by nlinarith
                zify [hle_sq, huv]
                ring
              rwa [heq] at hsub_dvd
            by_cases hqu : q ∣ v - u
            · have hnd : ¬ q ∣ u + v + 1 := by
                intro hsum
                have h2v1 : q ∣ 2 * v + 1 := by
                  have hadd := Nat.dvd_add hsum hqu
                  have heq : (u + v + 1) + (v - u) = 2 * v + 1 := by omega
                  rwa [heq] at hadd
                have hsq : q ∣ (2 * v + 1) ^ 2 := dvd_mul_of_dvd_left h2v1 (2 * v + 1)
                have h4v : q ∣ 4 * (v ^ 2 + v + 1) :=
                  dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self q (by omega)) hv_dvd) 4
                have h3 : q ∣ 3 := by
                  have hd := Nat.dvd_sub h4v hsq
                  have heq : 4 * (v ^ 2 + v + 1) - (2 * v + 1) ^ 2 = 3 := by
                    have : (2 * v + 1) ^ 2 + 3 = 4 * (v ^ 2 + v + 1) := by ring
                    omega
                  rwa [heq] at hd
                have := Nat.le_of_dvd (by omega) h3
                omega
              have hcop : Nat.Coprime (q ^ e) (u + v + 1) :=
                (hq.coprime_iff_not_dvd.mpr hnd).pow_left e
              have hd : q ^ e ∣ v - u := hcop.dvd_of_dvd_mul_right hdiff
              have hz : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
              exact Or.inl (by omega)
            · have hcop : Nat.Coprime (q ^ e) (v - u) :=
                (hq.coprime_iff_not_dvd.mpr hqu).pow_left e
              have hd : q ^ e ∣ u + v + 1 := hcop.dvd_of_dvd_mul_left hdiff
              obtain ⟨k, hk⟩ := hd
              have hk1 : k = 1 := by nlinarith
              exact Or.inr (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases le_total a b with hab | hba
          · rcases hpair hab hbl ha_dvd hb_dvd with h | h
            · exact Or.inl h.symm
            · exact Or.inr (by omega)
          · rcases hpair hba hal hb_dvd ha_dvd with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
        exact (Finset.card_le_card hSsub).trans ((Finset.card_insert_le _ _).trans (by simp))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSe]
        simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  · simp only [hq1, ↓reduceIte]
    have hq2 : q % 3 = 2 := by omega
    have hsub : sol3 (q ^ e) ⊆ ({1} : Finset ℕ) := by
      intro x hx
      obtain ⟨hxr, hmod⟩ := Finset.mem_filter.mp hx
      have hxl : x < q ^ e := Finset.mem_range.mp hxr
      obtain ⟨hcu1, hdvd⟩ := dvd_pow_sub_one_of_modEq hqe1 hmod
      have hx1 : 1 ≤ x := by
        by_contra h0
        have hz : x = 0 := by omega
        subst hz
        simp at hcu1
      have hmodq : x ^ 3 ≡ 1 [MOD q] := hmod.of_dvd (dvd_pow_self q (by omega))
      have hqnd_x : ¬ q ∣ x := by
        intro hqx
        have hqx3 : q ∣ x ^ 3 := dvd_pow hqx (by omega)
        change x ^ 3 % q = 1 % q at hmodq
        rw [Nat.mod_eq_zero_of_dvd hqx3, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmodq
        omega
      have hcop_xq : Nat.Coprime x q := (hq.coprime_iff_not_dvd.mpr hqnd_x).symm
      have hflt : x ^ (q - 1) ≡ 1 [MOD q] := Nat.ModEq.pow_card_sub_one_eq_one hq hcop_xq
      have hq_exp : q - 1 = 3 * ((q - 2) / 3) + 1 := by omega
      have hx_modq : x ≡ 1 [MOD q] := by
        have h1 : x ^ (q - 1) = (x ^ 3) ^ ((q - 2) / 3) * x := by
          rw [hq_exp, pow_succ, pow_mul]
        have h2 : (x ^ 3) ^ ((q - 2) / 3) * x ≡ 1 ^ ((q - 2) / 3) * x [MOD q] :=
          (hmodq.pow ((q - 2) / 3)).mul_right x
        rw [one_pow, one_mul] at h2
        rw [h1] at hflt
        exact h2.symm.trans hflt
      have hq_x1 : q ∣ x - 1 := by
        change x % q = 1 % q at hx_modq
        rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hx_modq
        refine ⟨x / q, ?_⟩
        have := Nat.div_add_mod x q
        omega
      have hnd : ¬ q ∣ x ^ 2 + x + 1 := fun h2 => hnot_both x hx1 ⟨hq_x1, h2⟩
      have hfac : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by
        have : (x - 1) * (x ^ 2 + x + 1) + 1 = x ^ 3 := by
          zify [hx1]; ring
        omega
      rw [hfac] at hdvd
      have hcop : Nat.Coprime (q ^ e) (x ^ 2 + x + 1) :=
        (hq.coprime_iff_not_dvd.mpr hnd).pow_left e
      have h1dvd : q ^ e ∣ x - 1 := hcop.dvd_of_dvd_mul_right hdvd
      have hz : x - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h1dvd (by omega)
      simp only [Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (by simp)

/-! ### Part 3: Core stratum multiplicative cube bounds & Minkowski in `ℕ` -/

private lemma extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ e r : ℕ, n = p ^ e * r ∧ 0 < r ∧ ¬ p ∣ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hpd : p ∣ n
    · obtain ⟨m, hm⟩ := hpd
      have hmpos : 0 < m := by nlinarith [hp.two_le]
      have hmlt : m < n := by nlinarith [hp.two_le]
      obtain ⟨e, r, hmr, hrpos, hrnd⟩ := ih m hmlt hmpos
      refine ⟨e + 1, r, ?_, hrpos, hrnd⟩
      rw [hm, hmr, pow_succ']
      ring
    · exact ⟨0, n, by simp, hn, hpd⟩

private lemma sol2_cube_le_of_no_small :
    ∀ m : ℕ, 0 < m → ¬ 2 ∣ m → ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → (sol2 m).card ^ 3 ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm h2 h3 h5 h7
    by_cases hm1 : m = 1
    · subst hm1; decide
    have hq_prime : m.minFac.Prime := Nat.minFac_prime hm1
    have hq_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hq11 : 11 ≤ m.minFac :=
      prime_ge11_of_not_2357 hq_prime (fun h => h2 (h ▸ hq_dvd)) (fun h => h3 (h ▸ hq_dvd))
        (fun h => h5 (h ▸ hq_dvd)) (fun h => h7 (h ▸ hq_dvd))
    obtain ⟨e, r, hmr, hrpos, hrnd⟩ := extract_prime_pow hq_prime m hm
    have he1 : 1 ≤ e := by
      by_contra he0
      have hz : e = 0 := by omega
      rw [hz, pow_zero, one_mul] at hmr
      exact hrnd (hmr ▸ hq_dvd)
    have hcop : Nat.Coprime (m.minFac ^ e) r :=
      (hq_prime.coprime_iff_not_dvd.mpr hrnd).pow_left e
    have hmul : (sol2 m).card ≤ (sol2 (m.minFac ^ e)).card * (sol2 r).card := by
      rw [hmr]
      exact card_sol_mul_le hcop
    have hqe2 : (sol2 (m.minFac ^ e)).card ≤ 2 :=
      card_sol2_odd_prime_pow hq_prime (by omega) he1
    have hqe_cube : (sol2 (m.minFac ^ e)).card ^ 3 ≤ m.minFac ^ e := by
      have h8 : (sol2 (m.minFac ^ e)).card ^ 3 ≤ 8 := by
        calc (sol2 (m.minFac ^ e)).card ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hqe2 3
          _ = 8 := by norm_num
      have hle_pow : m.minFac ≤ m.minFac ^ e := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < m.minFac) he1
      omega
    have hr_dvd_m : r ∣ m := ⟨m.minFac ^ e, by rw [hmr, mul_comm]⟩
    have hr_lt : r < m := by
      have hgt1 : 1 < m.minFac ^ e := Nat.one_lt_pow (by omega) (by omega)
      nlinarith
    have hih : (sol2 r).card ^ 3 ≤ r :=
      ih r hr_lt hrpos (fun h => h2 (h.trans hr_dvd_m)) (fun h => h3 (h.trans hr_dvd_m))
        (fun h => h5 (h.trans hr_dvd_m)) (fun h => h7 (h.trans hr_dvd_m))
    calc (sol2 m).card ^ 3
        ≤ ((sol2 (m.minFac ^ e)).card * (sol2 r).card) ^ 3 := Nat.pow_le_pow_left hmul 3
      _ = (sol2 (m.minFac ^ e)).card ^ 3 * (sol2 r).card ^ 3 := by ring
      _ ≤ m.minFac ^ e * r := Nat.mul_le_mul hqe_cube hih
      _ = m := hmr.symm

private lemma sol3_cube_le_of_no_small :
    ∀ m : ℕ, 0 < m → ¬ 3 ∣ m → ¬ 7 ∣ m → ¬ 13 ∣ m → ¬ 19 ∣ m → (sol3 m).card ^ 3 ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm h3 h7 h13 h19
    by_cases hm1 : m = 1
    · subst hm1; decide
    have hq_prime : m.minFac.Prime := Nat.minFac_prime hm1
    have hq_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    obtain ⟨e, r, hmr, hrpos, hrnd⟩ := extract_prime_pow hq_prime m hm
    have he1 : 1 ≤ e := by
      by_contra he0
      have hz : e = 0 := by omega
      rw [hz, pow_zero, one_mul] at hmr
      exact hrnd (hmr ▸ hq_dvd)
    have hcop : Nat.Coprime (m.minFac ^ e) r :=
      (hq_prime.coprime_iff_not_dvd.mpr hrnd).pow_left e
    have hmul : (sol3 m).card ≤ (sol3 (m.minFac ^ e)).card * (sol3 r).card := by
      rw [hmr]
      exact card_sol_mul_le hcop
    have hqe_cube : (sol3 (m.minFac ^ e)).card ^ 3 ≤ m.minFac ^ e := by
      have hle_pow : m.minFac ≤ m.minFac ^ e := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < m.minFac) he1
      by_cases hq2 : m.minFac = 2
      · rw [hq2]
        have h1 := card_sol3_two_pow e he1
        have h2p : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
        calc (sol3 (2 ^ e)).card ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left h1 3
          _ ≤ 2 ^ e := by omega
      · have hne3 : m.minFac ≠ 3 := fun h => h3 (h ▸ hq_dvd)
        have hq5 : 5 ≤ m.minFac := prime_ge5_of_ne23 hq_prime hq2 hne3
        have hbd := card_sol3_prime_pow_ge5 hq_prime hq5 he1
        by_cases hqmod : m.minFac % 3 = 1
        · simp only [hqmod, ↓reduceIte] at hbd
          have hq31 : 31 ≤ m.minFac :=
            prime_ge31_of_mod3_eq1 hq_prime hqmod (fun h => h7 (h ▸ hq_dvd))
              (fun h => h13 (h ▸ hq_dvd)) (fun h => h19 (h ▸ hq_dvd))
          have h27 : (sol3 (m.minFac ^ e)).card ^ 3 ≤ 27 := by
            calc (sol3 (m.minFac ^ e)).card ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left hbd 3
              _ = 27 := by norm_num
          omega
        · simp only [hqmod, ↓reduceIte] at hbd
          have h1 : (sol3 (m.minFac ^ e)).card ^ 3 ≤ 1 := by
            calc (sol3 (m.minFac ^ e)).card ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left hbd 3
              _ = 1 := by norm_num
          omega
    have hr_dvd_m : r ∣ m := ⟨m.minFac ^ e, by rw [hmr, mul_comm]⟩
    have hr_lt : r < m := by
      have hgt1 : 1 < m.minFac ^ e := Nat.one_lt_pow (by omega) hq_prime.one_lt
      nlinarith
    have hih : (sol3 r).card ^ 3 ≤ r :=
      ih r hr_lt hrpos (fun h => h3 (h.trans hr_dvd_m)) (fun h => h7 (h.trans hr_dvd_m))
        (fun h => h13 (h.trans hr_dvd_m)) (fun h => h19 (h.trans hr_dvd_m))
    calc (sol3 m).card ^ 3
        ≤ ((sol3 (m.minFac ^ e)).card * (sol3 r).card) ^ 3 := Nat.pow_le_pow_left hmul 3
      _ = (sol3 (m.minFac ^ e)).card ^ 3 * (sol3 r).card ^ 3 := by ring
      _ ≤ m.minFac ^ e * r := Nat.mul_le_mul hqe_cube hih
      _ = m := hmr.symm

private lemma le_of_cube_le_cube {x y : ℕ} (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  by_contra hgt
  have hlt : y < x := by omega
  have hsq : y * y < x * x := Nat.mul_lt_mul'' hlt hlt
  have hcu : y * y * y < x * x * x := Nat.mul_lt_mul'' hsq hlt
  have hx : x ^ 3 = x * x * x := by ring
  have hy : y ^ 3 = y * y * y := by ring
  omega

private lemma minkowski_cube {a b A B C : ℕ} (ha : a ^ 3 ≤ A ^ 3 * C) (hb : b ^ 3 ≤ B ^ 3 * C) :
    (a + b) ^ 3 ≤ (A + B) ^ 3 * C := by
  have h1 : (a ^ 2 * b) ^ 3 ≤ (A ^ 2 * B * C) ^ 3 := by
    calc (a ^ 2 * b) ^ 3 = (a ^ 3) ^ 2 * b ^ 3 := by ring
      _ ≤ (A ^ 3 * C) ^ 2 * (B ^ 3 * C) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb
      _ = (A ^ 2 * B * C) ^ 3 := by ring
  have h2 : (a * b ^ 2) ^ 3 ≤ (A * B ^ 2 * C) ^ 3 := by
    calc (a * b ^ 2) ^ 3 = a ^ 3 * (b ^ 3) ^ 2 := by ring
      _ ≤ (A ^ 3 * C) * (B ^ 3 * C) ^ 2 :=
          Nat.mul_le_mul ha (Nat.pow_le_pow_left hb 2)
      _ = (A * B ^ 2 * C) ^ 3 := by ring
  have hab1 : a ^ 2 * b ≤ A ^ 2 * B * C := le_of_cube_le_cube h1
  have hab2 : a * b ^ 2 ≤ A * B ^ 2 * C := le_of_cube_le_cube h2
  have hl : (a + b) ^ 3 = a ^ 3 + 3 * (a ^ 2 * b) + 3 * (a * b ^ 2) + b ^ 3 := by ring
  have hr : (A + B) ^ 3 * C = A ^ 3 * C + 3 * (A ^ 2 * B * C) + 3 * (A * B ^ 2 * C) + B ^ 3 * C := by
    ring
  omega

private lemma main_card_le_of_sol_sum {n : ℕ} (hn : 1 < n)
    (hsum : (sol2 n).card + (sol3 n).card ≤ n.sqrt - n.sqrt / 3) :
    ((Finset.Ico 2 n).filter (fun p => p.Prime ∧
      (p ^ 4 < n ^ 2 ∨ p ^ 2 ≡ 1 [MOD n] ∨ (p ^ 3 < n ^ 2 ∧ p ^ 3 ≡ 1 [MOD n])))).card ≤
      n.sqrt := by
  let A : Finset ℕ := (Finset.Icc 2 n.sqrt).filter Nat.Prime
  let B : Finset ℕ := (sol2 n).erase 1
  let C : Finset ℕ := (sol3 n).erase 1
  have hsub : (Finset.Ico 2 n).filter (fun p => p.Prime ∧
      (p ^ 4 < n ^ 2 ∨ p ^ 2 ≡ 1 [MOD n] ∨ (p ^ 3 < n ^ 2 ∧ p ^ 3 ≡ 1 [MOD n]))) ⊆
      (A ∪ B) ∪ C := by
    intro p hp
    obtain ⟨hpI, hpP, hp4 | hp2 | ⟨_, hp3⟩⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2l, hpn⟩ := Finset.mem_Ico.mp hpI
    · have hps : p ≤ n.sqrt := by
        apply Nat.le_sqrt'.mpr
        by_contra hgt
        have hlt : n < p ^ 2 := by omega
        have := Nat.mul_lt_mul'' hlt hlt
        nlinarith
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2l, hps⟩, hpP⟩))
    · have hmem : p ∈ B :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hp2⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    · have hmem : p ∈ C :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hp3⟩⟩
      exact Finset.mem_union_right _ hmem
  have h1_sol2 : 1 ∈ sol2 n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by simp [Nat.ModEq]⟩
  have h1_sol3 : 1 ∈ sol3 n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by simp [Nat.ModEq]⟩
  have hpos2 : 1 ≤ (sol2 n).card := Finset.card_pos.mpr ⟨1, h1_sol2⟩
  have hpos3 : 1 ≤ (sol3 n).card := Finset.card_pos.mpr ⟨1, h1_sol3⟩
  have hB : B.card = (sol2 n).card - 1 := Finset.card_erase_of_mem h1_sol2
  have hC : C.card = (sol3 n).card - 1 := Finset.card_erase_of_mem h1_sol3
  have hA : A.card ≤ n.sqrt / 3 + 2 := card_primes_Icc_le n.sqrt
  have hu1 := Finset.card_union_le (A ∪ B) C
  have hu2 := Finset.card_union_le A B
  have hle := Finset.card_le_card hsub
  omega

/-! ### Part 4: Computable peeling & pseudo-primality checkers (`decide +kernel`) -/

private def f2Core (v2 v3 v5 v7 v13 v19 : Nat) : Nat :=
  (if v2 ≤ 1 then 1 else if v2 = 2 then 2 else 4) *
  (if v3 = 0 then 1 else 2) *
  (if v5 = 0 then 1 else 2) *
  (if v7 = 0 then 1 else 2) *
  (if v13 = 0 then 1 else 2) *
  (if v19 = 0 then 1 else 2)

private def f3Core (v3 v7 v13 v19 : Nat) : Nat :=
  (if v3 ≤ 1 then 1 else 3) *
  (if v7 = 0 then 1 else 3) *
  (if v13 = 0 then 1 else 3) *
  (if v19 = 0 then 1 else 3)

private def peelPow (p : Nat) : Nat → Nat → Nat × Nat
  | 0, m => (0, m)
  | fuel + 1, m =>
    if m % p = 0 then
      let res := peelPow p fuel (m / p)
      (res.1 + 1, res.2)
    else (0, m)

private lemma peelPow_spec {p : Nat} (hp : 2 ≤ p) :
    ∀ (fuel m : Nat), 0 < m → m < 2 ^ fuel →
      let res := peelPow p fuel m
      m = p ^ res.1 * res.2 ∧ 0 < res.2 ∧ res.2 ≤ m ∧ ¬ p ∣ res.2
  | 0, m, hm, hlt => by simp at hlt; omega
  | fuel + 1, m, hm, hlt => by
    unfold peelPow
    by_cases hdiv : m % p = 0
    · simp only [hdiv, ↓reduceIte]
      have hmp : p * (m / p) = m := by
        have := Nat.div_add_mod m p
        omega
      have hm_pos : 0 < m / p := by nlinarith
      have hm_lt : m / p < 2 ^ fuel := by
        have h2pow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        nlinarith
      have ih := peelPow_spec hp fuel (m / p) hm_pos hm_lt
      dsimp only at ih ⊢
      refine ⟨?_, ih.2.1, by nlinarith [ih.2.2.1], ih.2.2.2⟩
      rw [pow_succ', mul_assoc, ← ih.1, hmp]
    · simp only [hdiv, ↓reduceIte]
      exact ⟨by simp, hm, le_rfl, fun h => hdiv (Nat.mod_eq_zero_of_dvd h)⟩

private def f2_pp (p e : Nat) : Nat :=
  if e = 0 then 1
  else if p = 2 then (if e = 1 then 1 else if e = 2 then 2 else 4)
  else 2

private def f3_pp (p e : Nat) : Nat :=
  if e = 0 then 1
  else if p = 2 then 1
  else if p = 3 then (if e = 1 then 1 else 3)
  else if p % 3 = 1 then 3
  else 1

private lemma peel_step_bound {p m : Nat} (hp : p.Prime) (hm : 0 < m) (hmlt : m < 65536) :
    let res := peelPow p 16 m
    (sol2 m).card ≤ f2_pp p res.1 * (sol2 res.2).card ∧
    (sol3 m).card ≤ f3_pp p res.1 * (sol3 res.2).card ∧
    0 < res.2 ∧ res.2 < 65536 ∧ ¬ p ∣ res.2 ∧ (∀ q, ¬ q ∣ m → ¬ q ∣ res.2) := by
  have hspec := peelPow_spec hp.two_le 16 m hm (by omega : m < 2 ^ 16)
  dsimp only at hspec ⊢
  set e := (peelPow p 16 m).1
  set r := (peelPow p 16 m).2
  have hmr : m = p ^ e * r := hspec.1
  have hrpos : 0 < r := hspec.2.1
  have hrle : r ≤ m := hspec.2.2.1
  have hrnd : ¬ p ∣ r := hspec.2.2.2
  have hcop : Nat.Coprime (p ^ e) r := (hp.coprime_iff_not_dvd.mpr hrnd).pow_left e
  have h2mul : (sol2 m).card ≤ (sol2 (p ^ e)).card * (sol2 r).card := by
    rw [hmr]; exact card_sol_mul_le hcop
  have h3mul : (sol3 m).card ≤ (sol3 (p ^ e)).card * (sol3 r).card := by
    rw [hmr]; exact card_sol_mul_le hcop
  have hf2 : (sol2 (p ^ e)).card ≤ f2_pp p e := by
    unfold f2_pp
    by_cases he0 : e = 0
    · rw [he0]; simp only [pow_zero, ↓reduceIte]; decide
    · simp only [he0, ↓reduceIte]
      by_cases hp2 : p = 2
      · subst hp2; simp only [↓reduceIte]; exact card_sol2_two_pow e (by omega)
      · simp only [hp2, ↓reduceIte]
        exact card_sol2_odd_prime_pow hp (by have := hp.two_le; omega) (by omega)
  have hf3 : (sol3 (p ^ e)).card ≤ f3_pp p e := by
    unfold f3_pp
    by_cases he0 : e = 0
    · rw [he0]; simp only [pow_zero, ↓reduceIte]; decide
    · simp only [he0, ↓reduceIte]
      by_cases hp2 : p = 2
      · subst hp2; simp only [↓reduceIte]; exact card_sol3_two_pow e (by omega)
      · simp only [hp2, ↓reduceIte]
        by_cases hp3 : p = 3
        · subst hp3; simp only [↓reduceIte]; exact card_sol3_three_pow e (by omega)
        · simp only [hp3, ↓reduceIte]
          exact card_sol3_prime_pow_ge5 hp (prime_ge5_of_ne23 hp hp2 hp3) (by omega)
  refine ⟨h2mul.trans (Nat.mul_le_mul_right _ hf2),
    h3mul.trans (Nat.mul_le_mul_right _ hf3), hrpos, by omega, hrnd, ?_⟩
  intro q hqnd hqr
  exact hqnd (hqr.trans ⟨p ^ e, by rw [hmr, mul_comm]⟩)

private def peelAll (n : Nat) : Nat × Nat × Nat :=
  let r2 := peelPow 2 16 n
  let r3 := peelPow 3 16 r2.2
  let r5 := peelPow 5 16 r3.2
  let r7 := peelPow 7 16 r5.2
  let r11 := peelPow 11 16 r7.2
  let r13 := peelPow 13 16 r11.2
  let r17 := peelPow 17 16 r13.2
  let r19 := peelPow 19 16 r17.2
  let r23 := peelPow 23 16 r19.2
  let r29 := peelPow 29 16 r23.2
  let rem := r29.2
  let f2 := f2_pp 2 r2.1 * f2_pp 3 r3.1 * f2_pp 5 r5.1 * f2_pp 7 r7.1 *
    f2_pp 11 r11.1 * f2_pp 13 r13.1 * f2_pp 17 r17.1 * f2_pp 19 r19.1 *
    f2_pp 23 r23.1 * f2_pp 29 r29.1 * (if rem = 1 then 1 else 2)
  let f3 := f3_pp 2 r2.1 * f3_pp 3 r3.1 * f3_pp 5 r5.1 * f3_pp 7 r7.1 *
    f3_pp 11 r11.1 * f3_pp 13 r13.1 * f3_pp 17 r17.1 * f3_pp 19 r19.1 *
    f3_pp 23 r23.1 * f3_pp 29 r29.1 * (if rem = 1 then 1 else if rem % 3 = 1 then 3 else 1)
  (f2, f3, rem)

private lemma prime_of_lt_961_no_le29 {m : Nat} (hm1 : 1 < m) (hmlt : m < 961)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) (h7 : ¬ 7 ∣ m) (h11 : ¬ 11 ∣ m)
    (h13 : ¬ 13 ∣ m) (h17 : ¬ 17 ∣ m) (h19 : ¬ 19 ∣ m) (h23 : ¬ 23 ∣ m) (h29 : ¬ 29 ∣ m) :
    m.Prime := by
  by_contra hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have h31 : 31 ≤ m.minFac :=
    prime_ge31_of_not_le29 hp (fun h => h2 (h ▸ hdvd)) (fun h => h3 (h ▸ hdvd))
      (fun h => h5 (h ▸ hdvd)) (fun h => h7 (h ▸ hdvd)) (fun h => h11 (h ▸ hdvd))
      (fun h => h13 (h ▸ hdvd)) (fun h => h17 (h ▸ hdvd)) (fun h => h19 (h ▸ hdvd))
      (fun h => h23 (h ▸ hdvd)) (fun h => h29 (h ▸ hdvd))
  nlinarith

private lemma peelAll_bound {n : Nat} (hn : 0 < n) (hnlt : n < 65536)
    (hrem_lt : (peelAll n).2.2 < 961) :
    (sol2 n).card ≤ (peelAll n).1 ∧ (sol3 n).card ≤ (peelAll n).2.1 := by
  have s2 := peel_step_bound (by decide : Nat.Prime 2) hn hnlt
  have s3 := peel_step_bound (by decide : Nat.Prime 3) s2.2.2.1 s2.2.2.2.1
  have s5 := peel_step_bound (by decide : Nat.Prime 5) s3.2.2.1 s3.2.2.2.1
  have s7 := peel_step_bound (by decide : Nat.Prime 7) s5.2.2.1 s5.2.2.2.1
  have s11 := peel_step_bound (by decide : Nat.Prime 11) s7.2.2.1 s7.2.2.2.1
  have s13 := peel_step_bound (by decide : Nat.Prime 13) s11.2.2.1 s11.2.2.2.1
  have s17 := peel_step_bound (by decide : Nat.Prime 17) s13.2.2.1 s13.2.2.2.1
  have s19 := peel_step_bound (by decide : Nat.Prime 19) s17.2.2.1 s17.2.2.2.1
  have s23 := peel_step_bound (by decide : Nat.Prime 23) s19.2.2.1 s19.2.2.2.1
  have s29 := peel_step_bound (by decide : Nat.Prime 29) s23.2.2.1 s23.2.2.2.1
  set rem := (peelAll n).2.2
  have hrem_pos : 0 < rem := s29.2.2.1
  have hnd29 : ¬ 29 ∣ rem := s29.2.2.2.2.1
  have hnd23 : ¬ 23 ∣ rem := s29.2.2.2.2.2 23 s23.2.2.2.2.1
  have hnd19 : ¬ 19 ∣ rem := s29.2.2.2.2.2 19 (s23.2.2.2.2.2 19 s19.2.2.2.2.1)
  have hnd17 : ¬ 17 ∣ rem := s29.2.2.2.2.2 17 (s23.2.2.2.2.2 17 (s19.2.2.2.2.2 17 s17.2.2.2.2.1))
  have hnd13 : ¬ 13 ∣ rem := s29.2.2.2.2.2 13 (s23.2.2.2.2.2 13 (s19.2.2.2.2.2 13 (s17.2.2.2.2.2 13 s13.2.2.2.2.1)))
  have hnd11 : ¬ 11 ∣ rem := s29.2.2.2.2.2 11 (s23.2.2.2.2.2 11 (s19.2.2.2.2.2 11 (s17.2.2.2.2.2 11 (s13.2.2.2.2.2 11 s11.2.2.2.2.1))))
  have hnd7 : ¬ 7 ∣ rem := s29.2.2.2.2.2 7 (s23.2.2.2.2.2 7 (s19.2.2.2.2.2 7 (s17.2.2.2.2.2 7 (s13.2.2.2.2.2 7 (s11.2.2.2.2.2 7 s7.2.2.2.2.1)))))
  have hnd5 : ¬ 5 ∣ rem := s29.2.2.2.2.2 5 (s23.2.2.2.2.2 5 (s19.2.2.2.2.2 5 (s17.2.2.2.2.2 5 (s13.2.2.2.2.2 5 (s11.2.2.2.2.2 5 (s7.2.2.2.2.2 5 s5.2.2.2.2.1))))))
  have hnd3 : ¬ 3 ∣ rem := s29.2.2.2.2.2 3 (s23.2.2.2.2.2 3 (s19.2.2.2.2.2 3 (s17.2.2.2.2.2 3 (s13.2.2.2.2.2 3 (s11.2.2.2.2.2 3 (s7.2.2.2.2.2 3 (s5.2.2.2.2.2 3 s3.2.2.2.2.1)))))))
  have hnd2 : ¬ 2 ∣ rem := s29.2.2.2.2.2 2 (s23.2.2.2.2.2 2 (s19.2.2.2.2.2 2 (s17.2.2.2.2.2 2 (s13.2.2.2.2.2 2 (s11.2.2.2.2.2 2 (s7.2.2.2.2.2 2 (s5.2.2.2.2.2 2 (s3.2.2.2.2.2 2 s2.2.2.2.2.1))))))))
  have hrem2 : (sol2 rem).card ≤ if rem = 1 then 1 else 2 := by
    by_cases hr1 : rem = 1
    · rw [hr1]; simp only [↓reduceIte]; decide
    · simp only [hr1, ↓reduceIte]
      have hpr := prime_of_lt_961_no_le29 (by omega) hrem_lt hnd2 hnd3 hnd5 hnd7 hnd11 hnd13 hnd17 hnd19 hnd23 hnd29
      have hne2 : rem ≠ 2 := fun h => hnd2 (h ▸ dvd_refl 2)
      have hne3 : rem ≠ 3 := fun h => hnd3 (h ▸ dvd_refl 3)
      have h5le : 5 ≤ rem := prime_ge5_of_ne23 hpr hne2 hne3
      simpa using card_sol2_odd_prime_pow hpr (by omega) (le_refl 1)
  have hrem3 : (sol3 rem).card ≤ if rem = 1 then 1 else if rem % 3 = 1 then 3 else 1 := by
    by_cases hr1 : rem = 1
    · rw [hr1]; simp only [↓reduceIte]; decide
    · simp only [hr1, ↓reduceIte]
      have hpr := prime_of_lt_961_no_le29 (by omega) hrem_lt hnd2 hnd3 hnd5 hnd7 hnd11 hnd13 hnd17 hnd19 hnd23 hnd29
      have hne2 : rem ≠ 2 := fun h => hnd2 (h ▸ dvd_refl 2)
      have hne3 : rem ≠ 3 := fun h => hnd3 (h ▸ dvd_refl 3)
      have h5le : 5 ≤ rem := prime_ge5_of_ne23 hpr hne2 hne3
      simpa using card_sol3_prime_pow_ge5 hpr h5le (le_refl 1)
  constructor
  · have h2 := s2.1.trans (Nat.mul_le_mul_left _ (s3.1.trans (Nat.mul_le_mul_left _
      (s5.1.trans (Nat.mul_le_mul_left _ (s7.1.trans (Nat.mul_le_mul_left _
      (s11.1.trans (Nat.mul_le_mul_left _ (s13.1.trans (Nat.mul_le_mul_left _
      (s17.1.trans (Nat.mul_le_mul_left _ (s19.1.trans (Nat.mul_le_mul_left _
      (s23.1.trans (Nat.mul_le_mul_left _ (s29.1.trans (Nat.mul_le_mul_left _ hrem2)))))))))))))))))))
    dsimp only [peelAll] at h2 ⊢
    simpa only [mul_assoc] using h2
  · have h3 := s2.2.1.trans (Nat.mul_le_mul_left _ (s3.2.1.trans (Nat.mul_le_mul_left _
      (s5.2.1.trans (Nat.mul_le_mul_left _ (s7.2.1.trans (Nat.mul_le_mul_left _
      (s11.2.1.trans (Nat.mul_le_mul_left _ (s13.2.1.trans (Nat.mul_le_mul_left _
      (s17.2.1.trans (Nat.mul_le_mul_left _ (s19.2.1.trans (Nat.mul_le_mul_left _
      (s23.2.1.trans (Nat.mul_le_mul_left _ (s29.2.1.trans (Nat.mul_le_mul_left _ hrem3)))))))))))))))))))
    dsimp only [peelAll] at h3 ⊢
    simpa only [mul_assoc] using h3

private def badG1 : List Nat := [936, 1008, 1064, 1092, 1197, 1260, 1320, 1365, 1368]
private def badG2 : List Nat := [1560, 1638, 1680, 1729, 1848, 1953, 2040, 2184, 2223, 2280]
private def badG3 : List Nat := [2331, 2394, 2457, 2520, 2709, 3192, 3276, 3640, 4095]
private def badList : List Nat := badG1 ++ badG2 ++ badG3 ++ [6552, 9240, 10920, 15561]

private def inBadList (n : Nat) : Bool :=
  badList.any (fun x => x == n)

private def checkOneN (n : Nat) : Bool :=
  if n ≤ 840 then true
  else if inBadList n then true
  else
    let res := peelAll n
    let a := (3 * (res.1 + res.2.1) + 1) / 2
    (decide (n < 65536) && decide (res.2.2 < 961)) && decide (a * a ≤ n)

private def checkCList (M : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => checkOneN (M * (c + 1)) && checkCList M c

private lemma checkCList_sound (M : Nat) :
    ∀ (hi c : Nat), checkCList M hi = true → 1 ≤ c → c ≤ hi → checkOneN (M * c) = true
  | 0, _, _, h1, hle => by omega
  | hi + 1, c, h, h1, hle => by
    unfold checkCList at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h.1
    · exact checkCList_sound M hi c h.2 h1 (by omega)

private def checkStratum (v2 v3 v5 v7 v13 v19 : Nat) : Bool :=
  let M := 2 ^ v2 * 3 ^ v3 * 5 ^ v5 * 7 ^ v7 * 13 ^ v13 * 19 ^ v19
  let K := f2Core v2 v3 v5 v7 v13 v19 + f3Core v3 v7 v13 v19
  let hi := 15 * K ^ 6 / M ^ 3
  checkCList M hi

private def checkV2 (v2 : Nat) : Bool :=
  ([0, 1, 2] : List Nat).all fun v3 =>
  ([0, 1] : List Nat).all fun v5 =>
  ([0, 1] : List Nat).all fun v7 =>
  ([0, 1] : List Nat).all fun v13 =>
  ([0, 1] : List Nat).all fun v19 =>
    checkStratum v2 v3 v5 v7 v13 v19

private lemma checkV2_0 : checkV2 0 = true := by decide +kernel
private lemma checkV2_1 : checkV2 1 = true := by decide +kernel
private lemma checkV2_2 : checkV2 2 = true := by decide +kernel
private lemma checkV2_3 : checkV2 3 = true := by decide +kernel

private lemma checkStratum_all {v2 v3 v5 v7 v13 v19 : Nat}
    (hv2 : v2 ≤ 3) (hv3 : v3 ≤ 2) (hv5 : v5 ≤ 1) (hv7 : v7 ≤ 1) (hv13 : v13 ≤ 1) (hv19 : v19 ≤ 1) :
    checkStratum v2 v3 v5 v7 v13 v19 = true := by
  have hv : checkV2 v2 = true := by
    rcases (by omega : v2 = 0 ∨ v2 = 1 ∨ v2 = 2 ∨ v2 = 3) with rfl | rfl | rfl | rfl
    · exact checkV2_0
    · exact checkV2_1
    · exact checkV2_2
    · exact checkV2_3
  unfold checkV2 at hv
  have h3 := List.all_eq_true.mp hv v3 (by simp; omega)
  have h5 := List.all_eq_true.mp h3 v5 (by simp; omega)
  have h7 := List.all_eq_true.mp h5 v7 (by simp; omega)
  have h13 := List.all_eq_true.mp h7 v13 (by simp; omega)
  exact List.all_eq_true.mp h13 v19 (by simp; omega)

private def pseudo6 (p : Nat) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
    (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0)

private lemma pseudo6_of_prime {p : Nat} (hp : p.Prime) : pseudo6 p = true := by
  by_cases hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13
  · rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hnd : ∀ q : Nat, q.Prime → p ≠ q → p % q ≠ 0 := by
      intro q hq hne hmod
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · exact hq.ne_one h1
      · exact hne hself.symm
    have h2 : p % 2 ≠ 0 := hnd 2 (by decide) (by omega)
    have h3 : p % 3 ≠ 0 := hnd 3 (by decide) (by omega)
    have h5 : p % 5 ≠ 0 := hnd 5 (by decide) (by omega)
    have h7 : p % 7 ≠ 0 := hnd 7 (by decide) (by omega)
    have h11 : p % 11 ≠ 0 := hnd 11 (by decide) (by omega)
    have h13 : p % 13 ≠ 0 := hnd 13 (by decide) (by omega)
    unfold pseudo6
    simp [h2, h3, h5, h7, h11, h13]

private def hitPseudo6 (n p : Nat) : Bool :=
  pseudo6 p &&
    ((decide (p * p < n) || decide (p * p % n = 1)) ||
      (decide (p * p * p < n * n) && decide (p * p * p % n = 1)))

private def countPseudo6Aux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if hitPseudo6 n (k + 2) then 1 else 0) + countPseudo6Aux n k

private lemma card_filter_le_countPseudo6Aux {n : Nat} (hn : 1 < n) :
    ∀ len : Nat,
      ((Finset.Ico 2 (len + 2)).filter (fun p => p.Prime ∧
        (p ^ 4 < n ^ 2 ∨ p ^ 2 ≡ 1 [MOD n] ∨ (p ^ 3 < n ^ 2 ∧ p ^ 3 ≡ 1 [MOD n])))).card ≤
        countPseudo6Aux n len
  | 0 => by simp [countPseudo6Aux]
  | len + 1 => by
    have hunion : Finset.Ico 2 (len + 1 + 2) = insert (len + 2) (Finset.Ico 2 (len + 2)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : len + 2 ∉ Finset.Ico 2 (len + 2) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hunion, Finset.filter_insert]
    unfold countPseudo6Aux
    have ih := card_filter_le_countPseudo6Aux hn len
    by_cases hP : (len + 2).Prime ∧
        ((len + 2) ^ 4 < n ^ 2 ∨ (len + 2) ^ 2 ≡ 1 [MOD n] ∨
          ((len + 2) ^ 3 < n ^ 2 ∧ (len + 2) ^ 3 ≡ 1 [MOD n]))
    · simp only [hP, ↓reduceIte]
      have hnotf : len + 2 ∉ (Finset.Ico 2 (len + 2)).filter
          (fun p => p.Prime ∧ (p ^ 4 < n ^ 2 ∨ p ^ 2 ≡ 1 [MOD n] ∨
            (p ^ 3 < n ^ 2 ∧ p ^ 3 ≡ 1 [MOD n]))) :=
        fun hm => hnot (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem hnotf]
      have hhit : hitPseudo6 n (len + 2) = true := by
        unfold hitPseudo6
        rw [Bool.and_eq_true]
        refine ⟨pseudo6_of_prime hP.1, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rcases hP.2 with h4 | h2 | ⟨h3lt, h3mod⟩
        · left; left
          by_contra hge
          have hle : n ≤ (len + 2) * (len + 2) := by omega
          have hsq := Nat.mul_le_mul hle hle
          have h4eq : (len + 2) ^ 4 = ((len + 2) * (len + 2)) * ((len + 2) * (len + 2)) := by ring
          have hneq : n ^ 2 = n * n := by ring
          omega
        · left; right
          change (len + 2) ^ 2 % n = 1 % n at h2
          rw [Nat.mod_eq_of_lt hn, show (len + 2) ^ 2 = (len + 2) * (len + 2) by ring] at h2
          exact h2
        · right
          constructor
          · rw [show (len + 2) ^ 3 = (len + 2) * (len + 2) * (len + 2) by ring,
              show n ^ 2 = n * n by ring] at h3lt
            exact h3lt
          · change (len + 2) ^ 3 % n = 1 % n at h3mod
            rw [Nat.mod_eq_of_lt hn,
              show (len + 2) ^ 3 = (len + 2) * (len + 2) * (len + 2) by ring] at h3mod
            exact h3mod
      simp only [hhit, ↓reduceIte]
      omega
    · simp only [hP, ↓reduceIte]
      exact ih.trans (Nat.le_add_left _ _)

private def checkBad (n : Nat) : Bool :=
  let c := countPseudo6Aux n (n - 2)
  decide (c * c ≤ n)

private lemma bad_g1 : badG1.all checkBad = true := by decide +kernel
private lemma bad_g2 : badG2.all checkBad = true := by decide +kernel
private lemma bad_g3 : badG3.all checkBad = true := by decide +kernel
private lemma bad_6552 : checkBad 6552 = true := by decide +kernel
private lemma bad_9240 : checkBad 9240 = true := by decide +kernel
private lemma bad_10920 : checkBad 10920 = true := by decide +kernel
private lemma bad_15561 : checkBad 15561 = true := by decide +kernel

private lemma bad_all : badList.all checkBad = true := by
  simp only [badList, List.all_append, bad_g1, bad_g2, bad_g3, List.all_cons, List.all_nil,
    bad_6552, bad_9240, bad_10920, bad_15561, Bool.and_true]

private lemma checkBad_of_inBadList {n : Nat} (h : inBadList n = true) :
    checkBad n = true := by
  obtain ⟨x, hxmem, hxeq⟩ := List.any_eq_true.mp h
  have hxn : x = n := beq_iff_eq.mp hxeq
  rw [← hxn]
  exact List.all_eq_true.mp bad_all x hxmem

/-! ### Part 5: Assembly of `H2` -/

private lemma h2_proof : OMA.R_OeisA34693_exists_k_R2.H2 := by
  intro n hn _
  have hn_pos : 0 < n := by omega
  have hn1 : 1 < n := by omega
  obtain ⟨e2, r1, hr1_eq, hr1_pos, hr1_nd2⟩ := extract_prime_pow (by decide : Nat.Prime 2) n hn_pos
  obtain ⟨e3, r2, hr2_eq, hr2_pos, hr2_nd3⟩ := extract_prime_pow (by decide : Nat.Prime 3) r1 hr1_pos
  obtain ⟨e5, r3, hr3_eq, hr3_pos, hr3_nd5⟩ := extract_prime_pow (by decide : Nat.Prime 5) r2 hr2_pos
  obtain ⟨e7, r4, hr4_eq, hr4_pos, hr4_nd7⟩ := extract_prime_pow (by decide : Nat.Prime 7) r3 hr3_pos
  obtain ⟨e13, r5, hr5_eq, hr5_pos, hr5_nd13⟩ := extract_prime_pow (by decide : Nat.Prime 13) r4 hr4_pos
  obtain ⟨e19, R, hR_eq, hR_pos, hR_nd19⟩ := extract_prime_pow (by decide : Nat.Prime 19) r5 hr5_pos
  have hR_dvd_r5 : R ∣ r5 := ⟨19 ^ e19, by rw [hR_eq, mul_comm]⟩
  have hr5_dvd_r4 : r5 ∣ r4 := ⟨13 ^ e13, by rw [hr5_eq, mul_comm]⟩
  have hr4_dvd_r3 : r4 ∣ r3 := ⟨7 ^ e7, by rw [hr4_eq, mul_comm]⟩
  have hr3_dvd_r2 : r3 ∣ r2 := ⟨5 ^ e5, by rw [hr3_eq, mul_comm]⟩
  have hr2_dvd_r1 : r2 ∣ r1 := ⟨3 ^ e3, by rw [hr2_eq, mul_comm]⟩
  have hR_nd13 : ¬ 13 ∣ R := fun h => hr5_nd13 (h.trans hR_dvd_r5)
  have hR_nd7 : ¬ 7 ∣ R := fun h => hr4_nd7 ((h.trans hR_dvd_r5).trans hr5_dvd_r4)
  have hR_nd5 : ¬ 5 ∣ R := fun h => hr3_nd5 (((h.trans hR_dvd_r5).trans hr5_dvd_r4).trans hr4_dvd_r3)
  have hR_nd3 : ¬ 3 ∣ R := fun h => hr2_nd3 ((((h.trans hR_dvd_r5).trans hr5_dvd_r4).trans hr4_dvd_r3).trans hr3_dvd_r2)
  have hR_nd2 : ¬ 2 ∣ R := fun h => hr1_nd2 (((((h.trans hR_dvd_r5).trans hr5_dvd_r4).trans hr4_dvd_r3).trans hr3_dvd_r2).trans hr2_dvd_r1)
  let v2 : ℕ := min e2 3
  let v3 : ℕ := min e3 2
  let v5 : ℕ := min e5 1
  let v7 : ℕ := min e7 1
  let v13 : ℕ := min e13 1
  let v19 : ℕ := min e19 1
  let M : ℕ := 2 ^ v2 * 3 ^ v3 * 5 ^ v5 * 7 ^ v7 * 13 ^ v13 * 19 ^ v19
  let C : ℕ := 2 ^ (e2 - v2) * 3 ^ (e3 - v3) * 5 ^ (e5 - v5) * 7 ^ (e7 - v7) * 13 ^ (e13 - v13) * 19 ^ (e19 - v19) * R
  have hn_MC : n = M * C := by
    have hsplit : ∀ p e v : ℕ, v ≤ e → p ^ e = p ^ v * p ^ (e - v) := by
      intro p e v hve; rw [← pow_add, Nat.add_sub_of_le hve]
    calc n = 2 ^ e2 * (3 ^ e3 * (5 ^ e5 * (7 ^ e7 * (13 ^ e13 * (19 ^ e19 * R))))) := by
          rw [hr1_eq, hr2_eq, hr3_eq, hr4_eq, hr5_eq, hR_eq]
      _ = (2 ^ v2 * 2 ^ (e2 - v2)) * ((3 ^ v3 * 3 ^ (e3 - v3)) * ((5 ^ v5 * 5 ^ (e5 - v5)) *
          ((7 ^ v7 * 7 ^ (e7 - v7)) * ((13 ^ v13 * 13 ^ (e13 - v13)) *
          ((19 ^ v19 * 19 ^ (e19 - v19)) * R))))) := by
          rw [hsplit 2 e2 v2 (min_le_left _ _), hsplit 3 e3 v3 (min_le_left _ _),
            hsplit 5 e5 v5 (min_le_left _ _), hsplit 7 e7 v7 (min_le_left _ _),
            hsplit 13 e13 v13 (min_le_left _ _), hsplit 19 e19 v19 (min_le_left _ _)]
      _ = M * C := by dsimp only [M, C]; ring
  have hR_le_C : R ≤ C := by
    have hpos_pow : 1 ≤ 2 ^ (e2 - v2) * 3 ^ (e3 - v3) * 5 ^ (e5 - v5) *
        7 ^ (e7 - v7) * 13 ^ (e13 - v13) * 19 ^ (e19 - v19) := by
      have h1 := Nat.one_le_pow (e2 - v2) 2 (by omega)
      have h2 := Nat.one_le_pow (e3 - v3) 3 (by omega)
      have h3 := Nat.one_le_pow (e5 - v5) 5 (by omega)
      have h4 := Nat.one_le_pow (e7 - v7) 7 (by omega)
      have h5 := Nat.one_le_pow (e13 - v13) 13 (by omega)
      have h6 := Nat.one_le_pow (e19 - v19) 19 (by omega)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    simpa [C] using Nat.mul_le_mul_right R hpos_pow
  have hC_pos : 0 < C := by omega
  have hM_pos : 0 < M := by
    have h1 := pow_pos (by omega : 0 < 2) v2
    have h2 := pow_pos (by omega : 0 < 3) v3
    have h3 := pow_pos (by omega : 0 < 5) v5
    have h4 := pow_pos (by omega : 0 < 7) v7
    have h5 := pow_pos (by omega : 0 < 13) v13
    have h6 := pow_pos (by omega : 0 < 19) v19
    dsimp only [M]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4) h5) h6
  have hcop2 : Nat.Coprime (2 ^ e2) r1 := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hr1_nd2).pow_left e2
  have hcop3 : Nat.Coprime (3 ^ e3) r2 := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hr2_nd3).pow_left e3
  have hcop5 : Nat.Coprime (5 ^ e5) r3 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hr3_nd5).pow_left e5
  have hcop7 : Nat.Coprime (7 ^ e7) r4 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hr4_nd7).pow_left e7
  have hcop13 : Nat.Coprime (13 ^ e13) r5 := ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hr5_nd13).pow_left e13
  have hcop19 : Nat.Coprime (19 ^ e19) R := ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr hR_nd19).pow_left e19
  have hsol2_le : (sol2 n).card ≤ f2Core v2 v3 v5 v7 v13 v19 * (sol2 R).card := by
    have b2 : (sol2 (2 ^ e2)).card ≤ if v2 ≤ 1 then 1 else if v2 = 2 then 2 else 4 := by
      by_cases h0 : e2 = 0
      · subst h0; simp [v2]; decide
      · have := card_sol2_two_pow e2 (by omega)
        dsimp only [v2]; split_ifs at this ⊢ <;> omega
    have b3 : (sol2 (3 ^ e3)).card ≤ if v3 = 0 then 1 else 2 := by
      by_cases h0 : e3 = 0
      · subst h0; simp [v3]; decide
      · have := card_sol2_odd_prime_pow (by decide : Nat.Prime 3) (by omega) (by omega : 1 ≤ e3)
        dsimp only [v3]; split_ifs <;> omega
    have b5 : (sol2 (5 ^ e5)).card ≤ if v5 = 0 then 1 else 2 := by
      by_cases h0 : e5 = 0
      · subst h0; simp [v5]; decide
      · have := card_sol2_odd_prime_pow (by decide : Nat.Prime 5) (by omega) (by omega : 1 ≤ e5)
        dsimp only [v5]; split_ifs <;> omega
    have b7 : (sol2 (7 ^ e7)).card ≤ if v7 = 0 then 1 else 2 := by
      by_cases h0 : e7 = 0
      · subst h0; simp [v7]; decide
      · have := card_sol2_odd_prime_pow (by decide : Nat.Prime 7) (by omega) (by omega : 1 ≤ e7)
        dsimp only [v7]; split_ifs <;> omega
    have b13 : (sol2 (13 ^ e13)).card ≤ if v13 = 0 then 1 else 2 := by
      by_cases h0 : e13 = 0
      · subst h0; simp [v13]; decide
      · have := card_sol2_odd_prime_pow (by decide : Nat.Prime 13) (by omega) (by omega : 1 ≤ e13)
        dsimp only [v13]; split_ifs <;> omega
    have b19 : (sol2 (19 ^ e19)).card ≤ if v19 = 0 then 1 else 2 := by
      by_cases h0 : e19 = 0
      · subst h0; simp [v19]; decide
      · have := card_sol2_odd_prime_pow (by decide : Nat.Prime 19) (by omega) (by omega : 1 ≤ e19)
        dsimp only [v19]; split_ifs <;> omega
    have m1 : (sol2 n).card ≤ (sol2 (2 ^ e2)).card * (sol2 r1).card := by
      rw [hr1_eq]; exact card_sol_mul_le hcop2
    have m2 : (sol2 r1).card ≤ (sol2 (3 ^ e3)).card * (sol2 r2).card := by
      rw [hr2_eq]; exact card_sol_mul_le hcop3
    have m3 : (sol2 r2).card ≤ (sol2 (5 ^ e5)).card * (sol2 r3).card := by
      rw [hr3_eq]; exact card_sol_mul_le hcop5
    have m4 : (sol2 r3).card ≤ (sol2 (7 ^ e7)).card * (sol2 r4).card := by
      rw [hr4_eq]; exact card_sol_mul_le hcop7
    have m5 : (sol2 r4).card ≤ (sol2 (13 ^ e13)).card * (sol2 r5).card := by
      rw [hr5_eq]; exact card_sol_mul_le hcop13
    have m6 : (sol2 r5).card ≤ (sol2 (19 ^ e19)).card * (sol2 R).card := by
      rw [hR_eq]; exact card_sol_mul_le hcop19
    have hall := m1.trans (Nat.mul_le_mul b2 (m2.trans (Nat.mul_le_mul b3
      (m3.trans (Nat.mul_le_mul b5 (m4.trans (Nat.mul_le_mul b7
      (m5.trans (Nat.mul_le_mul b13 (m6.trans (Nat.mul_le_mul_right _ b19)))))))))))
    dsimp only [f2Core]
    simpa only [mul_assoc] using hall
  have hsol3_le : (sol3 n).card ≤ f3Core v3 v7 v13 v19 * (sol3 R).card := by
    have b2 : (sol3 (2 ^ e2)).card ≤ 1 := by
      by_cases h0 : e2 = 0
      · subst h0; decide
      · exact card_sol3_two_pow e2 (by omega)
    have b3 : (sol3 (3 ^ e3)).card ≤ if v3 ≤ 1 then 1 else 3 := by
      by_cases h0 : e3 = 0
      · subst h0; simp [v3]; decide
      · have := card_sol3_three_pow e3 (by omega)
        dsimp only [v3]; split_ifs at this ⊢ <;> omega
    have b5 : (sol3 (5 ^ e5)).card ≤ 1 := by
      by_cases h0 : e5 = 0
      · subst h0; decide
      · simpa using card_sol3_prime_pow_ge5 (by decide : Nat.Prime 5) (by omega) (by omega : 1 ≤ e5)
    have b7 : (sol3 (7 ^ e7)).card ≤ if v7 = 0 then 1 else 3 := by
      by_cases h0 : e7 = 0
      · subst h0; simp [v7]; decide
      · have := card_sol3_prime_pow_ge5 (by decide : Nat.Prime 7) (by omega) (by omega : 1 ≤ e7)
        dsimp only [v7]; split_ifs at this ⊢ <;> omega
    have b13 : (sol3 (13 ^ e13)).card ≤ if v13 = 0 then 1 else 3 := by
      by_cases h0 : e13 = 0
      · subst h0; simp [v13]; decide
      · have := card_sol3_prime_pow_ge5 (by decide : Nat.Prime 13) (by omega) (by omega : 1 ≤ e13)
        dsimp only [v13]; split_ifs at this ⊢ <;> omega
    have b19 : (sol3 (19 ^ e19)).card ≤ if v19 = 0 then 1 else 3 := by
      by_cases h0 : e19 = 0
      · subst h0; simp [v19]; decide
      · have := card_sol3_prime_pow_ge5 (by decide : Nat.Prime 19) (by omega) (by omega : 1 ≤ e19)
        dsimp only [v19]; split_ifs at this ⊢ <;> omega
    have m1 : (sol3 n).card ≤ (sol3 (2 ^ e2)).card * (sol3 r1).card := by
      rw [hr1_eq]; exact card_sol_mul_le hcop2
    have m2 : (sol3 r1).card ≤ (sol3 (3 ^ e3)).card * (sol3 r2).card := by
      rw [hr2_eq]; exact card_sol_mul_le hcop3
    have m3 : (sol3 r2).card ≤ (sol3 (5 ^ e5)).card * (sol3 r3).card := by
      rw [hr3_eq]; exact card_sol_mul_le hcop5
    have m4 : (sol3 r3).card ≤ (sol3 (7 ^ e7)).card * (sol3 r4).card := by
      rw [hr4_eq]; exact card_sol_mul_le hcop7
    have m5 : (sol3 r4).card ≤ (sol3 (13 ^ e13)).card * (sol3 r5).card := by
      rw [hr5_eq]; exact card_sol_mul_le hcop13
    have m6 : (sol3 r5).card ≤ (sol3 (19 ^ e19)).card * (sol3 R).card := by
      rw [hR_eq]; exact card_sol_mul_le hcop19
    have hall := m1.trans (Nat.mul_le_mul b2 (m2.trans (Nat.mul_le_mul b3
      (m3.trans (Nat.mul_le_mul b5 (m4.trans (Nat.mul_le_mul b7
      (m5.trans (Nat.mul_le_mul b13 (m6.trans (Nat.mul_le_mul_right _ b19)))))))))))
    dsimp only [f3Core]
    simpa only [one_mul, mul_assoc] using hall
  have h2cube : (sol2 n).card ^ 3 ≤ f2Core v2 v3 v5 v7 v13 v19 ^ 3 * C := by
    have hR2 := sol2_cube_le_of_no_small R hR_pos hR_nd2 hR_nd3 hR_nd5 hR_nd7
    calc (sol2 n).card ^ 3
        ≤ (f2Core v2 v3 v5 v7 v13 v19 * (sol2 R).card) ^ 3 := Nat.pow_le_pow_left hsol2_le 3
      _ = f2Core v2 v3 v5 v7 v13 v19 ^ 3 * (sol2 R).card ^ 3 := by ring
      _ ≤ f2Core v2 v3 v5 v7 v13 v19 ^ 3 * R := Nat.mul_le_mul_left _ hR2
      _ ≤ f2Core v2 v3 v5 v7 v13 v19 ^ 3 * C := Nat.mul_le_mul_left _ hR_le_C
  have h3cube : (sol3 n).card ^ 3 ≤ f3Core v3 v7 v13 v19 ^ 3 * C := by
    have hR3 := sol3_cube_le_of_no_small R hR_pos hR_nd3 hR_nd7 hR_nd13 hR_nd19
    calc (sol3 n).card ^ 3
        ≤ (f3Core v3 v7 v13 v19 * (sol3 R).card) ^ 3 := Nat.pow_le_pow_left hsol3_le 3
      _ = f3Core v3 v7 v13 v19 ^ 3 * (sol3 R).card ^ 3 := by ring
      _ ≤ f3Core v3 v7 v13 v19 ^ 3 * R := Nat.mul_le_mul_left _ hR3
      _ ≤ f3Core v3 v7 v13 v19 ^ 3 * C := Nat.mul_le_mul_left _ hR_le_C
  let K : ℕ := f2Core v2 v3 v5 v7 v13 v19 + f3Core v3 v7 v13 v19
  have hmink : ((sol2 n).card + (sol3 n).card) ^ 3 ≤ K ^ 3 * C := minkowski_cube h2cube h3cube
  by_cases hbig : K ^ 3 * C ≤ (n.sqrt - n.sqrt / 3) ^ 3
  · exact main_card_le_of_sol_sum hn1 (le_of_cube_le_cube (hmink.trans hbig))
  · have hlt_K : (n.sqrt - n.sqrt / 3) ^ 3 < K ^ 3 * C := by omega
    have hs28 : 28 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have hns : n < (n.sqrt + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt n
    have hs_step : 28 * (n.sqrt + 1) ≤ 29 * n.sqrt := by omega
    have hMC_sq : 784 * (M * C) ≤ 841 * n.sqrt ^ 2 := by
      have hsq := Nat.pow_le_pow_left hs_step 2
      have h1 : (28 * (n.sqrt + 1)) ^ 2 = 784 * (n.sqrt + 1) ^ 2 := by ring
      have h2 : (29 * n.sqrt) ^ 2 = 841 * n.sqrt ^ 2 := by ring
      rw [h1, h2] at hsq
      rw [← hn_MC]
      nlinarith
    have hMC_cu : 784 ^ 3 * M ^ 3 * C ^ 3 ≤ 841 ^ 3 * n.sqrt ^ 6 := by
      have h := Nat.pow_le_pow_left hMC_sq 3
      calc 784 ^ 3 * M ^ 3 * C ^ 3 = (784 * (M * C)) ^ 3 := by ring
        _ ≤ (841 * n.sqrt ^ 2) ^ 3 := h
        _ = 841 ^ 3 * n.sqrt ^ 6 := by ring
    have hs3 : 2 * n.sqrt ≤ 3 * (n.sqrt - n.sqrt / 3) := by omega
    have hs_cu : 8 * n.sqrt ^ 3 < 27 * K ^ 3 * C := by
      have h1 : (2 * n.sqrt) ^ 3 ≤ (3 * (n.sqrt - n.sqrt / 3)) ^ 3 := Nat.pow_le_pow_left hs3 3
      have h2 : 8 * n.sqrt ^ 3 ≤ 27 * (n.sqrt - n.sqrt / 3) ^ 3 := by
        calc 8 * n.sqrt ^ 3 = (2 * n.sqrt) ^ 3 := by ring
          _ ≤ (3 * (n.sqrt - n.sqrt / 3)) ^ 3 := h1
          _ = 27 * (n.sqrt - n.sqrt / 3) ^ 3 := by ring
      have h3 : 27 * (n.sqrt - n.sqrt / 3) ^ 3 < 27 * (K ^ 3 * C) :=
        Nat.mul_lt_mul_of_pos_left hlt_K (by omega)
      calc 8 * n.sqrt ^ 3 < 27 * (K ^ 3 * C) := lt_of_le_of_lt h2 h3
        _ = 27 * K ^ 3 * C := by ring
    have hs6 : 64 * n.sqrt ^ 6 < 729 * K ^ 6 * C ^ 2 := by
      have h := Nat.mul_lt_mul'' hs_cu hs_cu
      calc 64 * n.sqrt ^ 6 = (8 * n.sqrt ^ 3) * (8 * n.sqrt ^ 3) := by ring
        _ < (27 * K ^ 3 * C) * (27 * K ^ 3 * C) := h
        _ = 729 * K ^ 6 * C ^ 2 := by ring
    have hcomb : 64 * 784 ^ 3 * M ^ 3 * C ^ 3 < 841 ^ 3 * 729 * K ^ 6 * C ^ 2 := by
      have ha : 64 * (784 ^ 3 * M ^ 3 * C ^ 3) ≤ 64 * (841 ^ 3 * n.sqrt ^ 6) :=
        Nat.mul_le_mul_left 64 hMC_cu
      have hb : 841 ^ 3 * (64 * n.sqrt ^ 6) < 841 ^ 3 * (729 * K ^ 6 * C ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hs6 (by norm_num)
      have heq1 : 64 * (841 ^ 3 * n.sqrt ^ 6) = 841 ^ 3 * (64 * n.sqrt ^ 6) := by ring
      have heq2 : 64 * 784 ^ 3 * M ^ 3 * C ^ 3 = 64 * (784 ^ 3 * M ^ 3 * C ^ 3) := by ring
      have heq3 : 841 ^ 3 * 729 * K ^ 6 * C ^ 2 = 841 ^ 3 * (729 * K ^ 6 * C ^ 2) := by ring
      omega
    have hC_bound : M ^ 3 * C ≤ 15 * K ^ 6 := by
      have hC2_pos : 0 < C ^ 2 := pow_pos hC_pos 2
      have hlt_mul : (64 * 784 ^ 3 * M ^ 3 * C) * C ^ 2 < (841 ^ 3 * 729 * K ^ 6) * C ^ 2 := by
        calc (64 * 784 ^ 3 * M ^ 3 * C) * C ^ 2 = 64 * 784 ^ 3 * M ^ 3 * C ^ 3 := by ring
          _ < 841 ^ 3 * 729 * K ^ 6 * C ^ 2 := hcomb
          _ = (841 ^ 3 * 729 * K ^ 6) * C ^ 2 := by ring
      have hcancel : 64 * 784 ^ 3 * M ^ 3 * C < 841 ^ 3 * 729 * K ^ 6 :=
        Nat.lt_of_mul_lt_mul_right hlt_mul
      have hcoef : 841 ^ 3 * 729 ≤ 15 * (64 * 784 ^ 3) := by norm_num
      have hstep : 64 * 784 ^ 3 * (M ^ 3 * C) < 64 * 784 ^ 3 * (15 * K ^ 6) := by
        calc 64 * 784 ^ 3 * (M ^ 3 * C) = 64 * 784 ^ 3 * M ^ 3 * C := by ring
          _ < 841 ^ 3 * 729 * K ^ 6 := hcancel
          _ ≤ 15 * (64 * 784 ^ 3) * K ^ 6 := Nat.mul_le_mul_right (K ^ 6) hcoef
          _ = 64 * 784 ^ 3 * (15 * K ^ 6) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hstep)
    have hC_le_hi : C ≤ 15 * K ^ 6 / M ^ 3 :=
      (Nat.le_div_iff_mul_le (pow_pos hM_pos 3)).mpr (by rw [mul_comm]; exact hC_bound)
    have hstrat := checkStratum_all (min_le_right e2 3) (min_le_right e3 2)
      (min_le_right e5 1) (min_le_right e7 1) (min_le_right e13 1) (min_le_right e19 1)
    unfold checkStratum at hstrat
    have hone : checkOneN (M * C) = true := checkCList_sound M (15 * K ^ 6 / M ^ 3) C hstrat hC_pos hC_le_hi
    rw [← hn_MC] at hone
    unfold checkOneN at hone
    have hn_not_le : ¬ n ≤ 840 := by omega
    simp only [hn_not_le, ↓reduceIte] at hone
    by_cases hbad : inBadList n = true
    · have hcb : checkBad n = true := checkBad_of_inBadList hbad
      unfold checkBad at hcb
      have hcsq : countPseudo6Aux n (n - 2) * countPseudo6Aux n (n - 2) ≤ n :=
        decide_eq_true_eq.mp hcb
      have hcle : countPseudo6Aux n (n - 2) ≤ n.sqrt := Nat.le_sqrt.mpr hcsq
      have hcard := card_filter_le_countPseudo6Aux hn1 (n - 2)
      rw [show n - 2 + 2 = n by omega] at hcard
      exact hcard.trans hcle
    · simp only [hbad, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hone
      obtain ⟨⟨hnlt65, hremlt⟩, hasq⟩ := hone
      obtain ⟨h2b, h3b⟩ := peelAll_bound hn_pos hnlt65 hremlt
      have ha_le : (3 * ((peelAll n).1 + (peelAll n).2.1) + 1) / 2 ≤ n.sqrt := Nat.le_sqrt.mpr hasq
      have hsum_le : (sol2 n).card + (sol3 n).card ≤ n.sqrt - n.sqrt / 3 := by omega
      exact main_card_le_of_sol_sum hn1 hsum_le

end OMA.OeisA34693_R2_H2

theorem OMA.solution : OMA.R_OeisA34693_exists_k_R2.H2 :=
  OMA.OeisA34693_R2_H2.h2_proof
