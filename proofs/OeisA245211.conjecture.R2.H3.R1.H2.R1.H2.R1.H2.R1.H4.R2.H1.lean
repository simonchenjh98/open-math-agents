import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2
import Mathlib
import Mathlib.NumberTheory.LucasPrimality

namespace OeisA245211R2H1

/-! ### Part 1: Pratt Primality Certificates for the 5 Prime Factors of 2^119 + 1 -/

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then powModAux fuel ((a * a) % m) (e / 2) m
    else (a * powModAux fuel ((a * a) % m) (e / 2) m) % m

private lemma powModAux_lt (fuel a e m : ℕ) (hm : 0 < m) :
    powModAux fuel a e m < m := by
  induction fuel generalizing a e with
  | zero => exact Nat.mod_lt 1 hm
  | succ fuel ih =>
    simp only [powModAux]
    split_ifs
    · exact Nat.mod_lt 1 hm
    · exact ih ((a * a) % m) (e / 2)
    · exact Nat.mod_lt _ hm

private lemma powModAux_spec (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    ((powModAux fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing a e with
  | zero =>
    have he : e = 0 := by simp at hfuel; omega
    subst he
    rw [powModAux, ZMod.natCast_mod, Nat.cast_one, pow_zero]
  | succ fuel ih =>
    simp only [powModAux]
    split_ifs with he0 he2
    · subst he0
      rw [ZMod.natCast_mod, Nat.cast_one, pow_zero]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hfuel
        omega
      rw [ih ((a * a) % m) (e / 2) hlt]
      have hsq : (((a * a) % m : ℕ) : ZMod m) = (a : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ← sq]
      rw [hsq, ← pow_mul]
      congr 1
      omega
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hfuel
        omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih ((a * a) % m) (e / 2) hlt]
      have hsq : (((a * a) % m : ℕ) : ZMod m) = (a : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ← sq]
      rw [hsq, ← pow_mul, ← pow_succ']
      congr 1
      omega

private lemma zmod_pow_eq_one_of_powMod (fuel p a e : ℕ)
    (hfuel : e < 2 ^ fuel) (h : powModAux fuel a e p = 1) :
    (a : ZMod p) ^ e = 1 := by
  rw [← powModAux_spec fuel a e p hfuel, h, Nat.cast_one]

private lemma zmod_pow_ne_one_of_powMod (fuel p a e : ℕ)
    (hp : 1 < p) (hfuel : e < 2 ^ fuel)
    (h : powModAux fuel a e p ≠ 1) :
    (a : ZMod p) ^ e ≠ 1 := by
  rw [← powModAux_spec fuel a e p hfuel]
  intro heq
  have h1 : ((powModAux fuel a e p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa only [Nat.cast_one] using heq
  have hval := congrArg ZMod.val h1
  have hlt : powModAux fuel a e p < p := powModAux_lt fuel a e p (by omega)
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hp] at hval
  exact h hval

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: xs => x.1 ^ x.2 * prodPow xs

private lemma exists_mem_of_prime_dvd_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ (facs : List (ℕ × ℕ)),
      (∀ x ∈ facs, x.1.Prime) →
      q ∣ prodPow facs →
      ∃ x ∈ facs, x.1 = q
  | [], _, hd => by
    simp only [prodPow] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    have h2 := hq.two_le
    omega
  | x :: xs, hpr, hd => by
    simp only [prodPow] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
      have hxp : x.1.Prime := hpr x (by simp)
      have heq : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq hxp).mp hqx
      exact ⟨x, by simp, heq.symm⟩
    · obtain ⟨y, hy, hyq⟩ :=
        exists_mem_of_prime_dvd_prodPow hq xs (fun z hz => hpr z (by simp [hz])) h2
      exact ⟨y, by simp [hy], hyq⟩

private def checkPratt (fuel p a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs =>
    if powModAux fuel a ((p - 1) / x.1) p = 1 then false
    else checkPratt fuel p a xs

private lemma checkPratt_sound (fuel p a : ℕ) :
    ∀ (facs : List (ℕ × ℕ)), checkPratt fuel p a facs = true →
      ∀ x ∈ facs, powModAux fuel a ((p - 1) / x.1) p ≠ 1
  | [], _, _, hx => by simp at hx
  | x :: xs, hc, y, hy => by
    simp only [checkPratt] at hc
    split_ifs at hc with h1
    · cases hc
    · simp at hy
      rcases hy with rfl | hy
      · exact h1
      · exact checkPratt_sound fuel p a xs hc y hy

private lemma prime_of_pratt (fuel p a : ℕ) (facs : List (ℕ × ℕ))
    (hp : 1 < p)
    (hfuel : p - 1 < 2 ^ fuel)
    (hprod : prodPow facs = p - 1)
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (ha : powModAux fuel a (p - 1) p = 1)
    (hcheck : checkPratt fuel p a facs = true) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p)
    (zmod_pow_eq_one_of_powMod fuel p a (p - 1) hfuel ha) ?_
  intro q hq hqd
  have hqd' : q ∣ prodPow facs := hprod.symm ▸ hqd
  obtain ⟨x, hx, hxq⟩ := exists_mem_of_prime_dvd_prodPow hq facs hprimes hqd'
  have hne : powModAux fuel a ((p - 1) / q) p ≠ 1 := by
    rw [← hxq]
    exact checkPratt_sound fuel p a facs hcheck x hx
  have hlt : (p - 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
  exact zmod_pow_ne_one_of_powMod fuel p a ((p - 1) / q) hp hlt hne

private lemma prime_2 : Nat.Prime 2 := by decide
private lemma prime_3 : Nat.Prime 3 := by decide
private lemma prime_5 : Nat.Prime 5 := by decide
private lemma prime_7 : Nat.Prime 7 := by decide
private lemma prime_13 : Nat.Prime 13 := by decide
private lemma prime_17 : Nat.Prime 17 := by decide
private lemma prime_43 : Nat.Prime 43 := by decide
private lemma prime_71 : Nat.Prime 71 := by decide

private lemma prime_109 : Nat.Prime 109 :=
  prime_of_pratt 7 109 6 [(2, 2), (3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_3)
    (by decide +kernel) (by decide +kernel)
private lemma prime_173 : Nat.Prime 173 :=
  prime_of_pratt 8 173 2 [(2, 2), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_43)
    (by decide +kernel) (by decide +kernel)
private lemma prime_257 : Nat.Prime 257 :=
  prime_of_pratt 9 257 3 [(2, 8)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro x hx; simp at hx; rw [hx]; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private lemma prime_347 : Nat.Prime 347 :=
  prime_of_pratt 9 347 2 [(2, 1), (173, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_173)
    (by decide +kernel) (by decide +kernel)
private lemma prime_677 : Nat.Prime 677 :=
  prime_of_pratt 10 677 2 [(2, 2), (13, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_13)
    (by decide +kernel) (by decide +kernel)
private lemma prime_14197 : Nat.Prime 14197 :=
  prime_of_pratt 14 14197 11 [(2, 2), (3, 1), (7, 1), (13, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_13)
    (by decide +kernel) (by decide +kernel)
private lemma prime_38767 : Nat.Prime 38767 :=
  prime_of_pratt 16 38767 5 [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_13
      · exact prime_71)
    (by decide +kernel) (by decide +kernel)
private lemma prime_43691 : Nat.Prime 43691 :=
  prime_of_pratt 16 43691 6 [(2, 1), (5, 1), (17, 1), (257, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_17
      · exact prime_257)
    (by decide +kernel) (by decide +kernel)
private lemma prime_288403 : Nat.Prime 288403 :=
  prime_of_pratt 19 288403 3 [(2, 1), (3, 1), (71, 1), (677, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_71
      · exact prime_677)
    (by decide +kernel) (by decide +kernel)
private lemma prime_1153613 : Nat.Prime 1153613 :=
  prime_of_pratt 21 1153613 2 [(2, 2), (288403, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_288403)
    (by decide +kernel) (by decide +kernel)
private lemma prime_823679683 : Nat.Prime 823679683 :=
  prime_of_pratt 30 823679683 7 [(2, 1), (3, 1), (7, 1), (17, 1), (1153613, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_17
      · exact prime_1153613)
    (by decide +kernel) (by decide +kernel)
private lemma prime_143162553165560959297 : Nat.Prime 143162553165560959297 :=
  prime_of_pratt 67 143162553165560959297 10 [(2, 6), (3, 1), (7, 2), (17, 1), (43, 1), (109, 1), (347, 1), (14197, 1), (38767, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_17
      · exact prime_43
      · exact prime_109
      · exact prime_347
      · exact prime_14197
      · exact prime_38767)
    (by decide +kernel) (by decide +kernel)

private def P (t : Fin 5) : ℕ :=
  match t.val with
  | 0 => 3
  | 1 => 43
  | 2 => 43691
  | 3 => 823679683
  | _ => 143162553165560959297

private lemma P_prime (t : Fin 5) : (P t).Prime := by
  fin_cases t
  · exact prime_3
  · exact prime_43
  · exact prime_43691
  · exact prime_823679683
  · exact prime_143162553165560959297

private lemma P_inj : Function.Injective P := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [P] at h)

private lemma P_prod : (∏ t : Fin 5, P t) = 2 ^ 119 + 1 := by
  rw [Fin.prod_univ_five]
  decide +kernel

/-! ### Part 2: Computable Bitmask DFS over Moduli 3, 5, 11, 19 -/

private structure Mask where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  deriving DecidableEq

private def Mask.all : List Mask :=
  [ ⟨false, false, false, false, false⟩, ⟨false, false, false, false, true⟩,
    ⟨false, false, false, true, false⟩,  ⟨false, false, false, true, true⟩,
    ⟨false, false, true, false, false⟩,  ⟨false, false, true, false, true⟩,
    ⟨false, false, true, true, false⟩,   ⟨false, false, true, true, true⟩,
    ⟨false, true, false, false, false⟩,  ⟨false, true, false, false, true⟩,
    ⟨false, true, false, true, false⟩,   ⟨false, true, false, true, true⟩,
    ⟨false, true, true, false, false⟩,   ⟨false, true, true, false, true⟩,
    ⟨false, true, true, true, false⟩,    ⟨false, true, true, true, true⟩,
    ⟨true, false, false, false, false⟩,  ⟨true, false, false, false, true⟩,
    ⟨true, false, false, true, false⟩,   ⟨true, false, false, true, true⟩,
    ⟨true, false, true, false, false⟩,   ⟨true, false, true, false, true⟩,
    ⟨true, false, true, true, false⟩,    ⟨true, false, true, true, true⟩,
    ⟨true, true, false, false, false⟩,   ⟨true, true, false, false, true⟩,
    ⟨true, true, false, true, false⟩,    ⟨true, true, false, true, true⟩,
    ⟨true, true, true, false, false⟩,    ⟨true, true, true, false, true⟩,
    ⟨true, true, true, true, false⟩,     ⟨true, true, true, true, true⟩ ]

private lemma Mask.mem_all (m : Mask) : m ∈ Mask.all := by
  rcases m with ⟨b0, b1, b2, b3, b4⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private def Mask.isEmpty (m : Mask) : Bool :=
  !m.b0 && !m.b1 && !m.b2 && !m.b3 && !m.b4

private def Mask.sub (s r : Mask) : Bool :=
  (!s.b0 || r.b0) && (!s.b1 || r.b1) && (!s.b2 || r.b2) && (!s.b3 || r.b3) && (!s.b4 || r.b4)

private def Mask.diff (r s : Mask) : Mask :=
  ⟨r.b0 && !s.b0, r.b1 && !s.b1, r.b2 && !s.b2, r.b3 && !s.b3, r.b4 && !s.b4⟩

private def Mask.full : Mask := ⟨true, true, true, true, true⟩

private def Mask.ofFinset (S : Finset (Fin 5)) : Mask :=
  ⟨decide ((0 : Fin 5) ∈ S), decide ((1 : Fin 5) ∈ S), decide ((2 : Fin 5) ∈ S),
    decide ((3 : Fin 5) ∈ S), decide ((4 : Fin 5) ∈ S)⟩

private lemma Mask.ofFinset_univ : Mask.ofFinset (Finset.univ : Finset (Fin 5)) = Mask.full := by
  decide

private lemma Mask.isEmpty_ofFinset (S : Finset (Fin 5)) :
    (Mask.ofFinset S).isEmpty = true ↔ S = ∅ := by
  simp only [Mask.isEmpty, Mask.ofFinset, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro h
    ext t
    have hnot : t ∉ (∅ : Finset (Fin 5)) := by simp
    simp only [hnot, iff_false]
    fin_cases t
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · intro h
    subst h
    decide

private lemma Mask.sub_ofFinset {S T : Finset (Fin 5)} (h : S ⊆ T) :
    Mask.sub (Mask.ofFinset S) (Mask.ofFinset T) = true := by
  simp only [Mask.sub, Mask.ofFinset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases hx : (0 : Fin 5) ∈ S
    · exact Or.inr (h hx)
    · exact Or.inl hx
  · by_cases hx : (1 : Fin 5) ∈ S
    · exact Or.inr (h hx)
    · exact Or.inl hx
  · by_cases hx : (2 : Fin 5) ∈ S
    · exact Or.inr (h hx)
    · exact Or.inl hx
  · by_cases hx : (3 : Fin 5) ∈ S
    · exact Or.inr (h hx)
    · exact Or.inl hx
  · by_cases hx : (4 : Fin 5) ∈ S
    · exact Or.inr (h hx)
    · exact Or.inl hx

private lemma Mask.diff_ofFinset (T S : Finset (Fin 5)) :
    Mask.diff (Mask.ofFinset T) (Mask.ofFinset S) = Mask.ofFinset (T \ S) := by
  simp only [Mask.diff, Mask.ofFinset]
  congr 1 <;> simp [Finset.mem_sdiff]

private def pMod (q : ℕ) (i : ℕ) : ℕ :=
  match q, i with
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 1 | 3, _ => 1
  | 5, 0 => 3 | 5, 1 => 3 | 5, 2 => 1 | 5, 3 => 3 | 5, _ => 2
  | 11, 0 => 3 | 11, 1 => 10 | 11, 2 => 10 | 11, 3 => 2 | 11, _ => 3
  | 19, 0 => 3 | 19, 1 => 5 | 19, 2 => 10 | 19, 3 => 5 | 19, _ => 6
  | _, _ => 0

private lemma pMod_eq (q : ℕ) (hq : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19) (t : Fin 5) :
    (pMod q t.val : ZMod q) = (P t : ZMod q) := by
  rcases hq with rfl | rfl | rfl | rfl <;> fin_cases t <;> decide +kernel

private def maskRes (q : ℕ) (m : Mask) : ℕ :=
  let r0 := if m.b0 then pMod q 0 else 1
  let r1 := if m.b1 then pMod q 1 else 1
  let r2 := if m.b2 then pMod q 2 else 1
  let r3 := if m.b3 then pMod q 3 else 1
  let r4 := if m.b4 then pMod q 4 else 1
  ((((r0 * r1) % q * r2) % q * r3) % q * r4) % q

private lemma maskRes_eq (q : ℕ) (hq : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19) (S : Finset (Fin 5)) :
    (maskRes q (Mask.ofFinset S) : ZMod q) = ((∏ t ∈ S, P t : ℕ) : ZMod q) := by
  have hprod : (∏ t ∈ S, P t) = ∏ t : Fin 5, if t ∈ S then P t else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hprod, Fin.prod_univ_five]
  simp only [maskRes, Mask.ofFinset, ZMod.natCast_mod, Nat.cast_mul]
  have hite : ∀ t : Fin 5,
      ((if decide (t ∈ S) = true then pMod q t.val else 1 : ℕ) : ZMod q) =
        ((if t ∈ S then P t else 1 : ℕ) : ZMod q) := by
    intro t
    by_cases ht : t ∈ S
    · simp only [ht, decide_true, ↓reduceIte]
      exact pMod_eq q hq t
    · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hite 0, hite 1, hite 2, hite 3, hite 4]

private def inv2Nat (q : ℕ) : ℕ := (q + 1) / 2

private lemma two_mul_inv2 (q : ℕ) (hq : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19) :
    (2 : ZMod q) * (inv2Nat q : ZMod q) = 1 := by
  rcases hq with rfl | rfl | rfl | rfl <;> decide

private def stepQ (q : ℕ) (m : Mask) (y : ℕ) : ℕ :=
  let d := maskRes q m
  ((d * y + (q - d % q) + 1) * inv2Nat q) % q

private lemma stepQ_lt (q : ℕ) (hq : 0 < q) (m : Mask) (y : ℕ) : stepQ q m y < q :=
  Nat.mod_lt _ hq

private lemma stepQ_spec (q : ℕ) (hq : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19)
    (m : Mask) (y : ZMod q) :
    (stepQ q m y.val : ZMod q) =
      (inv2Nat q : ZMod q) * ((maskRes q m : ZMod q) * y - (maskRes q m : ZMod q) + 1) := by
  have hqpos : 0 < q := by rcases hq with rfl | rfl | rfl | rfl <;> decide
  haveI : NeZero q := ⟨by omega⟩
  have hq0 : (q : ZMod q) = 0 := by rcases hq with rfl | rfl | rfl | rfl <;> decide
  have hsub : ((q - maskRes q m % q : ℕ) : ZMod q) = -(maskRes q m : ZMod q) := by
    have hadd : q - maskRes q m % q + maskRes q m % q = q :=
      Nat.sub_add_cancel (Nat.mod_lt _ hqpos).le
    have hc := congrArg (fun n : ℕ => (n : ZMod q)) hadd
    rw [Nat.cast_add, ZMod.natCast_mod, hq0] at hc
    exact eq_neg_of_add_eq_zero_left hc
  simp only [stepQ, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ZMod.natCast_zmod_val, hsub]
  ring

private def shiftQ (q : ℕ) : ℕ → ℕ → ℕ
  | y, 0 => y % q
  | y, g + 1 => shiftQ q ((y * inv2Nat q) % q) g

private lemma shiftQ_lt (q : ℕ) (hq : 0 < q) (y g : ℕ) : shiftQ q y g < q := by
  induction g generalizing y with
  | zero => exact Nat.mod_lt _ hq
  | succ g ih => exact ih _

private lemma shiftQ_spec (q : ℕ) (y g : ℕ) :
    (shiftQ q y g : ZMod q) = (inv2Nat q : ZMod q) ^ g * (y : ZMod q) := by
  induction g generalizing y with
  | zero =>
    simp only [shiftQ, ZMod.natCast_mod, pow_zero, one_mul]
  | succ g ih =>
    simp only [shiftQ, ih, ZMod.natCast_mod, Nat.cast_mul]
    rw [pow_succ]
    ring

private def dlog3 (y : ℕ) : ℕ := if y = 2 then 1 else 0

private def dlog5 (y : ℕ) : ℕ :=
  match y with | 2 => 1 | 4 => 2 | 3 => 3 | _ => 0

private def dlog11 (y : ℕ) : ℕ :=
  match y with
  | 2 => 1 | 4 => 2 | 8 => 3 | 5 => 4 | 10 => 5
  | 9 => 6 | 7 => 7 | 3 => 8 | 6 => 9 | _ => 0

private def dlog19 (y : ℕ) : ℕ :=
  match y with
  | 2 => 1 | 4 => 2 | 8 => 3 | 16 => 4 | 13 => 5 | 7 => 6
  | 14 => 7 | 9 => 8 | 18 => 9 | 17 => 10 | 15 => 11 | 11 => 12
  | 3 => 13 | 6 => 14 | 12 => 15 | 5 => 16 | 10 => 17 | _ => 0

private lemma dlog3_spec : ∀ y : ZMod 3, y ≠ 0 → y ≠ 1 →
    0 < dlog3 y.val ∧ dlog3 y.val ≤ 18 ∧ (inv2Nat 3 : ZMod 3) ^ (dlog3 y.val) * y = 1 := by
  decide

private lemma dlog5_spec : ∀ y : ZMod 5, y ≠ 0 → y ≠ 1 →
    0 < dlog5 y.val ∧ dlog5 y.val ≤ 18 ∧ (inv2Nat 5 : ZMod 5) ^ (dlog5 y.val) * y = 1 := by
  decide

private lemma dlog11_spec : ∀ y : ZMod 11, y ≠ 0 → y ≠ 1 →
    0 < dlog11 y.val ∧ dlog11 y.val ≤ 18 ∧ (inv2Nat 11 : ZMod 11) ^ (dlog11 y.val) * y = 1 := by
  decide

private lemma dlog19_spec : ∀ y : ZMod 19, y ≠ 0 → y ≠ 1 →
    0 < dlog19 y.val ∧ dlog19 y.val ≤ 18 ∧ (inv2Nat 19 : ZMod 19) ^ (dlog19 y.val) * y = 1 := by
  decide

private lemma hit_one_gap (q : ℕ) (hq : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19) :
    ∀ y : ZMod q, y ≠ 0 → ∃ k : Fin 19, (inv2Nat q : ZMod q) ^ k.val * y = 1 := by
  rcases hq with rfl | rfl | rfl | rfl <;> decide

private def gapUB (y3 y5 y11 y19 : ℕ) : ℕ :=
  let u3 := if y3 == 0 then 18 else dlog3 y3 - 1
  let u5 := if y5 == 0 then 18 else dlog5 y5 - 1
  let u11 := if y11 == 0 then 18 else dlog11 y11 - 1
  let u19 := if y19 == 0 then 18 else dlog19 y19 - 1
  min u3 (min u5 (min u11 u19))

private def canReach : ℕ → Mask → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, rem, y3, y5, y11, y19 =>
    rem.isEmpty && (y3 == 0) && (y5 == 0) && (y11 == 0) && (y19 == 0)
  | f + 1, rem, y3, y5, y11, y19 =>
    if rem.isEmpty then
      (y3 == 0) && (y5 == 0) && (y11 == 0) && (y19 == 0)
    else
      Mask.all.any fun sub =>
        if sub.isEmpty || !Mask.sub sub rem then false
        else
          let ny3 := stepQ 3 sub y3
          let ny5 := stepQ 5 sub y5
          let ny11 := stepQ 11 sub y11
          let ny19 := stepQ 19 sub y19
          if ny3 == 1 || ny5 == 1 || ny11 == 1 || ny19 == 1 then false
          else
            let rem2 := Mask.diff rem sub
            if rem2.isEmpty then
              (ny3 == 0) && (ny5 == 0) && (ny11 == 0) && (ny19 == 0)
            else if ny3 == 0 && ny5 == 0 && ny11 == 0 && ny19 == 0 then
              canReach f rem2 0 0 0 0
            else
              let ub := gapUB ny3 ny5 ny11 ny19
              (List.range (ub + 1)).any fun g =>
                canReach f rem2 (shiftQ 3 ny3 g) (shiftQ 5 ny5 g)
                  (shiftQ 11 ny11 g) (shiftQ 19 ny19 g)

private theorem canReach_init_false : canReach 5 Mask.full 0 0 0 0 = false := by
  decide +kernel

private lemma list_any_of_mem {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (hmem : a ∈ l) (hp : p a = true) : l.any p = true := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [List.mem_cons] at hmem
    simp only [List.any_cons, Bool.or_eq_true]
    rcases hmem with rfl | hmem
    · exact Or.inl hp
    · exact Or.inr (ih hmem)

/-! ### Part 3: Factorization Assignment, 6-Block Pigeonhole, and Soundness -/

private lemma prod_primes_dvd {S : Finset (Fin 5)} {m : ℕ}
    (h : ∀ t ∈ S, P t ∣ m) : (∏ t ∈ S, P t) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : P a ∣ m := h a (Finset.mem_insert_self a s)
    have h2 : (∏ t ∈ s, P t) ∣ m := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    have hcop : (P a).Coprime (∏ t ∈ s, P t) := by
      refine (P_prime a).coprime_iff_not_dvd.mpr ?_
      intro hdvd
      obtain ⟨t, hts, hpt⟩ := ((P_prime a).prime.dvd_finset_prod_iff P).mp hdvd
      have heq : P a = P t := (Nat.prime_dvd_prime_iff_eq (P_prime a) (P_prime t)).mp hpt
      exact ha (P_inj heq ▸ hts)
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

private lemma exists_pos_assignment {d : Fin 119 → ℕ}
    (hd_prod : (∏ i : Fin 119, d i) = 2 ^ 119 + 1) :
    ∃ pos : Fin 5 → Fin 119,
      ∀ i : Fin 119, d i = ∏ t ∈ Finset.univ.filter (fun t : Fin 5 => pos t = i), P t := by
  have hex : ∀ t : Fin 5, ∃ i : Fin 119, P t ∣ d i := by
    intro t
    have hdvd : P t ∣ ∏ i : Fin 119, d i := by
      rw [hd_prod, ← P_prod]
      exact Finset.dvd_prod_of_mem P (Finset.mem_univ t)
    obtain ⟨i, _, hi⟩ := ((P_prime t).prime.dvd_finset_prod_iff d).mp hdvd
    exact ⟨i, hi⟩
  let pos : Fin 5 → Fin 119 := fun t => Classical.choose (hex t)
  have hpos : ∀ t : Fin 5, P t ∣ d (pos t) := fun t => Classical.choose_spec (hex t)
  let d' : Fin 119 → ℕ := fun i => ∏ t ∈ Finset.univ.filter (fun t : Fin 5 => pos t = i), P t
  have hd'_dvd : ∀ i : Fin 119, d' i ∣ d i := by
    intro i
    refine prod_primes_dvd fun t ht => ?_
    have hti : pos t = i := (Finset.mem_filter.mp ht).2
    rw [← hti]
    exact hpos t
  have hd_pos : ∀ i : Fin 119, 0 < d i := by
    intro i
    by_contra h0
    have hdi : d i = 0 := by omega
    have hprod0 : (∏ j : Fin 119, d j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hdi
    rw [hd_prod] at hprod0
    omega
  have hd'_pos : ∀ i : Fin 119, 0 < d' i :=
    fun i => Finset.prod_pos fun t _ => (P_prime t).pos
  have hd'_le : ∀ i : Fin 119, d' i ≤ d i := fun i => Nat.le_of_dvd (hd_pos i) (hd'_dvd i)
  have hd'_prod : (∏ i : Fin 119, d' i) = ∏ i : Fin 119, d i := by
    dsimp only [d']
    rw [Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), P_prod, hd_prod]
  refine ⟨pos, fun i => ?_⟩
  by_contra hne
  have hlt : d' i < d i := lt_of_le_of_ne (hd'_le i) (Ne.symm hne)
  have hrest_le : (∏ j ∈ Finset.univ.erase i, d' j) ≤ ∏ j ∈ Finset.univ.erase i, d j :=
    Finset.prod_le_prod' fun j _ => hd'_le j
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, d' j :=
    Finset.prod_pos fun j _ => hd'_pos j
  have hprod_lt : (∏ j : Fin 119, d' j) < ∏ j : Fin 119, d j := by
    rw [← Finset.mul_prod_erase Finset.univ d' (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hrest_pos)
      (Nat.mul_le_mul_left (d i) hrest_le)
  omega

private lemma walk_const_gap {q : ℕ} (hq : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19)
    {Y : ℕ → ZMod q} {a : ℕ}
    (hstep : ∀ k : ℕ, k < 19 → Y (a + k + 1) = (inv2Nat q : ZMod q) * Y (a + k)) :
    ∀ k : ℕ, k ≤ 19 → Y (a + k) = (inv2Nat q : ZMod q) ^ k * Y a := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 : a + (k + 1) = a + k + 1 := by omega
    rw [h1, hstep k (by omega), ih (by omega), pow_succ']
    ring

private lemma walk_run {q : ℕ} {Y : ℕ → ZMod q} {a L : ℕ}
    (hstep : ∀ k : ℕ, k < L → Y (a + k + 1) = (inv2Nat q : ZMod q) * Y (a + k)) :
    ∀ k : ℕ, k ≤ L → Y (a + k) = (inv2Nat q : ZMod q) ^ k * Y a := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 : a + (k + 1) = a + k + 1 := by omega
    rw [h1, hstep k (by omega), ih (by omega), pow_succ']
    ring

private lemma walk_back_zero {q : ℕ} (hq : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19)
    {Y : ℕ → ZMod q} {a L : ℕ}
    (hstep : ∀ k : ℕ, k < L → Y (a + k + 1) = (inv2Nat q : ZMod q) * Y (a + k))
    (hEnd : Y (a + L) = 0) : Y a = 0 := by
  have hrun := walk_run hstep L le_rfl
  rw [hEnd] at hrun
  have h2inv : (2 : ZMod q) * (inv2Nat q : ZMod q) = 1 := two_mul_inv2 q hq
  have hpow : (2 : ZMod q) ^ L * (inv2Nat q : ZMod q) ^ L = 1 := by
    rw [← mul_pow, h2inv, one_pow]
  calc
    Y a = 1 * Y a := (one_mul _).symm
    _ = ((2 : ZMod q) ^ L * (inv2Nat q : ZMod q) ^ L) * Y a := by rw [hpow]
    _ = (2 : ZMod q) ^ L * ((inv2Nat q : ZMod q) ^ L * Y a) := by ring
    _ = (2 : ZMod q) ^ L * 0 := by rw [← hrun]
    _ = 0 := mul_zero _

private lemma canReach_sound
    (u : Fin 5 → ℕ) (hu : ∀ t : Fin 5, u t < 100)
    (Y3 : ℕ → ZMod 3) (Y5 : ℕ → ZMod 5) (Y11 : ℕ → ZMod 11) (Y19 : ℕ → ZMod 19)
    (hne3 : ∀ j : ℕ, j ≤ 100 → Y3 j ≠ 1)
    (hne5 : ∀ j : ℕ, j ≤ 100 → Y5 j ≠ 1)
    (hne11 : ∀ j : ℕ, j ≤ 100 → Y11 j ≠ 1)
    (hne19 : ∀ j : ℕ, j ≤ 100 → Y19 j ≠ 1)
    (hend3 : Y3 100 = 0) (hend5 : Y5 100 = 0) (hend11 : Y11 100 = 0) (hend19 : Y19 100 = 0)
    (hst3 : ∀ j : ℕ, j < 100 →
      Y3 (j + 1) = (inv2Nat 3 : ZMod 3) *
        (((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod 3) * Y3 j -
          ((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod 3) + 1))
    (hst5 : ∀ j : ℕ, j < 100 →
      Y5 (j + 1) = (inv2Nat 5 : ZMod 5) *
        (((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod 5) * Y5 j -
          ((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod 5) + 1))
    (hst11 : ∀ j : ℕ, j < 100 →
      Y11 (j + 1) = (inv2Nat 11 : ZMod 11) *
        (((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod 11) * Y11 j -
          ((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod 11) + 1))
    (hst19 : ∀ j : ℕ, j < 100 →
      Y19 (j + 1) = (inv2Nat 19 : ZMod 19) *
        (((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod 19) * Y19 j -
          ((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod 19) + 1)) :
    ∀ (fuel cur : ℕ), cur ≤ 100 →
      let active : Finset (Fin 5) := Finset.univ.filter (fun t : Fin 5 => cur ≤ u t)
      active.card ≤ fuel →
      (active.Nonempty → ∃ t ∈ active, u t = cur) →
      canReach fuel (Mask.ofFinset active) (Y3 cur).val (Y5 cur).val (Y11 cur).val (Y19 cur).val =
        true := by
  have hstep1_3 : ∀ j : ℕ, j < 100 → (∀ t : Fin 5, u t ≠ j) →
      Y3 (j + 1) = (inv2Nat 3 : ZMod 3) * Y3 j := by
    intro j hj hnone
    have hemp : Finset.univ.filter (fun t : Fin 5 => u t = j) = ∅ := by
      ext t; simp [hnone t]
    rw [hst3 j hj, hemp, Finset.prod_empty, Nat.cast_one]
    ring
  have hstep1_5 : ∀ j : ℕ, j < 100 → (∀ t : Fin 5, u t ≠ j) →
      Y5 (j + 1) = (inv2Nat 5 : ZMod 5) * Y5 j := by
    intro j hj hnone
    have hemp : Finset.univ.filter (fun t : Fin 5 => u t = j) = ∅ := by
      ext t; simp [hnone t]
    rw [hst5 j hj, hemp, Finset.prod_empty, Nat.cast_one]
    ring
  have hstep1_11 : ∀ j : ℕ, j < 100 → (∀ t : Fin 5, u t ≠ j) →
      Y11 (j + 1) = (inv2Nat 11 : ZMod 11) * Y11 j := by
    intro j hj hnone
    have hemp : Finset.univ.filter (fun t : Fin 5 => u t = j) = ∅ := by
      ext t; simp [hnone t]
    rw [hst11 j hj, hemp, Finset.prod_empty, Nat.cast_one]
    ring
  have hstep1_19 : ∀ j : ℕ, j < 100 → (∀ t : Fin 5, u t ≠ j) →
      Y19 (j + 1) = (inv2Nat 19 : ZMod 19) * Y19 j := by
    intro j hj hnone
    have hemp : Finset.univ.filter (fun t : Fin 5 => u t = j) = ∅ := by
      ext t; simp [hnone t]
    rw [hst19 j hj, hemp, Finset.prod_empty, Nat.cast_one]
    ring
  intro fuel
  induction fuel with
  | zero =>
    intro cur hcur active hcard _
    have hemp : active = ∅ := Finset.card_eq_zero.mp (by omega)
    have hnone : ∀ j : ℕ, cur ≤ j → j < 100 → ∀ t : Fin 5, u t ≠ j := by
      intro j hj1 _ t ht
      have hmem : t ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
      rw [hemp] at hmem
      simp at hmem
    have hz3 : Y3 cur = 0 :=
      walk_back_zero (Or.inl rfl) (L := 100 - cur)
        (fun k hk => hstep1_3 (cur + k) (by omega) (hnone (cur + k) (by omega) (by omega)))
        (by rw [show cur + (100 - cur) = 100 by omega]; exact hend3)
    have hz5 : Y5 cur = 0 :=
      walk_back_zero (Or.inr (Or.inl rfl)) (L := 100 - cur)
        (fun k hk => hstep1_5 (cur + k) (by omega) (hnone (cur + k) (by omega) (by omega)))
        (by rw [show cur + (100 - cur) = 100 by omega]; exact hend5)
    have hz11 : Y11 cur = 0 :=
      walk_back_zero (Or.inr (Or.inr (Or.inl rfl))) (L := 100 - cur)
        (fun k hk => hstep1_11 (cur + k) (by omega) (hnone (cur + k) (by omega) (by omega)))
        (by rw [show cur + (100 - cur) = 100 by omega]; exact hend11)
    have hz19 : Y19 cur = 0 :=
      walk_back_zero (Or.inr (Or.inr (Or.inr rfl))) (L := 100 - cur)
        (fun k hk => hstep1_19 (cur + k) (by omega) (hnone (cur + k) (by omega) (by omega)))
        (by rw [show cur + (100 - cur) = 100 by omega]; exact hend19)
    have hme : (Mask.ofFinset active).isEmpty = true := (Mask.isEmpty_ofFinset active).mpr hemp
    simp [canReach, hme, hz3, hz5, hz11, hz19]
  | succ f ih =>
    intro cur hcur active hcard hhit
    by_cases hemp : active = ∅
    · have hnone : ∀ j : ℕ, cur ≤ j → j < 100 → ∀ t : Fin 5, u t ≠ j := by
        intro j hj1 _ t ht
        have hmem : t ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
        rw [hemp] at hmem
        simp at hmem
      have hz3 : Y3 cur = 0 :=
        walk_back_zero (Or.inl rfl) (L := 100 - cur)
          (fun k hk => hstep1_3 (cur + k) (by omega) (hnone (cur + k) (by omega) (by omega)))
          (by rw [show cur + (100 - cur) = 100 by omega]; exact hend3)
      have hz5 : Y5 cur = 0 :=
        walk_back_zero (Or.inr (Or.inl rfl)) (L := 100 - cur)
          (fun k hk => hstep1_5 (cur + k) (by omega) (hnone (cur + k) (by omega) (by omega)))
          (by rw [show cur + (100 - cur) = 100 by omega]; exact hend5)
      have hz11 : Y11 cur = 0 :=
        walk_back_zero (Or.inr (Or.inr (Or.inl rfl))) (L := 100 - cur)
          (fun k hk => hstep1_11 (cur + k) (by omega) (hnone (cur + k) (by omega) (by omega)))
          (by rw [show cur + (100 - cur) = 100 by omega]; exact hend11)
      have hz19 : Y19 cur = 0 :=
        walk_back_zero (Or.inr (Or.inr (Or.inr rfl))) (L := 100 - cur)
          (fun k hk => hstep1_19 (cur + k) (by omega) (hnone (cur + k) (by omega) (by omega)))
          (by rw [show cur + (100 - cur) = 100 by omega]; exact hend19)
      have hme : (Mask.ofFinset active).isEmpty = true := (Mask.isEmpty_ofFinset active).mpr hemp
      simp [canReach, hme, hz3, hz5, hz11, hz19]
    · have hne_act : active.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨t0, ht0_act, ht0_eq⟩ := hhit hne_act
      have hcur_lt : cur < 100 := by have := hu t0; omega
      let S : Finset (Fin 5) := Finset.univ.filter (fun t : Fin 5 => u t = cur)
      have hS_sub : S ⊆ active := by
        intro t ht
        have htu : u t = cur := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
      have hS_ne : S ≠ ∅ := by
        intro h
        have hmem : t0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ht0_eq⟩
        rw [h] at hmem
        simp at hmem
      have hact_ne_emp : (Mask.ofFinset active).isEmpty = false := by
        cases h : (Mask.ofFinset active).isEmpty with
        | false => rfl
        | true => exact absurd ((Mask.isEmpty_ofFinset active).mp h) hemp
      have hS_ne_emp : (Mask.ofFinset S).isEmpty = false := by
        cases h : (Mask.ofFinset S).isEmpty with
        | false => rfl
        | true => exact absurd ((Mask.isEmpty_ofFinset S).mp h) hS_ne
      have hS_sub_m : Mask.sub (Mask.ofFinset S) (Mask.ofFinset active) = true :=
        Mask.sub_ofFinset hS_sub
      have hny3 : stepQ 3 (Mask.ofFinset S) (Y3 cur).val = (Y3 (cur + 1)).val := by
        have hc : ((stepQ 3 (Mask.ofFinset S) (Y3 cur).val : ℕ) : ZMod 3) = Y3 (cur + 1) := by
          rw [stepQ_spec 3 (Or.inl rfl), maskRes_eq 3 (Or.inl rfl) S, ← hst3 cur hcur_lt]
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast_of_lt (stepQ_lt 3 (by decide) _ _)] at hv
      have hny5 : stepQ 5 (Mask.ofFinset S) (Y5 cur).val = (Y5 (cur + 1)).val := by
        have hc : ((stepQ 5 (Mask.ofFinset S) (Y5 cur).val : ℕ) : ZMod 5) = Y5 (cur + 1) := by
          rw [stepQ_spec 5 (Or.inr (Or.inl rfl)), maskRes_eq 5 (Or.inr (Or.inl rfl)) S,
            ← hst5 cur hcur_lt]
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast_of_lt (stepQ_lt 5 (by decide) _ _)] at hv
      have hny11 : stepQ 11 (Mask.ofFinset S) (Y11 cur).val = (Y11 (cur + 1)).val := by
        have hc : ((stepQ 11 (Mask.ofFinset S) (Y11 cur).val : ℕ) : ZMod 11) = Y11 (cur + 1) := by
          rw [stepQ_spec 11 (Or.inr (Or.inr (Or.inl rfl))),
            maskRes_eq 11 (Or.inr (Or.inr (Or.inl rfl))) S, ← hst11 cur hcur_lt]
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast_of_lt (stepQ_lt 11 (by decide) _ _)] at hv
      have hny19 : stepQ 19 (Mask.ofFinset S) (Y19 cur).val = (Y19 (cur + 1)).val := by
        have hc : ((stepQ 19 (Mask.ofFinset S) (Y19 cur).val : ℕ) : ZMod 19) = Y19 (cur + 1) := by
          rw [stepQ_spec 19 (Or.inr (Or.inr (Or.inr rfl))),
            maskRes_eq 19 (Or.inr (Or.inr (Or.inr rfl))) S, ← hst19 cur hcur_lt]
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast_of_lt (stepQ_lt 19 (by decide) _ _)] at hv
      have hny3_ne1 : (Y3 (cur + 1)).val ≠ 1 := by
        intro h
        apply hne3 (cur + 1) (by omega)
        rw [← ZMod.natCast_zmod_val (Y3 (cur + 1)), h, Nat.cast_one]
      have hny5_ne1 : (Y5 (cur + 1)).val ≠ 1 := by
        intro h
        apply hne5 (cur + 1) (by omega)
        rw [← ZMod.natCast_zmod_val (Y5 (cur + 1)), h, Nat.cast_one]
      have hny11_ne1 : (Y11 (cur + 1)).val ≠ 1 := by
        intro h
        apply hne11 (cur + 1) (by omega)
        rw [← ZMod.natCast_zmod_val (Y11 (cur + 1)), h, Nat.cast_one]
      have hny19_ne1 : (Y19 (cur + 1)).val ≠ 1 := by
        intro h
        apply hne19 (cur + 1) (by omega)
        rw [← ZMod.natCast_zmod_val (Y19 (cur + 1)), h, Nat.cast_one]
      simp only [canReach, hact_ne_emp, Bool.false_eq_true, ↓reduceIte]
      refine list_any_of_mem (Mask.mem_all (Mask.ofFinset S)) ?_
      simp only [hS_ne_emp, hS_sub_m, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [hny3, hny5, hny11, hny19]
      have hnot1 : (((Y3 (cur + 1)).val == 1 || (Y5 (cur + 1)).val == 1 ||
          (Y11 (cur + 1)).val == 1 || (Y19 (cur + 1)).val == 1) : Bool) = false := by
        simp [hny3_ne1, hny5_ne1, hny11_ne1, hny19_ne1]
      simp only [hnot1, Bool.false_eq_true, ↓reduceIte, Mask.diff_ofFinset]
      let active' : Finset (Fin 5) := active \ S
      have hact'_eq : active' = Finset.univ.filter (fun t : Fin 5 => cur + 1 ≤ u t) := by
        ext t
        simp only [active', S, active, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      have hact'_card : active'.card ≤ f := by
        have hlt : active'.card < active.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          have ht0S : t0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ht0_eq⟩
          have ht0_not : t0 ∉ active' := fun hm => (Finset.mem_sdiff.mp hm).2 ht0S
          exact ht0_not (heq.symm ▸ ht0_act)
        omega
      by_cases hemp' : active' = ∅
      · have hme' : (Mask.ofFinset active').isEmpty = true :=
          (Mask.isEmpty_ofFinset active').mpr hemp'
        have hnone' : ∀ j : ℕ, cur + 1 ≤ j → j < 100 → ∀ t : Fin 5, u t ≠ j := by
          intro j hj1 _ t ht
          have hmem : t ∈ active' := by
            rw [hact'_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
          rw [hemp'] at hmem
          simp at hmem
        have hz3 : Y3 (cur + 1) = 0 :=
          walk_back_zero (Or.inl rfl) (L := 100 - (cur + 1))
            (fun k hk => hstep1_3 (cur + 1 + k) (by omega)
              (hnone' (cur + 1 + k) (by omega) (by omega)))
            (by rw [show cur + 1 + (100 - (cur + 1)) = 100 by omega]; exact hend3)
        have hz5 : Y5 (cur + 1) = 0 :=
          walk_back_zero (Or.inr (Or.inl rfl)) (L := 100 - (cur + 1))
            (fun k hk => hstep1_5 (cur + 1 + k) (by omega)
              (hnone' (cur + 1 + k) (by omega) (by omega)))
            (by rw [show cur + 1 + (100 - (cur + 1)) = 100 by omega]; exact hend5)
        have hz11 : Y11 (cur + 1) = 0 :=
          walk_back_zero (Or.inr (Or.inr (Or.inl rfl))) (L := 100 - (cur + 1))
            (fun k hk => hstep1_11 (cur + 1 + k) (by omega)
              (hnone' (cur + 1 + k) (by omega) (by omega)))
            (by rw [show cur + 1 + (100 - (cur + 1)) = 100 by omega]; exact hend11)
        have hz19 : Y19 (cur + 1) = 0 :=
          walk_back_zero (Or.inr (Or.inr (Or.inr rfl))) (L := 100 - (cur + 1))
            (fun k hk => hstep1_19 (cur + 1 + k) (by omega)
              (hnone' (cur + 1 + k) (by omega) (by omega)))
            (by rw [show cur + 1 + (100 - (cur + 1)) = 100 by omega]; exact hend19)
        simp [hme', hz3, hz5, hz11, hz19]
      · have hme' : (Mask.ofFinset active').isEmpty = false := by
          cases h : (Mask.ofFinset active').isEmpty with
          | false => rfl
          | true => exact absurd ((Mask.isEmpty_ofFinset active').mp h) hemp'
        simp only [hme', Bool.false_eq_true, ↓reduceIte]
        have hne_act' : active'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp'
        have hex_next : ∃ j : ℕ, ∃ t ∈ active', u t = j := by
          obtain ⟨t1, ht1⟩ := hne_act'
          exact ⟨u t1, t1, ht1, rfl⟩
        let j1 : ℕ := Nat.find hex_next
        obtain ⟨t1, ht1_act', ht1_eq⟩ := Nat.find_spec hex_next
        have hj1_ge : cur + 1 ≤ j1 := by
          have ht1' := ht1_act'
          rw [hact'_eq] at ht1'
          have := (Finset.mem_filter.mp ht1').2
          omega
        have hj1_lt : j1 < 100 := by have := hu t1; omega
        have hj1_min : ∀ t ∈ active', j1 ≤ u t := by
          intro t ht
          by_contra hlt
          exact Nat.find_min hex_next (show u t < j1 by omega) ⟨t, ht, rfl⟩
        have hact'_j1 : Finset.univ.filter (fun t : Fin 5 => j1 ≤ u t) = active' := by
          ext t
          constructor
          · intro ht
            have htu : j1 ≤ u t := (Finset.mem_filter.mp ht).2
            rw [hact'_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
          · intro ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hj1_min t ht⟩
        let g : ℕ := j1 - (cur + 1)
        have hgap_none : ∀ k : ℕ, k < g → ∀ t : Fin 5, u t ≠ cur + 1 + k := by
          intro k hk t ht
          have hmem : t ∈ active' := by
            rw [hact'_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
          have := hj1_min t hmem
          omega
        have hrun3 : ∀ k : ℕ, k ≤ g →
            Y3 (cur + 1 + k) = (inv2Nat 3 : ZMod 3) ^ k * Y3 (cur + 1) :=
          walk_run fun k hk => hstep1_3 (cur + 1 + k) (by omega) (hgap_none k hk)
        have hrun5 : ∀ k : ℕ, k ≤ g →
            Y5 (cur + 1 + k) = (inv2Nat 5 : ZMod 5) ^ k * Y5 (cur + 1) :=
          walk_run fun k hk => hstep1_5 (cur + 1 + k) (by omega) (hgap_none k hk)
        have hrun11 : ∀ k : ℕ, k ≤ g →
            Y11 (cur + 1 + k) = (inv2Nat 11 : ZMod 11) ^ k * Y11 (cur + 1) :=
          walk_run fun k hk => hstep1_11 (cur + 1 + k) (by omega) (hgap_none k hk)
        have hrun19 : ∀ k : ℕ, k ≤ g →
            Y19 (cur + 1 + k) = (inv2Nat 19 : ZMod 19) ^ k * Y19 (cur + 1) :=
          walk_run fun k hk => hstep1_19 (cur + 1 + k) (by omega) (hgap_none k hk)
        have hih_j1 :
            canReach f (Mask.ofFinset active') (Y3 j1).val (Y5 j1).val
              (Y11 j1).val (Y19 j1).val = true := by
          have h := ih j1 (by omega) (by rw [hact'_j1]; exact hact'_card)
            (fun _ => ⟨t1, by rw [hact'_j1]; exact ht1_act', ht1_eq⟩)
          rwa [hact'_j1] at h
        have hj1_add : cur + 1 + g = j1 := by omega
        by_cases hall0 :
            ((Y3 (cur + 1)).val == 0 && (Y5 (cur + 1)).val == 0 &&
              (Y11 (cur + 1)).val == 0 && (Y19 (cur + 1)).val == 0) = true
        · rw [if_pos hall0]
          simp only [Bool.and_eq_true, beq_iff_eq] at hall0
          have hz3 : Y3 (cur + 1) = 0 := by
            rw [← ZMod.natCast_zmod_val (Y3 (cur + 1)), hall0.1.1.1, Nat.cast_zero]
          have hz5 : Y5 (cur + 1) = 0 := by
            rw [← ZMod.natCast_zmod_val (Y5 (cur + 1)), hall0.1.1.2, Nat.cast_zero]
          have hz11 : Y11 (cur + 1) = 0 := by
            rw [← ZMod.natCast_zmod_val (Y11 (cur + 1)), hall0.1.2, Nat.cast_zero]
          have hz19 : Y19 (cur + 1) = 0 := by
            rw [← ZMod.natCast_zmod_val (Y19 (cur + 1)), hall0.2, Nat.cast_zero]
          have hj3 : Y3 j1 = 0 := by rw [← hj1_add, hrun3 g le_rfl, hz3, mul_zero]
          have hj5 : Y5 j1 = 0 := by rw [← hj1_add, hrun5 g le_rfl, hz5, mul_zero]
          have hj11 : Y11 j1 = 0 := by rw [← hj1_add, hrun11 g le_rfl, hz11, mul_zero]
          have hj19 : Y19 j1 = 0 := by rw [← hj1_add, hrun19 g le_rfl, hz19, mul_zero]
          simpa [hj3, hj5, hj11, hj19] using hih_j1
        · rw [if_neg hall0]
          have hsome_ne0 :
              (Y3 (cur + 1)).val ≠ 0 ∨ (Y5 (cur + 1)).val ≠ 0 ∨
                (Y11 (cur + 1)).val ≠ 0 ∨ (Y19 (cur + 1)).val ≠ 0 := by
            by_contra h
            push_neg at h
            exact hall0 (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2])
          have hg3 : (Y3 (cur + 1)).val ≠ 0 → g ≤ dlog3 (Y3 (cur + 1)).val - 1 ∧ g ≤ 18 := by
            intro hnz
            have hy0 : Y3 (cur + 1) ≠ 0 := fun h => hnz (by rw [h]; rfl)
            obtain ⟨hpos, hle18, hhit1⟩ := dlog3_spec (Y3 (cur + 1)) hy0 (hne3 (cur + 1) (by omega))
            have hlt : g < dlog3 (Y3 (cur + 1)).val := by
              by_contra hge
              have hdle : dlog3 (Y3 (cur + 1)).val ≤ g := by omega
              have h1 := hrun3 (dlog3 (Y3 (cur + 1)).val) hdle
              rw [hhit1] at h1
              exact hne3 (cur + 1 + dlog3 (Y3 (cur + 1)).val) (by omega) h1
            omega
          have hg5 : (Y5 (cur + 1)).val ≠ 0 → g ≤ dlog5 (Y5 (cur + 1)).val - 1 ∧ g ≤ 18 := by
            intro hnz
            have hy0 : Y5 (cur + 1) ≠ 0 := fun h => hnz (by rw [h]; rfl)
            obtain ⟨hpos, hle18, hhit1⟩ := dlog5_spec (Y5 (cur + 1)) hy0 (hne5 (cur + 1) (by omega))
            have hlt : g < dlog5 (Y5 (cur + 1)).val := by
              by_contra hge
              have hdle : dlog5 (Y5 (cur + 1)).val ≤ g := by omega
              have h1 := hrun5 (dlog5 (Y5 (cur + 1)).val) hdle
              rw [hhit1] at h1
              exact hne5 (cur + 1 + dlog5 (Y5 (cur + 1)).val) (by omega) h1
            omega
          have hg11 : (Y11 (cur + 1)).val ≠ 0 → g ≤ dlog11 (Y11 (cur + 1)).val - 1 ∧ g ≤ 18 := by
            intro hnz
            have hy0 : Y11 (cur + 1) ≠ 0 := fun h => hnz (by rw [h]; rfl)
            obtain ⟨hpos, hle18, hhit1⟩ :=
              dlog11_spec (Y11 (cur + 1)) hy0 (hne11 (cur + 1) (by omega))
            have hlt : g < dlog11 (Y11 (cur + 1)).val := by
              by_contra hge
              have hdle : dlog11 (Y11 (cur + 1)).val ≤ g := by omega
              have h1 := hrun11 (dlog11 (Y11 (cur + 1)).val) hdle
              rw [hhit1] at h1
              exact hne11 (cur + 1 + dlog11 (Y11 (cur + 1)).val) (by omega) h1
            omega
          have hg19 : (Y19 (cur + 1)).val ≠ 0 → g ≤ dlog19 (Y19 (cur + 1)).val - 1 ∧ g ≤ 18 := by
            intro hnz
            have hy0 : Y19 (cur + 1) ≠ 0 := fun h => hnz (by rw [h]; rfl)
            obtain ⟨hpos, hle18, hhit1⟩ :=
              dlog19_spec (Y19 (cur + 1)) hy0 (hne19 (cur + 1) (by omega))
            have hlt : g < dlog19 (Y19 (cur + 1)).val := by
              by_contra hge
              have hdle : dlog19 (Y19 (cur + 1)).val ≤ g := by omega
              have h1 := hrun19 (dlog19 (Y19 (cur + 1)).val) hdle
              rw [hhit1] at h1
              exact hne19 (cur + 1 + dlog19 (Y19 (cur + 1)).val) (by omega) h1
            omega
          have hg18 : g ≤ 18 := by
            rcases hsome_ne0 with h | h | h | h
            · exact (hg3 h).2
            · exact (hg5 h).2
            · exact (hg11 h).2
            · exact (hg19 h).2
          have hg_le_ub : g ≤ gapUB (Y3 (cur + 1)).val (Y5 (cur + 1)).val
              (Y11 (cur + 1)).val (Y19 (cur + 1)).val := by
            unfold gapUB
            refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
            · by_cases h : (Y3 (cur + 1)).val = 0
              · simp [h, hg18]
              · simp [h, (hg3 h).1]
            · by_cases h : (Y5 (cur + 1)).val = 0
              · simp [h, hg18]
              · simp [h, (hg5 h).1]
            · by_cases h : (Y11 (cur + 1)).val = 0
              · simp [h, hg18]
              · simp [h, (hg11 h).1]
            · by_cases h : (Y19 (cur + 1)).val = 0
              · simp [h, hg18]
              · simp [h, (hg19 h).1]
          have hmem_g : g ∈ List.range (gapUB (Y3 (cur + 1)).val (Y5 (cur + 1)).val
              (Y11 (cur + 1)).val (Y19 (cur + 1)).val + 1) :=
            List.mem_range.mpr (by omega)
          refine list_any_of_mem hmem_g ?_
          have hs3 : shiftQ 3 (Y3 (cur + 1)).val g = (Y3 j1).val := by
            have hc : (shiftQ 3 (Y3 (cur + 1)).val g : ZMod 3) = Y3 j1 := by
              rw [shiftQ_spec, ZMod.natCast_zmod_val, ← hrun3 g le_rfl, hj1_add]
            have hv := congrArg ZMod.val hc
            rwa [ZMod.val_natCast_of_lt (shiftQ_lt 3 (by decide) _ _)] at hv
          have hs5 : shiftQ 5 (Y5 (cur + 1)).val g = (Y5 j1).val := by
            have hc : (shiftQ 5 (Y5 (cur + 1)).val g : ZMod 5) = Y5 j1 := by
              rw [shiftQ_spec, ZMod.natCast_zmod_val, ← hrun5 g le_rfl, hj1_add]
            have hv := congrArg ZMod.val hc
            rwa [ZMod.val_natCast_of_lt (shiftQ_lt 5 (by decide) _ _)] at hv
          have hs11 : shiftQ 11 (Y11 (cur + 1)).val g = (Y11 j1).val := by
            have hc : (shiftQ 11 (Y11 (cur + 1)).val g : ZMod 11) = Y11 j1 := by
              rw [shiftQ_spec, ZMod.natCast_zmod_val, ← hrun11 g le_rfl, hj1_add]
            have hv := congrArg ZMod.val hc
            rwa [ZMod.val_natCast_of_lt (shiftQ_lt 11 (by decide) _ _)] at hv
          have hs19 : shiftQ 19 (Y19 (cur + 1)).val g = (Y19 j1).val := by
            have hc : (shiftQ 19 (Y19 (cur + 1)).val g : ZMod 19) = Y19 j1 := by
              rw [shiftQ_spec, ZMod.natCast_zmod_val, ← hrun19 g le_rfl, hj1_add]
            have hv := congrArg ZMod.val hc
            rwa [ZMod.val_natCast_of_lt (shiftQ_lt 19 (by decide) _ _)] at hv
          rw [hs3, hs5, hs11, hs19]
          exact hih_j1

private lemma extract_walk (q : ℕ) (hq : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19)
    (d : Fin 119 → ℕ) (pos : Fin 5 → Fin 119)
    (hd_eq : ∀ i : Fin 119, d i = ∏ t ∈ Finset.univ.filter (fun t : Fin 5 => pos t = i), P t)
    (c : ℕ) (hc : c < 6) (hgap : ∀ t : Fin 5, (pos t).val / 19 ≠ c)
    (x : Fin 119 → ZMod q) (hx0 : ∀ i : Fin 119, x i ≠ 0)
    (hxrec : ∀ i : Fin 119, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i) :
    let origin : Fin 119 := ⟨19 * c + 19, by omega⟩
    let u : Fin 5 → ℕ := fun t => (pos t - origin).val
    let Y : ℕ → ZMod q := fun j => x (origin + (j : Fin 119)) + 1
    Y 0 = 0 ∧ Y 100 = 0 ∧ (∀ j : ℕ, Y j ≠ 1) ∧
      (∀ j : ℕ, j < 100 →
        Y (j + 1) = (inv2Nat q : ZMod q) *
          (((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod q) * Y j -
            ((∏ t ∈ Finset.univ.filter (fun t : Fin 5 => u t = j), P t : ℕ) : ZMod q) + 1)) := by
  intro origin u Y
  let startGap : Fin 119 := ⟨19 * c, by omega⟩
  have h2inv : (2 : ZMod q) * (inv2Nat q : ZMod q) = 1 := two_mul_inv2 q hq
  have hy_ne1 : ∀ i : Fin 119, x i + 1 ≠ 1 := fun i h => hx0 i (by linear_combination h)
  have hy_step : ∀ i : Fin 119,
      x (i + 1) + 1 = (inv2Nat q : ZMod q) * ((d i : ZMod q) * (x i + 1) - (d i : ZMod q) + 1) := by
    intro i
    have h2y : 2 * (x (i + 1) + 1) = (d i : ZMod q) * (x i + 1) - (d i : ZMod q) + 1 := by
      linear_combination hxrec i
    calc
      x (i + 1) + 1 = 1 * (x (i + 1) + 1) := (one_mul _).symm
      _ = ((inv2Nat q : ZMod q) * 2) * (x (i + 1) + 1) := by rw [mul_comm, h2inv]
      _ = (inv2Nat q : ZMod q) * (2 * (x (i + 1) + 1)) := by ring
      _ = (inv2Nat q : ZMod q) * ((d i : ZMod q) * (x i + 1) - (d i : ZMod q) + 1) := by rw [h2y]
  have hd_gap : ∀ k : ℕ, k < 19 → d (startGap + (k : Fin 119)) = 1 := by
    intro k hk
    rw [hd_eq]
    have hemp : Finset.univ.filter (fun t : Fin 5 => pos t = startGap + (k : Fin 119)) = ∅ := by
      ext t
      have hnot : t ∉ (∅ : Finset (Fin 5)) := by simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnot, iff_false]
      intro hpt
      have hval : (startGap + (k : Fin 119)).val = 19 * c + k := by
        rw [Fin.val_add, Fin.val_natCast]
        dsimp only [startGap]
        omega
      have hdiv : (pos t).val / 19 = c := by
        rw [hpt, hval]
        omega
      exact hgap t hdiv
    rw [hemp, Finset.prod_empty]
  let Z : ℕ → ZMod q := fun k => x (startGap + (k : Fin 119)) + 1
  have hZ_step : ∀ k : ℕ, k < 19 → Z (k + 1) = (inv2Nat q : ZMod q) * Z k := by
    intro k hk
    dsimp only [Z]
    have hadd : startGap + ((k + 1 : ℕ) : Fin 119) = startGap + (k : Fin 119) + 1 := by
      push_cast; ring
    rw [hadd, hy_step, hd_gap k hk, Nat.cast_one]
    ring
  have hZ_run : ∀ k : ℕ, k ≤ 19 → Z k = (inv2Nat q : ZMod q) ^ k * Z 0 :=
    walk_const_gap hq (a := 0) (by simpa using hZ_step)
  have hZ0 : Z 0 = 0 := by
    by_contra hnz
    obtain ⟨k, hhit⟩ := hit_one_gap q hq (Z 0) hnz
    have h1 := hZ_run k.val (by have := k.isLt; omega)
    rw [hhit] at h1
    exact hy_ne1 (startGap + (k.val : Fin 119)) h1
  have hZ19 : Z 19 = 0 := by rw [hZ_run 19 le_rfl, hZ0, mul_zero]
  have horig_eq : startGap + ((19 : ℕ) : Fin 119) = origin := by
    ext
    rw [Fin.val_add, Fin.val_natCast]
    dsimp only [startGap, origin]
    omega
  have h100_eq : origin + ((100 : ℕ) : Fin 119) = startGap := by
    ext
    rw [Fin.val_add, Fin.val_natCast]
    dsimp only [startGap, origin]
    omega
  have hY0 : Y 0 = 0 := by
    dsimp only [Y]
    rw [Nat.cast_zero, add_zero, ← horig_eq]
    exact hZ19
  have hY100 : Y 100 = 0 := by
    dsimp only [Y]
    rw [h100_eq]
    simpa [Z] using hZ0
  refine ⟨hY0, hY100, fun j => hy_ne1 _, fun j hj => ?_⟩
  have hfilt : Finset.univ.filter (fun t : Fin 5 => pos t = origin + (j : Fin 119)) =
      Finset.univ.filter (fun t : Fin 5 => u t = j) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
    constructor
    · intro h
      rw [h, show origin + (j : Fin 119) - origin = (j : Fin 119) by ring, Fin.val_natCast]
      omega
    · intro h
      have heq : pos t - origin = (j : Fin 119) := by
        ext
        rw [h, Fin.val_natCast]
        omega
      calc
        pos t = origin + (pos t - origin) := by ring
        _ = origin + (j : Fin 119) := by rw [heq]
  have hadd : origin + ((j + 1 : ℕ) : Fin 119) = origin + (j : Fin 119) + 1 := by
    push_cast; ring
  dsimp only [Y]
  rw [hadd, hy_step, hd_eq, hfilt]

private theorem main_H1 :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2.H1 := by
  intro d hd_prod hwalks
  obtain ⟨pos, hd_eq⟩ := exists_pos_assignment hd_prod
  let blk : Fin 5 → ℕ := fun t => (pos t).val / 19
  have hcard : ((Finset.univ : Finset (Fin 5)).image blk).card < (Finset.range 6).card := by
    have h1 : ((Finset.univ : Finset (Fin 5)).image blk).card ≤
        (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at h1 ⊢
    omega
  have hnot_sub : ¬ Finset.range 6 ⊆ (Finset.univ : Finset (Fin 5)).image blk :=
    fun hsub => (Finset.card_le_card hsub).not_gt hcard
  obtain ⟨c, hc_mem, hc_not⟩ := Finset.not_subset.mp hnot_sub
  have hc : c < 6 := Finset.mem_range.mp hc_mem
  have hgap : ∀ t : Fin 5, (pos t).val / 19 ≠ c := fun t ht =>
    hc_not (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
  let origin : Fin 119 := ⟨19 * c + 19, by omega⟩
  let u : Fin 5 → ℕ := fun t => (pos t - origin).val
  have hu : ∀ t : Fin 5, u t < 100 := by
    intro t
    by_contra hge
    let r : ℕ := u t - 100
    have hr19 : r < 19 := by
      have hlt : (pos t - origin).val < 119 := (pos t - origin).isLt
      dsimp only [u, r] at hge ⊢
      omega
    have hval_pos : (pos t).val = 19 * c + r := by
      have hsum : pos t = origin + (pos t - origin) := by ring
      have hv := congrArg Fin.val hsum
      rw [Fin.val_add] at hv
      dsimp only [origin, u, r] at hv hge ⊢
      omega
    have hdiv : (pos t).val / 19 = c := by rw [hval_pos]; omega
    exact hgap t hdiv
  obtain ⟨x3, hx3_0, hx3_rec⟩ := hwalks 3 (by decide)
  obtain ⟨x5, hx5_0, hx5_rec⟩ := hwalks 5 (by decide)
  obtain ⟨x11, hx11_0, hx11_rec⟩ := hwalks 11 (by decide)
  obtain ⟨x19, hx19_0, hx19_rec⟩ := hwalks 19 (by decide)
  obtain ⟨hY3_0, hY3_100, hY3_ne1, hY3_st⟩ :=
    extract_walk 3 (Or.inl rfl) d pos hd_eq c hc hgap x3 hx3_0 hx3_rec
  obtain ⟨hY5_0, hY5_100, hY5_ne1, hY5_st⟩ :=
    extract_walk 5 (Or.inr (Or.inl rfl)) d pos hd_eq c hc hgap x5 hx5_0 hx5_rec
  obtain ⟨hY11_0, hY11_100, hY11_ne1, hY11_st⟩ :=
    extract_walk 11 (Or.inr (Or.inr (Or.inl rfl))) d pos hd_eq c hc hgap x11 hx11_0 hx11_rec
  obtain ⟨hY19_0, hY19_100, hY19_ne1, hY19_st⟩ :=
    extract_walk 19 (Or.inr (Or.inr (Or.inr rfl))) d pos hd_eq c hc hgap x19 hx19_0 hx19_rec
  let Y3 : ℕ → ZMod 3 := fun j => x3 (origin + (j : Fin 119)) + 1
  let Y5 : ℕ → ZMod 5 := fun j => x5 (origin + (j : Fin 119)) + 1
  let Y11 : ℕ → ZMod 11 := fun j => x11 (origin + (j : Fin 119)) + 1
  let Y19 : ℕ → ZMod 19 := fun j => x19 (origin + (j : Fin 119)) + 1
  have hex0 : ∃ j : ℕ, ∃ t : Fin 5, u t = j := ⟨u 0, 0, rfl⟩
  let j0 : ℕ := Nat.find hex0
  obtain ⟨t0, ht0_eq⟩ := Nat.find_spec hex0
  have hj0_lt : j0 < 100 := by have := hu t0; omega
  have hj0_min : ∀ t : Fin 5, j0 ≤ u t := by
    intro t
    by_contra hlt
    exact Nat.find_min hex0 (show u t < j0 by omega) ⟨t, rfl⟩
  have hpre_none : ∀ k : ℕ, k < j0 → ∀ t : Fin 5, u t ≠ k := by
    intro k hk t ht
    have := hj0_min t
    omega
  have hY3_j0 : Y3 j0 = 0 := by
    have hrun := walk_run (Y := Y3) (a := 0) (L := j0) (fun k hk => by
      have hemp : Finset.univ.filter (fun t : Fin 5 => u t = k) = ∅ := by
        ext t; simp [hpre_none k hk t]
      have hs := hY3_st k (by omega)
      rw [hemp, Finset.prod_empty, Nat.cast_one] at hs
      rw [zero_add, hs]
      ring) j0 le_rfl
    simpa [hY3_0] using hrun
  have hY5_j0 : Y5 j0 = 0 := by
    have hrun := walk_run (Y := Y5) (a := 0) (L := j0) (fun k hk => by
      have hemp : Finset.univ.filter (fun t : Fin 5 => u t = k) = ∅ := by
        ext t; simp [hpre_none k hk t]
      have hs := hY5_st k (by omega)
      rw [hemp, Finset.prod_empty, Nat.cast_one] at hs
      rw [zero_add, hs]
      ring) j0 le_rfl
    simpa [hY5_0] using hrun
  have hY11_j0 : Y11 j0 = 0 := by
    have hrun := walk_run (Y := Y11) (a := 0) (L := j0) (fun k hk => by
      have hemp : Finset.univ.filter (fun t : Fin 5 => u t = k) = ∅ := by
        ext t; simp [hpre_none k hk t]
      have hs := hY11_st k (by omega)
      rw [hemp, Finset.prod_empty, Nat.cast_one] at hs
      rw [zero_add, hs]
      ring) j0 le_rfl
    simpa [hY11_0] using hrun
  have hY19_j0 : Y19 j0 = 0 := by
    have hrun := walk_run (Y := Y19) (a := 0) (L := j0) (fun k hk => by
      have hemp : Finset.univ.filter (fun t : Fin 5 => u t = k) = ∅ := by
        ext t; simp [hpre_none k hk t]
      have hs := hY19_st k (by omega)
      rw [hemp, Finset.prod_empty, Nat.cast_one] at hs
      rw [zero_add, hs]
      ring) j0 le_rfl
    simpa [hY19_0] using hrun
  have hact0 : Finset.univ.filter (fun t : Fin 5 => j0 ≤ u t) = Finset.univ := by
    ext t
    simp [hj0_min t]
  have htrue := canReach_sound u hu Y3 Y5 Y11 Y19
    (fun j _ => hY3_ne1 j) (fun j _ => hY5_ne1 j)
    (fun j _ => hY11_ne1 j) (fun j _ => hY19_ne1 j)
    hY3_100 hY5_100 hY11_100 hY19_100
    hY3_st hY5_st hY11_st hY19_st
    5 j0 (by omega) (by rw [hact0]; simp) (fun _ => ⟨t0, by rw [hact0]; exact Finset.mem_univ t0, ht0_eq⟩)
  rw [hact0, Mask.ofFinset_univ, hY3_j0, hY5_j0, hY11_j0, hY19_j0] at htrue
  change canReach 5 Mask.full 0 0 0 0 = true at htrue
  rw [canReach_init_false] at htrue
  cases htrue

end OeisA245211R2H1

theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2.H1 :=
  OeisA245211R2H1.main_H1
