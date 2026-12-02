import OMAReductions.R_OeisA253187_conjecture_2_R2

/-!
# Local Solubility Modulo Every Positive Modulus (`OeisA253187.conjecture_2.R2.H1`)

We prove that for every pair `(k, m) ∈ OeisA253187.cPairs`, every `n : ℕ`, and every modulus
`q > 0`, the doubled polygonal sum congruence
`F k x + F k y + F m z ≡ 2 * n [ZMOD q]`
has an integer solution `(x, y, z) : ℤ × ℤ × ℤ`, where `F r x = (r - 2) * x^2 - (r - 4) * x`.

Proof outline:
1. Reduce arbitrary `q > 0` to prime powers `q = p ^ e` (`e ≥ 1`) by strong induction using
   `ordProj[p] q * ordCompl[p] q = q` and Bézout CRT combination.
2. Prove one-variable quadratic Hensel lifting (`hensel_quad`): any root modulo `p` with
   derivative not divisible by `p` lifts to a root modulo `p ^ (k + 1)` for all `k`.
3. For every `(k, m) ∈ cPairs`, at least one of `k, m` is odd:
   - At `p = 2`, `(0, 0, 0)` solves the congruence mod `2` (since the RHS `2 * n` is even)
     with odd derivative in the odd-order variable, lifting to all `2 ^ e`.
   - At any odd prime `p` dividing `k - 2` (resp. `m - 2`), `(n, 0, 0)` (resp. `(0, 0, n)`)
     solves the congruence mod `p` with derivative `≡ 2 ≢ 0 (mod p)`, lifting to all `p ^ e`.
   - At any odd prime `p` dividing neither `k - 2` nor `m - 2`, completing the square in
     `ZMod p` turns the congruence into `u ^ 2 + v ^ 2 = dOf w`, solved via `ZMod.sq_add_sq`
     at `w = 0` (when `dOf 0 ≠ 0`, yielding `u ≠ 0 ∨ v ≠ 0`) or `w = 1` (when `dOf 0 = 0`,
     yielding nonzero `z`-derivative `1`), lifting to all `p ^ e`.
-/

namespace OMA.OeisA253187_R2_H1

private def polyF (r : ℕ) (x : ℤ) : ℤ :=
  ((r : ℤ) - 2) * x ^ 2 - ((r : ℤ) - 4) * x

private lemma coprime_mul_dvd_int {a b : ℕ} (hcop : Nat.Coprime a b) {z : ℤ}
    (ha : (a : ℤ) ∣ z) (hb : (b : ℤ) ∣ z) : ((a * b : ℕ) : ℤ) ∣ z := by
  obtain ⟨za, hza⟩ := ha
  obtain ⟨zb, hzb⟩ := hb
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  refine ⟨zb * Nat.gcdA a b + za * Nat.gcdB a b, ?_⟩
  push_cast
  calc
    z = z * 1 := (mul_one z).symm
    _ = z * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by rw [← hbez]
    _ = z * ((a : ℤ) * Nat.gcdA a b) + z * ((b : ℤ) * Nat.gcdB a b) := by ring
    _ = ((b : ℤ) * zb) * ((a : ℤ) * Nat.gcdA a b) +
          ((a : ℤ) * za) * ((b : ℤ) * Nat.gcdB a b) := by rw [← hzb, ← hza]
    _ = (a : ℤ) * (b : ℤ) * (zb * Nat.gcdA a b + za * Nat.gcdB a b) := by ring

private lemma polyF_sub_dvd_of_sub_dvd (r : ℕ) {m x y : ℤ} (h : m ∣ x - y) :
    m ∣ polyF r x - polyF r y := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t * (((r : ℤ) - 2) * (x + y) - ((r : ℤ) - 4)), ?_⟩
  have hx : x = y + m * t := by linarith
  dsimp [polyF]
  rw [hx]
  ring

private lemma crt_combine {a b : ℕ} (hcop : Nat.Coprime a b) (k m : ℕ) (t : ℤ)
    (h1 : ∃ x y z : ℤ, (a : ℤ) ∣ polyF k x + polyF k y + polyF m z - t)
    (h2 : ∃ x y z : ℤ, (b : ℤ) ∣ polyF k x + polyF k y + polyF m z - t) :
    ∃ x y z : ℤ, ((a * b : ℕ) : ℤ) ∣ polyF k x + polyF k y + polyF m z - t := by
  obtain ⟨x1, y1, z1, h1'⟩ := h1
  obtain ⟨x2, y2, z2, h2'⟩ := h2
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  let u : ℤ := (a : ℤ) * Nat.gcdA a b
  let v : ℤ := (b : ℤ) * Nat.gcdB a b
  have huv : u + v = 1 := hbez.symm
  have hcomb_a : ∀ w1 w2 : ℤ, (a : ℤ) ∣ (w1 * v + w2 * u) - w1 := by
    intro w1 w2
    refine ⟨(w2 - w1) * Nat.gcdA a b, ?_⟩
    have hv : v = 1 - (a : ℤ) * Nat.gcdA a b := by
      dsimp [u] at huv
      linarith
    rw [hv]
    dsimp [u]
    ring
  have hcomb_b : ∀ w1 w2 : ℤ, (b : ℤ) ∣ (w1 * v + w2 * u) - w2 := by
    intro w1 w2
    refine ⟨(w1 - w2) * Nat.gcdB a b, ?_⟩
    have hu : u = 1 - (b : ℤ) * Nat.gcdB a b := by
      dsimp [v] at huv
      linarith
    rw [hu]
    dsimp [v]
    ring
  let x : ℤ := x1 * v + x2 * u
  let y : ℤ := y1 * v + y2 * u
  let z : ℤ := z1 * v + z2 * u
  have hda : (a : ℤ) ∣ polyF k x + polyF k y + polyF m z - t := by
    have hdiff : (a : ℤ) ∣
        (polyF k x - polyF k x1) + (polyF k y - polyF k y1) + (polyF m z - polyF m z1) :=
      dvd_add (dvd_add (polyF_sub_dvd_of_sub_dvd k (hcomb_a x1 x2))
        (polyF_sub_dvd_of_sub_dvd k (hcomb_a y1 y2)))
        (polyF_sub_dvd_of_sub_dvd m (hcomb_a z1 z2))
    have hsum := dvd_add hdiff h1'
    have heq :
        ((polyF k x - polyF k x1) + (polyF k y - polyF k y1) + (polyF m z - polyF m z1)) +
          (polyF k x1 + polyF k y1 + polyF m z1 - t) =
        polyF k x + polyF k y + polyF m z - t := by ring
    rwa [heq] at hsum
  have hdb : (b : ℤ) ∣ polyF k x + polyF k y + polyF m z - t := by
    have hdiff : (b : ℤ) ∣
        (polyF k x - polyF k x2) + (polyF k y - polyF k y2) + (polyF m z - polyF m z2) :=
      dvd_add (dvd_add (polyF_sub_dvd_of_sub_dvd k (hcomb_b x1 x2))
        (polyF_sub_dvd_of_sub_dvd k (hcomb_b y1 y2)))
        (polyF_sub_dvd_of_sub_dvd m (hcomb_b z1 z2))
    have hsum := dvd_add hdiff h2'
    have heq :
        ((polyF k x - polyF k x2) + (polyF k y - polyF k y2) + (polyF m z - polyF m z2)) +
          (polyF k x2 + polyF k y2 + polyF m z2 - t) =
        polyF k x + polyF k y + polyF m z - t := by ring
    rwa [heq] at hsum
  exact ⟨x, y, z, coprime_mul_dvd_int hcop hda hdb⟩

private lemma exists_inv_mod_prime {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) :
    ∃ u v : ℤ, d * u = 1 + (p : ℤ) * v := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h0
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)
  let uNat : ℕ := (d : ZMod p)⁻¹.val
  have hprod : ((d * (uNat : ℤ) - 1 : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    dsimp only [uNat]
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hd0, sub_self]
  have hdvd : (p : ℤ) ∣ d * (uNat : ℤ) - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (d * (uNat : ℤ) - 1) p).mp hprod
  obtain ⟨v, hv⟩ := hdvd
  exact ⟨(uNat : ℤ), v, by linarith⟩

private lemma hensel_quad (p : ℕ) (hp : p.Prime) (a b c : ℤ)
    (h0 : ∃ x₀ : ℤ, (p : ℤ) ∣ a * x₀ ^ 2 + b * x₀ - c ∧ ¬ (p : ℤ) ∣ 2 * a * x₀ + b) :
    ∀ k : ℕ, ∃ x : ℤ, (p : ℤ) ^ (k + 1) ∣ a * x ^ 2 + b * x - c ∧ ¬ (p : ℤ) ∣ 2 * a * x + b := by
  intro k
  induction k with
  | zero =>
    obtain ⟨x₀, hx1, hx2⟩ := h0
    exact ⟨x₀, by simpa only [zero_add, pow_one] using hx1, hx2⟩
  | succ k ih =>
    obtain ⟨x, ⟨q, hq⟩, hderiv⟩ := ih
    obtain ⟨u, v, huv⟩ := exists_inv_mod_prime hp hderiv
    let t : ℤ := -q * u
    let x' : ℤ := x + t * (p : ℤ) ^ (k + 1)
    refine ⟨x', ?_, ?_⟩
    · refine ⟨-q * v + a * t ^ 2 * (p : ℤ) ^ k, ?_⟩
      have h1 : a * x' ^ 2 + b * x' - c =
          (a * x ^ 2 + b * x - c) +
            t * (2 * a * x + b) * (p : ℤ) ^ (k + 1) +
            a * t ^ 2 * ((p : ℤ) ^ (k + 1)) ^ 2 := by
        dsimp [x']
        ring
      have h2 : t * (2 * a * x + b) = -q - q * (p : ℤ) * v := by
        dsimp [t]
        calc
          -q * u * (2 * a * x + b) = -q * ((2 * a * x + b) * u) := by ring
          _ = -q * (1 + (p : ℤ) * v) := by rw [huv]
          _ = -q - q * (p : ℤ) * v := by ring
      have hpow1 : (p : ℤ) ^ (k + 1 + 1) = (p : ℤ) ^ (k + 1) * (p : ℤ) := by
        rw [pow_succ]
      have hpow2 : ((p : ℤ) ^ (k + 1)) ^ 2 = (p : ℤ) ^ (k + 1 + 1) * (p : ℤ) ^ k := by
        rw [hpow1]
        have hpk : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * (p : ℤ) := by rw [pow_succ]
        rw [hpk]
        ring
      rw [h1, hq, h2, hpow2, hpow1]
      ring
    · intro hdiv'
      apply hderiv
      have hdiff : 2 * a * x' + b - (2 * a * x + b) =
          (p : ℤ) * (2 * a * t * (p : ℤ) ^ k) := by
        dsimp [x']
        rw [pow_succ]
        ring
      have hd : (p : ℤ) ∣ 2 * a * x' + b - (2 * a * x + b) :=
        ⟨2 * a * t * (p : ℤ) ^ k, hdiff⟩
      have hsub := dvd_sub hdiv' hd
      have heq : (2 * a * x' + b) - (2 * a * x' + b - (2 * a * x + b)) = 2 * a * x + b := by
        ring
      rwa [heq] at hsub

private lemma not_dvd_two_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ((p : ℤ) ∣ (2 : ℤ)) := by
  intro hdvd
  have hz : ((2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mpr hdvd
  rw [Int.cast_ofNat] at hz
  have hnat : ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat]
    exact hz
  have hpdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hnat
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hpdvd
  have hge : 2 ≤ p := hp.two_le
  omega

private lemma lift_x (p : ℕ) (hp : p.Prime) (k m : ℕ) (t x₀ y₀ z₀ : ℤ) (e' : ℕ)
    (h1 : (p : ℤ) ∣ polyF k x₀ + polyF k y₀ + polyF m z₀ - t)
    (h2 : ¬ (p : ℤ) ∣ 2 * ((k : ℤ) - 2) * x₀ + (-((k : ℤ) - 4))) :
    ∃ x y z : ℤ, (p : ℤ) ^ (e' + 1) ∣ polyF k x + polyF k y + polyF m z - t := by
  have h0 : ∃ x : ℤ,
      (p : ℤ) ∣ ((k : ℤ) - 2) * x ^ 2 + (-((k : ℤ) - 4)) * x - (t - polyF k y₀ - polyF m z₀) ∧
      ¬ (p : ℤ) ∣ 2 * ((k : ℤ) - 2) * x + (-((k : ℤ) - 4)) := by
    refine ⟨x₀, ?_, h2⟩
    have heq : ((k : ℤ) - 2) * x₀ ^ 2 + (-((k : ℤ) - 4)) * x₀ - (t - polyF k y₀ - polyF m z₀) =
        polyF k x₀ + polyF k y₀ + polyF m z₀ - t := by
      dsimp [polyF]
      ring
    rwa [heq]
  obtain ⟨x, hx, _⟩ := hensel_quad p hp ((k : ℤ) - 2) (-((k : ℤ) - 4))
    (t - polyF k y₀ - polyF m z₀) h0 e'
  refine ⟨x, y₀, z₀, ?_⟩
  have heq : polyF k x + polyF k y₀ + polyF m z₀ - t =
      ((k : ℤ) - 2) * x ^ 2 + (-((k : ℤ) - 4)) * x - (t - polyF k y₀ - polyF m z₀) := by
    dsimp [polyF]
    ring
  rwa [heq]

private lemma lift_y (p : ℕ) (hp : p.Prime) (k m : ℕ) (t x₀ y₀ z₀ : ℤ) (e' : ℕ)
    (h1 : (p : ℤ) ∣ polyF k x₀ + polyF k y₀ + polyF m z₀ - t)
    (h2 : ¬ (p : ℤ) ∣ 2 * ((k : ℤ) - 2) * y₀ + (-((k : ℤ) - 4))) :
    ∃ x y z : ℤ, (p : ℤ) ^ (e' + 1) ∣ polyF k x + polyF k y + polyF m z - t := by
  have h1' : (p : ℤ) ∣ polyF k y₀ + polyF k x₀ + polyF m z₀ - t := by
    have heq : polyF k y₀ + polyF k x₀ + polyF m z₀ - t =
        polyF k x₀ + polyF k y₀ + polyF m z₀ - t := by ring
    rwa [heq]
  obtain ⟨y, x, z, hxyz⟩ := lift_x p hp k m t y₀ x₀ z₀ e' h1' h2
  refine ⟨x, y, z, ?_⟩
  have heq : polyF k x + polyF k y + polyF m z - t =
      polyF k y + polyF k x + polyF m z - t := by ring
  rwa [heq]

private lemma lift_z (p : ℕ) (hp : p.Prime) (k m : ℕ) (t x₀ y₀ z₀ : ℤ) (e' : ℕ)
    (h1 : (p : ℤ) ∣ polyF k x₀ + polyF k y₀ + polyF m z₀ - t)
    (h2 : ¬ (p : ℤ) ∣ 2 * ((m : ℤ) - 2) * z₀ + (-((m : ℤ) - 4))) :
    ∃ x y z : ℤ, (p : ℤ) ^ (e' + 1) ∣ polyF k x + polyF k y + polyF m z - t := by
  have h0 : ∃ z : ℤ,
      (p : ℤ) ∣ ((m : ℤ) - 2) * z ^ 2 + (-((m : ℤ) - 4)) * z - (t - polyF k x₀ - polyF k y₀) ∧
      ¬ (p : ℤ) ∣ 2 * ((m : ℤ) - 2) * z + (-((m : ℤ) - 4)) := by
    refine ⟨z₀, ?_, h2⟩
    have heq : ((m : ℤ) - 2) * z₀ ^ 2 + (-((m : ℤ) - 4)) * z₀ - (t - polyF k x₀ - polyF k y₀) =
        polyF k x₀ + polyF k y₀ + polyF m z₀ - t := by
      dsimp [polyF]
      ring
    rwa [heq]
  obtain ⟨z, hz, _⟩ := hensel_quad p hp ((m : ℤ) - 2) (-((m : ℤ) - 4))
    (t - polyF k x₀ - polyF k y₀) h0 e'
  refine ⟨x₀, y₀, z, ?_⟩
  have heq : polyF k x₀ + polyF k y₀ + polyF m z - t =
      ((m : ℤ) - 2) * z ^ 2 + (-((m : ℤ) - 4)) * z - (t - polyF k x₀ - polyF k y₀) := by
    dsimp [polyF]
    ring
  rwa [heq]

private lemma cast_polyF (r : ℕ) (x : ℤ) (p : ℕ) :
    ((polyF r x : ℤ) : ZMod p) =
      ((r : ZMod p) - 2) * (x : ZMod p) ^ 2 - ((r : ZMod p) - 4) * (x : ZMod p) := by
  dsimp [polyF]
  push_cast
  ring

private lemma cast_deriv (r : ℕ) (x : ℤ) (p : ℕ) :
    ((2 * ((r : ℤ) - 2) * x + (-((r : ℤ) - 4)) : ℤ) : ZMod p) =
      2 * ((r : ZMod p) - 2) * (x : ZMod p) - ((r : ZMod p) - 4) := by
  push_cast
  ring

private lemma solve_prime_pow (k m : ℕ) (hodd : k % 2 = 1 ∨ m % 2 = 1) (n : ℕ)
    (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) :
    ∃ x y z : ℤ, ((p ^ e : ℕ) : ℤ) ∣ polyF k x + polyF k y + polyF m z - 2 * (n : ℤ) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [Nat.cast_pow]
  by_cases hp2 : p = 2
  · subst hp2
    rcases hodd with hk | hm
    · apply lift_x 2 hp k m (2 * (n : ℤ)) 0 0 0 e'
      · refine ⟨-(n : ℤ), ?_⟩
        dsimp [polyF]
        ring
      · intro ⟨t, ht⟩
        omega
    · apply lift_z 2 hp k m (2 * (n : ℤ)) 0 0 0 e'
      · refine ⟨-(n : ℤ), ?_⟩
        dsimp [polyF]
        ring
      · intro ⟨t, ht⟩
        omega
  · by_cases hpk : (p : ℤ) ∣ (k : ℤ) - 2
    · obtain ⟨s, hs⟩ := hpk
      apply lift_x p hp k m (2 * (n : ℤ)) (n : ℤ) 0 0 e'
      · refine ⟨s * ((n : ℤ) ^ 2 - (n : ℤ)), ?_⟩
        have h1 : polyF k (n : ℤ) + polyF k 0 + polyF m 0 - 2 * (n : ℤ) =
            ((k : ℤ) - 2) * ((n : ℤ) ^ 2 - (n : ℤ)) := by
          dsimp [polyF]
          ring
        rw [h1, hs]
        ring
      · intro hdiv
        apply not_dvd_two_of_odd_prime hp hp2
        have hval : 2 * ((k : ℤ) - 2) * (n : ℤ) + (-((k : ℤ) - 4)) =
            (p : ℤ) * (s * (2 * (n : ℤ) - 1)) + 2 := by
          have hk4 : (k : ℤ) - 4 = ((k : ℤ) - 2) - 2 := by ring
          rw [hk4, hs]
          ring
        rw [hval] at hdiv
        have hsub := dvd_sub hdiv (dvd_mul_right (p : ℤ) (s * (2 * (n : ℤ) - 1)))
        have heq : (p : ℤ) * (s * (2 * (n : ℤ) - 1)) + 2 - (p : ℤ) * (s * (2 * (n : ℤ) - 1)) = 2 := by
          ring
        rwa [heq] at hsub
    · by_cases hpm : (p : ℤ) ∣ (m : ℤ) - 2
      · obtain ⟨s, hs⟩ := hpm
        apply lift_z p hp k m (2 * (n : ℤ)) 0 0 (n : ℤ) e'
        · refine ⟨s * ((n : ℤ) ^ 2 - (n : ℤ)), ?_⟩
          have h1 : polyF k 0 + polyF k 0 + polyF m (n : ℤ) - 2 * (n : ℤ) =
              ((m : ℤ) - 2) * ((n : ℤ) ^ 2 - (n : ℤ)) := by
            dsimp [polyF]
            ring
          rw [h1, hs]
          ring
        · intro hdiv
          apply not_dvd_two_of_odd_prime hp hp2
          have hval : 2 * ((m : ℤ) - 2) * (n : ℤ) + (-((m : ℤ) - 4)) =
              (p : ℤ) * (s * (2 * (n : ℤ) - 1)) + 2 := by
            have hm4 : (m : ℤ) - 4 = ((m : ℤ) - 2) - 2 := by ring
            rw [hm4, hs]
            ring
          rw [hval] at hdiv
          have hsub := dvd_sub hdiv (dvd_mul_right (p : ℤ) (s * (2 * (n : ℤ) - 1)))
          have heq : (p : ℤ) * (s * (2 * (n : ℤ) - 1)) + 2 - (p : ℤ) * (s * (2 * (n : ℤ) - 1)) = 2 := by
            ring
          rwa [heq] at hsub
      · haveI : Fact p.Prime := ⟨hp⟩
        haveI : NeZero p := ⟨hp.ne_zero⟩
        let A : ZMod p := (k : ZMod p) - 2
        let B : ZMod p := (m : ZMod p) - 2
        let Ck : ZMod p := (k : ZMod p) - 4
        let Cm : ZMod p := (m : ZMod p) - 4
        let T : ZMod p := 2 * (n : ZMod p)
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h2
          apply not_dvd_two_of_odd_prime hp hp2
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp ?_
          rw [Int.cast_ofNat]
          exact h2
        have h4ne : (4 : ZMod p) ≠ 0 := by
          have h4eq : (4 : ZMod p) = (2 : ZMod p) * (2 : ZMod p) := by ring
          rw [h4eq]
          exact mul_ne_zero h2ne h2ne
        have hAne : A ≠ 0 := by
          intro h0
          apply hpk
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) - 2) p).mp ?_
          have hcast : (((k : ℤ) - 2 : ℤ) : ZMod p) = A := by
            dsimp [A]
            push_cast
            ring
          rw [hcast]
          exact h0
        have hBne : B ≠ 0 := by
          intro h0
          apply hpm
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((m : ℤ) - 2) p).mp ?_
          have hcast : (((m : ℤ) - 2 : ℤ) : ZMod p) = B := by
            dsimp [B]
            push_cast
            ring
          rw [hcast]
          exact h0
        have h2Ane : 2 * A ≠ 0 := mul_ne_zero h2ne hAne
        have h4Ane : 4 * A ≠ 0 := mul_ne_zero h4ne hAne
        have h2Bne : 2 * B ≠ 0 := mul_ne_zero h2ne hBne
        have h4Bne : 4 * B ≠ 0 := mul_ne_zero h4ne hBne
        let dOf : ZMod p → ZMod p :=
          fun w => 4 * A * (T - (4 * B)⁻¹ * (w ^ 2 - Cm ^ 2)) + 2 * Ck ^ 2
        have from_uvw : ∀ u v w : ZMod p, u ^ 2 + v ^ 2 = dOf w →
            ∃ x₀ y₀ z₀ : ℤ,
              (p : ℤ) ∣ polyF k x₀ + polyF k y₀ + polyF m z₀ - 2 * (n : ℤ) ∧
              ((2 * ((k : ℤ) - 2) * x₀ + (-((k : ℤ) - 4)) : ℤ) : ZMod p) = u ∧
              ((2 * ((k : ℤ) - 2) * y₀ + (-((k : ℤ) - 4)) : ℤ) : ZMod p) = v ∧
              ((2 * ((m : ℤ) - 2) * z₀ + (-((m : ℤ) - 4)) : ℤ) : ZMod p) = w := by
          intro u v w huv
          let xZ : ZMod p := (u + Ck) * (2 * A)⁻¹
          let yZ : ZMod p := (v + Ck) * (2 * A)⁻¹
          let zZ : ZMod p := (w + Cm) * (2 * B)⁻¹
          let x₀ : ℤ := (xZ.val : ℤ)
          let y₀ : ℤ := (yZ.val : ℤ)
          let z₀ : ℤ := (zZ.val : ℤ)
          have hxZ : (x₀ : ZMod p) = xZ := by
            dsimp [x₀]
            rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          have hyZ : (y₀ : ZMod p) = yZ := by
            dsimp [y₀]
            rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          have hzZ : (z₀ : ZMod p) = zZ := by
            dsimp [z₀]
            rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          have hdx : 2 * A * xZ - Ck = u := by
            dsimp [xZ]
            calc
              2 * A * ((u + Ck) * (2 * A)⁻¹) - Ck =
                  (u + Ck) * (2 * A * (2 * A)⁻¹) - Ck := by ring
              _ = (u + Ck) * 1 - Ck := by rw [mul_inv_cancel₀ h2Ane]
              _ = u := by ring
          have hdy : 2 * A * yZ - Ck = v := by
            dsimp [yZ]
            calc
              2 * A * ((v + Ck) * (2 * A)⁻¹) - Ck =
                  (v + Ck) * (2 * A * (2 * A)⁻¹) - Ck := by ring
              _ = (v + Ck) * 1 - Ck := by rw [mul_inv_cancel₀ h2Ane]
              _ = v := by ring
          have hdz : 2 * B * zZ - Cm = w := by
            dsimp [zZ]
            calc
              2 * B * ((w + Cm) * (2 * B)⁻¹) - Cm =
                  (w + Cm) * (2 * B * (2 * B)⁻¹) - Cm := by ring
              _ = (w + Cm) * 1 - Cm := by rw [mul_inv_cancel₀ h2Bne]
              _ = w := by ring
          have hFx : A * xZ ^ 2 - Ck * xZ = (4 * A)⁻¹ * (u ^ 2 - Ck ^ 2) := by
            have hsq : 4 * A * (A * xZ ^ 2 - Ck * xZ) = (2 * A * xZ - Ck) ^ 2 - Ck ^ 2 := by
              ring
            rw [hdx] at hsq
            calc
              A * xZ ^ 2 - Ck * xZ = (4 * A)⁻¹ * (4 * A) * (A * xZ ^ 2 - Ck * xZ) := by
                rw [inv_mul_cancel₀ h4Ane, one_mul]
              _ = (4 * A)⁻¹ * (4 * A * (A * xZ ^ 2 - Ck * xZ)) := by ring
              _ = (4 * A)⁻¹ * (u ^ 2 - Ck ^ 2) := by rw [hsq]
          have hFy : A * yZ ^ 2 - Ck * yZ = (4 * A)⁻¹ * (v ^ 2 - Ck ^ 2) := by
            have hsq : 4 * A * (A * yZ ^ 2 - Ck * yZ) = (2 * A * yZ - Ck) ^ 2 - Ck ^ 2 := by
              ring
            rw [hdy] at hsq
            calc
              A * yZ ^ 2 - Ck * yZ = (4 * A)⁻¹ * (4 * A) * (A * yZ ^ 2 - Ck * yZ) := by
                rw [inv_mul_cancel₀ h4Ane, one_mul]
              _ = (4 * A)⁻¹ * (4 * A * (A * yZ ^ 2 - Ck * yZ)) := by ring
              _ = (4 * A)⁻¹ * (v ^ 2 - Ck ^ 2) := by rw [hsq]
          have hFz : B * zZ ^ 2 - Cm * zZ = (4 * B)⁻¹ * (w ^ 2 - Cm ^ 2) := by
            have hsq : 4 * B * (B * zZ ^ 2 - Cm * zZ) = (2 * B * zZ - Cm) ^ 2 - Cm ^ 2 := by
              ring
            rw [hdz] at hsq
            calc
              B * zZ ^ 2 - Cm * zZ = (4 * B)⁻¹ * (4 * B) * (B * zZ ^ 2 - Cm * zZ) := by
                rw [inv_mul_cancel₀ h4Bne, one_mul]
              _ = (4 * B)⁻¹ * (4 * B * (B * zZ ^ 2 - Cm * zZ)) := by ring
              _ = (4 * B)⁻¹ * (w ^ 2 - Cm ^ 2) := by rw [hsq]
          have hzero : ((polyF k x₀ + polyF k y₀ + polyF m z₀ - 2 * (n : ℤ) : ℤ) : ZMod p) = 0 := by
            rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
              Int.cast_natCast, cast_polyF, cast_polyF, cast_polyF, hxZ, hyZ, hzZ]
            change (A * xZ ^ 2 - Ck * xZ) + (A * yZ ^ 2 - Ck * yZ) + (B * zZ ^ 2 - Cm * zZ) - T = 0
            rw [hFx, hFy, hFz]
            have hsum_uv :
                (4 * A)⁻¹ * (u ^ 2 - Ck ^ 2) + (4 * A)⁻¹ * (v ^ 2 - Ck ^ 2) =
                  (4 * A)⁻¹ * (u ^ 2 + v ^ 2 - 2 * Ck ^ 2) := by ring
            rw [hsum_uv, huv]
            dsimp [dOf]
            have hsimp :
                4 * A * (T - (4 * B)⁻¹ * (w ^ 2 - Cm ^ 2)) + 2 * Ck ^ 2 - 2 * Ck ^ 2 =
                  4 * A * (T - (4 * B)⁻¹ * (w ^ 2 - Cm ^ 2)) := by ring
            rw [hsimp, ← mul_assoc, inv_mul_cancel₀ h4Ane, one_mul]
            ring
          refine ⟨x₀, y₀, z₀, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero, ?_, ?_, ?_⟩
          · rw [cast_deriv, hxZ]; exact hdx
          · rw [cast_deriv, hyZ]; exact hdy
          · rw [cast_deriv, hzZ]; exact hdz
        by_cases hd0 : dOf 0 = 0
        · obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (dOf 1)
          obtain ⟨x₀, y₀, z₀, hdiv0, _, _, hdz⟩ := from_uvw u v 1 huv
          apply lift_z p hp k m (2 * (n : ℤ)) x₀ y₀ z₀ e' hdiv0
          intro hdivz
          have hz0 : ((2 * ((m : ℤ) - 2) * z₀ + (-((m : ℤ) - 4)) : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdivz
          rw [hdz] at hz0
          exact one_ne_zero hz0
        · obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (dOf 0)
          obtain ⟨x₀, y₀, z₀, hdiv0, hdx, hdy, _⟩ := from_uvw u v 0 huv
          by_cases hu : u = 0
          · have hv : v ≠ 0 := by
              intro hv0
              apply hd0
              rw [← huv, hu, hv0]
              ring
            apply lift_y p hp k m (2 * (n : ℤ)) x₀ y₀ z₀ e' hdiv0
            intro hdivy
            have hy0 : ((2 * ((k : ℤ) - 2) * y₀ + (-((k : ℤ) - 4)) : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdivy
            rw [hdy] at hy0
            exact hv hy0
          · apply lift_x p hp k m (2 * (n : ℤ)) x₀ y₀ z₀ e' hdiv0
            intro hdivx
            have hx0 : ((2 * ((k : ℤ) - 2) * x₀ + (-((k : ℤ) - 4)) : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdivx
            rw [hdx] at hx0
            exact hu hx0

private lemma solve_any_q (k m : ℕ) (hodd : k % 2 = 1 ∨ m % 2 = 1) (n : ℕ) :
    ∀ q : ℕ, 0 < q → ∃ x y z : ℤ, (q : ℤ) ∣ polyF k x + polyF k y + polyF m z - 2 * (n : ℤ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    by_cases hq1 : q = 1
    · subst hq1
      exact ⟨0, 0, 0, by simp [polyF]⟩
    · have hqne : q ≠ 0 := by omega
      let p : ℕ := q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      let e : ℕ := q.factorization p
      have he : 1 ≤ e := hp.factorization_pos_of_dvd hqne hpdvd
      let a : ℕ := p ^ e
      let b : ℕ := q / a
      have hab : a * b = q := Nat.ordProj_mul_ordCompl_eq_self q p
      have hcop_p : Nat.Coprime p b := Nat.coprime_ordCompl hp hqne
      have hcop : Nat.Coprime a b := hcop_p.pow_left e
      have hb_pos : 0 < b := Nat.ordCompl_pos p hqne
      have ha_gt1 : 1 < a := by
        have h1 : p ≤ p ^ e := by
          simpa only [pow_one] using Nat.pow_le_pow_right hp.pos he
        have hp2 : 2 ≤ p := hp.two_le
        dsimp [a]
        omega
      have hb_lt : b < q := by
        have hlt : 1 * b < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 hb_pos
        rw [one_mul, hab] at hlt
        exact hlt
      have hsol_a := solve_prime_pow k m hodd n p hp e he
      have hsol_b := ih b hb_lt hb_pos
      have hsol_ab := crt_combine hcop k m (2 * (n : ℤ)) hsol_a hsol_b
      rw [hab] at hsol_ab
      exact hsol_ab

end OMA.OeisA253187_R2_H1

theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R2.H1 := by
  change ∀ (k m : ℕ), (k, m) ∈ OeisA253187.cPairs → ∀ (n q : ℕ), 0 < q →
    ∃ x y z : ℤ, Int.ModEq (q : ℤ)
      (OMA.OeisA253187_R2_H1.polyF k x + OMA.OeisA253187_R2_H1.polyF k y +
        OMA.OeisA253187_R2_H1.polyF m z) (2 * (n : ℤ))
  intro k m hkm n q hq
  have hodd : k % 2 = 1 ∨ m % 2 = 1 := by
    simp [OeisA253187.cPairs] at hkm
    rcases hkm with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> decide
  obtain ⟨x, y, z, w, hw⟩ := OMA.OeisA253187_R2_H1.solve_any_q k m hodd n q hq
  refine ⟨x, y, z, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-w, by linarith⟩
