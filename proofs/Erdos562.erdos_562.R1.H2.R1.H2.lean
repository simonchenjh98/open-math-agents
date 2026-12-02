import OMAReductions.R_Erdos562_erdos_562_R1_H2_R1
import Mathlib

namespace Erdos562_R1_H2_R1_H2_Proof

open Combinatorics Filter Real
open scoped Classical

/-! ### Part 1: Finite Hypergraph Ramsey Theorem (nonemptiness of the sInf set) -/

private def HasHyperRamsey (r N s t : ℕ) : Prop :=
  ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
    (∃ S ⊆ V, S.card = s ∧ ∀ e ⊆ S, e.card = r → c e = false) ∨
    (∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = r → c e = true)

private lemma exists_hasHyperRamsey : ∀ r s t : ℕ, ∃ N : ℕ, HasHyperRamsey r N s t := by
  intro r
  induction r with
  | zero =>
    intro s t
    refine ⟨max s t, fun c V hV => ?_⟩
    cases hc : c ∅ with
    | false =>
      obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq (le_trans (le_max_left s t) hV)
      refine Or.inl ⟨S, hSV, hSc, fun e _ he => ?_⟩
      rw [Finset.card_eq_zero.mp he]
      exact hc
    | true =>
      obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq (le_trans (le_max_right s t) hV)
      refine Or.inr ⟨S, hSV, hSc, fun e _ he => ?_⟩
      rw [Finset.card_eq_zero.mp he]
      exact hc
  | succ r ihr =>
    suffices ∀ k s t : ℕ, s + t = k → ∃ N : ℕ, HasHyperRamsey (r + 1) N s t by
      intro s t
      exact this (s + t) s t rfl
    intro k
    induction k with
    | zero =>
      intro s t hst
      have hs : s = 0 := by omega
      subst hs
      refine ⟨0, fun c V _ => Or.inl ⟨∅, Finset.empty_subset V, by simp, fun e he hec => ?_⟩⟩
      have h0 : e = ∅ := Finset.subset_empty.mp he
      subst h0
      simp at hec
    | succ k ihk =>
      intro s t hst
      by_cases hs : s ≤ r
      · refine ⟨s, fun c V hV => ?_⟩
        obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq hV
        refine Or.inl ⟨S, hSV, hSc, fun e heS hec => ?_⟩
        have hle := Finset.card_le_card heS
        omega
      · by_cases ht : t ≤ r
        · refine ⟨t, fun c V hV => ?_⟩
          obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq hV
          refine Or.inr ⟨S, hSV, hSc, fun e heS hec => ?_⟩
          have hle := Finset.card_le_card heS
          omega
        · obtain ⟨N₁, hN₁⟩ := ihk (s - 1) t (by omega)
          obtain ⟨N₂, hN₂⟩ := ihk s (t - 1) (by omega)
          obtain ⟨M, hM⟩ := ihr N₁ N₂
          refine ⟨M + 1, fun c V hV => ?_⟩
          have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v, hv⟩ := hVne
          let V' := V.erase v
          have hV'c : M ≤ V'.card := by
            have := Finset.card_erase_of_mem hv
            omega
          let c' := fun e => c (insert v e)
          rcases hM c' V' hV'c with ⟨U, hUV', hUc, hUcol⟩ | ⟨U, hUV', hUc, hUcol⟩
          · have hvU : v ∉ U := fun h => (Finset.mem_erase.mp (hUV' h)).1 rfl
            have hUV : U ⊆ V := hUV'.trans (Finset.erase_subset v V)
            rcases hN₁ c U (le_of_eq hUc.symm) with ⟨S', hS'U, hS'c, hS'col⟩ | ⟨T, hTU, hTc, hTcol⟩
            · have hvS' : v ∉ S' := fun h => hvU (hS'U h)
              refine Or.inl ⟨insert v S', Finset.insert_subset hv (hS'U.trans hUV), ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hvS']; omega
              · intro e heS hec
                by_cases hve : v ∈ e
                · have he'sub : e.erase v ⊆ S' := by
                    intro x hx
                    have hx' := Finset.mem_erase.mp hx
                    rcases Finset.mem_insert.mp (heS hx'.2) with rfl | hxS'
                    · exact absurd rfl hx'.1
                    · exact hxS'
                  have he'c : (e.erase v).card = r := by
                    have := Finset.card_erase_of_mem hve
                    omega
                  have heeq : insert v (e.erase v) = e := Finset.insert_erase hve
                  rw [← heeq]
                  exact hUcol (e.erase v) (he'sub.trans hS'U) he'c
                · have hesub : e ⊆ S' := by
                    intro x hx
                    rcases Finset.mem_insert.mp (heS hx) with rfl | hxS'
                    · exact absurd hx hve
                    · exact hxS'
                  exact hS'col e hesub hec
            · exact Or.inr ⟨T, hTU.trans hUV, hTc, hTcol⟩
          · have hvU : v ∉ U := fun h => (Finset.mem_erase.mp (hUV' h)).1 rfl
            have hUV : U ⊆ V := hUV'.trans (Finset.erase_subset v V)
            rcases hN₂ c U (le_of_eq hUc.symm) with ⟨S, hSU, hSc, hScol⟩ | ⟨T', hT'U, hT'c, hT'col⟩
            · exact Or.inl ⟨S, hSU.trans hUV, hSc, hScol⟩
            · have hvT' : v ∉ T' := fun h => hvU (hT'U h)
              refine Or.inr ⟨insert v T', Finset.insert_subset hv (hT'U.trans hUV), ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hvT']; omega
              · intro e heT hec
                by_cases hve : v ∈ e
                · have he'sub : e.erase v ⊆ T' := by
                    intro x hx
                    have hx' := Finset.mem_erase.mp hx
                    rcases Finset.mem_insert.mp (heT hx'.2) with rfl | hxT'
                    · exact absurd rfl hx'.1
                    · exact hxT'
                  have he'c : (e.erase v).card = r := by
                    have := Finset.card_erase_of_mem hve
                    omega
                  have heeq : insert v (e.erase v) = e := Finset.insert_erase hve
                  rw [← heeq]
                  exact hUcol (e.erase v) (he'sub.trans hT'U) he'c
                · have hesub : e ⊆ T' := by
                    intro x hx
                    rcases Finset.mem_insert.mp (heT hx) with rfl | hxT'
                    · exact absurd hx hve
                    · exact hxT'
                  exact hT'col e hesub hec

private lemma ramseySet_nonempty (r n : ℕ) :
    { m | ∀ (c : Finset (Fin m) → Bool),
      ∃ (S : Finset (Fin m)), S.card = n ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = r → c e = color }.Nonempty := by
  obtain ⟨M, hM⟩ := exists_hasHyperRamsey r n n
  refine ⟨M, fun c => ?_⟩
  have hV : M ≤ (Finset.univ : Finset (Fin M)).card := by simp
  rcases hM c Finset.univ hV with ⟨S, _, hSc, hScol⟩ | ⟨S, _, hSc, hScol⟩
  · exact ⟨S, hSc, false, hScol⟩
  · exact ⟨S, hSc, true, hScol⟩

/-! ### Part 2: Binary highest differing bit `delta` and its ultrametric properties -/

private def bit (x k : ℕ) : Bool := decide ((x / 2 ^ k) % 2 = 1)

private lemma bit_mod_two_pow {x N i : ℕ} (hi : i < N) :
    bit (x % 2 ^ N) i = bit x i := by
  unfold bit
  congr 1
  have hpow : 2 ^ N = 2 ^ i * (2 * 2 ^ (N - 1 - i)) := by
    have h1 : N = i + (1 + (N - 1 - i)) := by omega
    conv_lhs => rw [h1, pow_add, pow_add, pow_one]
  have hdiv : x = x % 2 ^ N + 2 ^ i * (2 * 2 ^ (N - 1 - i) * (x / 2 ^ N)) := by
    have hdm := Nat.div_add_mod x (2 ^ N)
    rw [hpow] at hdm
    linarith
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega : 0 < 2)
  have hq : x / 2 ^ i = (x % 2 ^ N) / 2 ^ i + 2 * (2 ^ (N - 1 - i) * (x / 2 ^ N)) := by
    conv_lhs => rw [hdiv]
    rw [Nat.add_mul_div_left _ _ hpos]
    ring
  rw [hq, Nat.add_mul_mod_self_left]

private lemma bit_order_of_lt : ∀ {N x y : ℕ}, x < 2 ^ N → y < 2 ^ N →
    (x = y ↔ ∀ i < N, bit x i = bit y i) ∧
    (∀ i < N, (∀ j, i < j → j < N → bit x j = bit y j) →
      bit x i = false → bit y i = true → x < y) := by
  intro N
  induction N with
  | zero =>
    intro x y hx hy
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    exact ⟨by simp [hx0, hy0], fun i hi => by omega⟩
  | succ N ih =>
    intro x y hx hy
    have hposN : 0 < 2 ^ N := Nat.pow_pos (by omega : 0 < 2)
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ, mul_comm]
    have hxlo : x % 2 ^ N < 2 ^ N := Nat.mod_lt x hposN
    have hylo : y % 2 ^ N < 2 ^ N := Nat.mod_lt y hposN
    have hxhi_lt : x / 2 ^ N < 2 := by
      rw [Nat.div_lt_iff_lt_mul hposN]
      linarith
    have hyhi_lt : y / 2 ^ N < 2 := by
      rw [Nat.div_lt_iff_lt_mul hposN]
      linarith
    have hxdm : 2 ^ N * (x / 2 ^ N) + x % 2 ^ N = x := Nat.div_add_mod x (2 ^ N)
    have hydm : 2 ^ N * (y / 2 ^ N) + y % 2 ^ N = y := Nat.div_add_mod y (2 ^ N)
    have hbitN_x : bit x N = decide (x / 2 ^ N = 1) := by
      unfold bit
      rw [Nat.mod_eq_of_lt hxhi_lt]
    have hbitN_y : bit y N = decide (y / 2 ^ N = 1) := by
      unfold bit
      rw [Nat.mod_eq_of_lt hyhi_lt]
    obtain ⟨ih_eq, ih_lt⟩ := ih hxlo hylo
    constructor
    · constructor
      · rintro rfl i _; rfl
      · intro hall
        have hN := hall N (by omega)
        rw [hbitN_x, hbitN_y] at hN
        have hhi : x / 2 ^ N = y / 2 ^ N := by
          rcases (by omega : x / 2 ^ N = 0 ∨ x / 2 ^ N = 1) with hx0 | hx1 <;>
            rcases (by omega : y / 2 ^ N = 0 ∨ y / 2 ^ N = 1) with hy0 | hy1 <;>
            simp_all
        have hlo : x % 2 ^ N = y % 2 ^ N := by
          apply ih_eq.mpr
          intro i hi
          rw [bit_mod_two_pow hi, bit_mod_two_pow hi]
          exact hall i (by omega)
        rw [← hxdm, ← hydm, hlo, hhi]
    · intro i hi hagree hbi_x hbi_y
      by_cases hiN : i = N
      · subst hiN
        rw [hbitN_x] at hbi_x
        rw [hbitN_y] at hbi_y
        have hx0 : x / 2 ^ i = 0 := by
          rcases (by omega : x / 2 ^ i = 0 ∨ x / 2 ^ i = 1) with h0 | h1
          · exact h0
          · simp [h1] at hbi_x
        have hy1 : y / 2 ^ i = 1 := by
          rcases (by omega : y / 2 ^ i = 0 ∨ y / 2 ^ i = 1) with h0 | h1
          · simp [h0] at hbi_y
          · exact h1
        rw [← hxdm, ← hydm, hx0, hy1]
        omega
      · have hi_lt : i < N := by omega
        have hN := hagree N hi_lt (by omega)
        rw [hbitN_x, hbitN_y] at hN
        have hhi : x / 2 ^ N = y / 2 ^ N := by
          rcases (by omega : x / 2 ^ N = 0 ∨ x / 2 ^ N = 1) with hx0 | hx1 <;>
            rcases (by omega : y / 2 ^ N = 0 ∨ y / 2 ^ N = 1) with hy0 | hy1 <;>
            simp_all
        have hlo_lt : x % 2 ^ N < y % 2 ^ N := by
          refine ih_lt i hi_lt (fun j hj1 hj2 => ?_) ?_ ?_
          · rw [bit_mod_two_pow hj2, bit_mod_two_pow hj2]
            exact hagree j hj1 (by omega)
          · rw [bit_mod_two_pow hi_lt]; exact hbi_x
          · rw [bit_mod_two_pow hi_lt]; exact hbi_y
        rw [← hxdm, ← hydm, hhi]
        omega

private def delta (N x y : ℕ) : ℕ :=
  let s := (Finset.range N).filter fun i => bit x i ≠ bit y i
  if h : s.Nonempty then s.max' h else 0

private lemma delta_spec {N x y : ℕ} (hx : x < 2 ^ N) (hy : y < 2 ^ N) (hne : x ≠ y) :
    delta N x y < N ∧
    bit x (delta N x y) ≠ bit y (delta N x y) ∧
    ∀ j, delta N x y < j → j < N → bit x j = bit y j := by
  let s := (Finset.range N).filter fun i => bit x i ≠ bit y i
  have hne_s : s.Nonempty := by
    by_contra hnot
    apply hne
    apply (bit_order_of_lt hx hy).1.mpr
    intro i hi
    by_contra hdiff
    exact hnot ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hdiff⟩⟩
  have hdef : delta N x y = s.max' hne_s := by
    unfold delta
    exact dif_pos hne_s
  rw [hdef]
  have hmem := Finset.mem_filter.mp (Finset.max'_mem s hne_s)
  refine ⟨Finset.mem_range.mp hmem.1, hmem.2, fun j hj1 hj2 => ?_⟩
  by_contra hdiff
  have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj2, hdiff⟩
  have hle := Finset.le_max' s j hjmem
  omega

private lemma delta_bits_of_lt {N x y : ℕ} (hx : x < 2 ^ N) (hy : y < 2 ^ N) (hlt : x < y) :
    delta N x y < N ∧
    bit x (delta N x y) = false ∧
    bit y (delta N x y) = true ∧
    ∀ j, delta N x y < j → j < N → bit x j = bit y j := by
  obtain ⟨hdlt, hdiff, hagree⟩ := delta_spec hx hy (ne_of_lt hlt)
  refine ⟨hdlt, ?_, ?_, hagree⟩
  · cases hbx : bit x (delta N x y) with
    | false => rfl
    | true =>
      exfalso
      have hby : bit y (delta N x y) = false := by
        cases hby' : bit y (delta N x y) with
        | false => rfl
        | true => exact absurd (hbx.trans hby'.symm) hdiff
      have hyx : y < x :=
        (bit_order_of_lt hy hx).2 (delta N x y) hdlt (fun j hj1 hj2 => (hagree j hj1 hj2).symm) hby hbx
      omega
  · cases hby : bit y (delta N x y) with
    | true => rfl
    | false =>
      exfalso
      have hbx : bit x (delta N x y) = true := by
        cases hbx' : bit x (delta N x y) with
        | true => rfl
        | false => exact absurd (hbx'.trans hby.symm) hdiff
      have hyx : y < x :=
        (bit_order_of_lt hy hx).2 (delta N x y) hdlt (fun j hj1 hj2 => (hagree j hj1 hj2).symm) hby hbx
      omega

private lemma delta_ne_consecutive {N x y z : ℕ}
    (hx : x < 2 ^ N) (hy : y < 2 ^ N) (hz : z < 2 ^ N)
    (hxy : x < y) (hyz : y < z) :
    delta N x y ≠ delta N y z := by
  intro heq
  have h1 := (delta_bits_of_lt hx hy hxy).2.2.1
  have h2 := (delta_bits_of_lt hy hz hyz).2.1
  rw [← heq] at h2
  rw [h1] at h2
  exact Bool.noConfusion h2

private lemma delta_max_pair {N x y z : ℕ}
    (hx : x < 2 ^ N) (hy : y < 2 ^ N) (hz : z < 2 ^ N)
    (hxy : x < y) (hyz : y < z) :
    delta N x z = max (delta N x y) (delta N y z) := by
  obtain ⟨hd1_lt, hx1, hy1, hag1⟩ := delta_bits_of_lt hx hy hxy
  obtain ⟨hd2_lt, hy2, hz2, hag2⟩ := delta_bits_of_lt hy hz hyz
  have hne12 : delta N x y ≠ delta N y z := delta_ne_consecutive hx hy hz hxy hyz
  obtain ⟨hdxz_lt, hxz_diff, hxz_ag⟩ := delta_spec hx hz (ne_of_lt (lt_trans hxy hyz))
  let d := max (delta N x y) (delta N y z)
  have hd_lt : d < N := max_lt hd1_lt hd2_lt
  have hd_diff : bit x d ≠ bit z d := by
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · have hd_eq : d = delta N y z := max_eq_right (le_of_lt hlt)
      rw [hd_eq, hag1 (delta N y z) hlt hd2_lt, hy2, hz2]
      decide
    · have hd_eq : d = delta N x y := max_eq_left (le_of_lt hgt)
      rw [hd_eq, ← hag2 (delta N x y) hgt hd1_lt, hx1, hy1]
      decide
  have hle1 : d ≤ delta N x z := by
    by_contra hgt
    have hag := hxz_ag d (by omega) hd_lt
    exact hd_diff hag
  have hle2 : delta N x z ≤ d := by
    by_contra hgt
    have h1 := hag1 (delta N x z) (lt_of_le_of_lt (le_max_left _ _) (by omega)) hdxz_lt
    have h2 := hag2 (delta N x z) (lt_of_le_of_lt (le_max_right _ _) (by omega)) hdxz_lt
    exact hxz_diff (h1.trans h2)
  exact le_antisymm hle2 hle1

/-! ### Part 3: Strict order-embedding uniqueness and monotone chains -/

private lemma strictMono_fin_eq_of_image_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  suffices h : ∀ i : ℕ, (hi : i < k) → f ⟨i, hi⟩ = g ⟨i, hi⟩ by
    funext ⟨i, hi⟩
    exact h i hi
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hmem_f : f ⟨i, hi⟩ ∈ Finset.univ.image g := by
      rw [← him]
      exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem_f
    have hmem_g : g ⟨i, hi⟩ ∈ Finset.univ.image f := by
      rw [him]
      exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hmem_g
    have hle_j : i ≤ j.1 := by
      by_contra hlt
      have hji : j.1 < i := by omega
      have heq := ih j.1 hji j.isLt
      have : f j = f ⟨i, hi⟩ := by
        calc f j = g j := heq
          _ = f ⟨i, hi⟩ := hj
      have hj_eq : j = ⟨i, hi⟩ := hf.injective this
      have : j.1 = i := congrArg Fin.val hj_eq
      omega
    have hle_j' : i ≤ j'.1 := by
      by_contra hlt
      have hj'i : j'.1 < i := by omega
      have heq := ih j'.1 hj'i j'.isLt
      have : g j' = g ⟨i, hi⟩ := by
        calc g j' = f j' := heq.symm
          _ = g ⟨i, hi⟩ := hj'
      have hj'_eq : j' = ⟨i, hi⟩ := hg.injective this
      have : j'.1 = i := congrArg Fin.val hj'_eq
      omega
    have h1 : g ⟨i, hi⟩ ≤ f ⟨i, hi⟩ := by
      rw [← hj]
      exact hg.monotone (show (⟨i, hi⟩ : Fin k) ≤ j from hle_j)
    have h2 : f ⟨i, hi⟩ ≤ g ⟨i, hi⟩ := by
      rw [← hj']
      exact hf.monotone (show (⟨i, hi⟩ : Fin k) ≤ j' from hle_j')
    exact le_antisymm h2 h1

private lemma orderEmbOfFin_image_eq {α : Type*} [LinearOrder α] {k : ℕ}
    (g : Fin k → α) (hg : StrictMono g)
    (he : (Finset.univ.image g).card = k) :
    ∀ i : Fin k, (Finset.univ.image g).orderEmbOfFin he i = g i := by
  let e := Finset.univ.image g
  have him : Finset.univ.image (fun i : Fin k => e.orderEmbOfFin he i) = Finset.univ.image g := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem e he i
    · intro hx
      have hx' : x ∈ (e : Set α) := hx
      rw [← Finset.range_orderEmbOfFin e he] at hx'
      obtain ⟨i, rfl⟩ := hx'
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hfun := strictMono_fin_eq_of_image_eq (e.orderEmbOfFin he).strictMono hg him
  intro i
  exact congrFun hfun i

private lemma delta_chain_inc {N n : ℕ} (y : Fin n → Fin (2 ^ N)) (hy : StrictMono y)
    {a b : ℕ} (hab : a < b) (hb : b < n)
    (hinc : ∀ j, a ≤ j → j + 1 < b →
      delta N (y ⟨j, by omega⟩).1 (y ⟨j + 1, by omega⟩).1 <
      delta N (y ⟨j + 1, by omega⟩).1 (y ⟨j + 2, by omega⟩).1) :
    delta N (y ⟨a, by omega⟩).1 (y ⟨b, hb⟩).1 =
      delta N (y ⟨b - 1, by omega⟩).1 (y ⟨b, hb⟩).1 := by
  obtain ⟨k, hk⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  induction k generalizing b with
  | zero =>
    have heq : (⟨b - 1, by omega⟩ : Fin n) = ⟨a, by omega⟩ := Fin.ext (by omega)
    rw [heq]
  | succ k ih =>
    have hb_prev : a + k + 1 < n := by omega
    have hprev := ih (b := a + k + 1) (by omega) hb_prev (fun j hj1 hj2 => hinc j hj1 (by omega)) rfl
    have hsplit : delta N (y ⟨a, by omega⟩).1 (y ⟨b, hb⟩).1 =
        max (delta N (y ⟨a, by omega⟩).1 (y ⟨a + k + 1, hb_prev⟩).1)
            (delta N (y ⟨a + k + 1, hb_prev⟩).1 (y ⟨b, hb⟩).1) := by
      have h1 : (y ⟨a, by omega⟩).1 < (y ⟨a + k + 1, hb_prev⟩).1 :=
        hy (show (⟨a, by omega⟩ : Fin n) < ⟨a + k + 1, hb_prev⟩ by simp [Fin.lt_def]; omega)
      have h2 : (y ⟨a + k + 1, hb_prev⟩).1 < (y ⟨b, hb⟩).1 :=
        hy (show (⟨a + k + 1, hb_prev⟩ : Fin n) < ⟨b, hb⟩ by simp [Fin.lt_def]; omega)
      exact delta_max_pair (y _).isLt (y _).isLt (y _).isLt h1 h2
    rw [hsplit, hprev]
    have hstep := hinc (a + k) (by omega) (by omega)
    have heq1 : (⟨a + k + 1 - 1, by omega⟩ : Fin n) = ⟨a + k, by omega⟩ := Fin.ext (by omega)
    have heq2 : (⟨a + k + 2, by omega⟩ : Fin n) = ⟨b, hb⟩ := Fin.ext (by omega)
    have heq3 : (⟨b - 1, by omega⟩ : Fin n) = ⟨a + k + 1, hb_prev⟩ := Fin.ext (by omega)
    rw [heq1, heq3]
    rw [heq2] at hstep
    exact max_eq_right (le_of_lt hstep)

private lemma delta_chain_dec {N n : ℕ} (y : Fin n → Fin (2 ^ N)) (hy : StrictMono y)
    {a b : ℕ} (hab : a < b) (hb : b < n)
    (hdec : ∀ j, a ≤ j → j + 1 < b →
      delta N (y ⟨j + 1, by omega⟩).1 (y ⟨j + 2, by omega⟩).1 <
      delta N (y ⟨j, by omega⟩).1 (y ⟨j + 1, by omega⟩).1) :
    delta N (y ⟨a, by omega⟩).1 (y ⟨b, hb⟩).1 =
      delta N (y ⟨a, by omega⟩).1 (y ⟨a + 1, by omega⟩).1 := by
  obtain ⟨k, hk⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  induction k generalizing b with
  | zero =>
    have heq : (⟨b, hb⟩ : Fin n) = ⟨a + 1, by omega⟩ := Fin.ext (by omega)
    rw [heq]
  | succ k ih =>
    have hb_prev : a + k + 1 < n := by omega
    have hprev := ih (b := a + k + 1) (by omega) hb_prev (fun j hj1 hj2 => hdec j hj1 (by omega)) rfl
    have hsplit : delta N (y ⟨a, by omega⟩).1 (y ⟨b, hb⟩).1 =
        max (delta N (y ⟨a, by omega⟩).1 (y ⟨a + k + 1, hb_prev⟩).1)
            (delta N (y ⟨a + k + 1, hb_prev⟩).1 (y ⟨b, hb⟩).1) := by
      have h1 : (y ⟨a, by omega⟩).1 < (y ⟨a + k + 1, hb_prev⟩).1 :=
        hy (show (⟨a, by omega⟩ : Fin n) < ⟨a + k + 1, hb_prev⟩ by simp [Fin.lt_def]; omega)
      have h2 : (y ⟨a + k + 1, hb_prev⟩).1 < (y ⟨b, hb⟩).1 :=
        hy (show (⟨a + k + 1, hb_prev⟩ : Fin n) < ⟨b, hb⟩ by simp [Fin.lt_def]; omega)
      exact delta_max_pair (y _).isLt (y _).isLt (y _).isLt h1 h2
    rw [hsplit, hprev]
    have hlt_all : ∀ t ≤ k + 1,
        delta N (y ⟨a + t, by omega⟩).1 (y ⟨a + t + 1, by omega⟩).1 ≤
        delta N (y ⟨a, by omega⟩).1 (y ⟨a + 1, by omega⟩).1 := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t iht =>
        intro ht
        have hstep := hdec (a + t) (by omega) (by omega)
        have hprev' := iht (by omega)
        have h1 : (⟨a + t + 1, by omega⟩ : Fin n) = ⟨a + (t + 1), by omega⟩ := Fin.ext (by omega)
        have h2 : (⟨a + t + 2, by omega⟩ : Fin n) = ⟨a + (t + 1) + 1, by omega⟩ := Fin.ext (by omega)
        rw [h1, h2] at hstep
        exact le_trans (le_of_lt hstep) hprev'
    have hle_last := hlt_all (k + 1) le_rfl
    have h1 : (⟨a + (k + 1), by omega⟩ : Fin n) = ⟨a + k + 1, hb_prev⟩ := Fin.ext (by omega)
    have h2 : (⟨a + (k + 1) + 1, by omega⟩ : Fin n) = ⟨b, hb⟩ := Fin.ext (by omega)
    rw [h1, h2] at hle_last
    exact max_eq_left hle_last

/-! ### Part 4: Unimodal / anti-unimodal monotone block extraction -/

private lemma monotone_block_of_no_local_min {d : ℕ → ℕ} {L m : ℕ}
    (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    (hne : ∀ j, j + 1 < L → d j ≠ d (j + 1))
    (hno : ∀ k, 1 ≤ k → k + 1 < L → ¬ (d k < d (k - 1) ∧ d k < d (k + 1))) :
    ∃ a, a + m ≤ L ∧
      ((∀ j, a ≤ j → j + 1 < a + m → d j < d (j + 1)) ∨
       (∀ j, a ≤ j → j + 1 < a + m → d (j + 1) < d j)) := by
  by_cases hinc : ∀ j < m - 1, d j < d (j + 1)
  · refine ⟨0, by omega, Or.inl fun j _ hj => hinc j (by omega)⟩
  · push Not at hinc
    obtain ⟨k, hk, hge⟩ := hinc
    have hgt0 : d (k + 1) < d k := by
      have := hne k (by omega)
      omega
    have hdec : ∀ t, k + t + 1 < L → d (k + t + 1) < d (k + t) := by
      intro t
      induction t with
      | zero => intro _; simpa using hgt0
      | succ t iht =>
        intro ht
        have hprev := iht (by omega)
        have hne' := hne (k + t + 1) (by omega)
        have hno' := hno (k + t + 1) (by omega) (by omega)
        have hsub : k + t + 1 - 1 = k + t := by omega
        rw [hsub] at hno'
        omega
    refine ⟨k, by omega, Or.inr fun j hj1 hj2 => ?_⟩
    have h := hdec (j - k) (by omega)
    have h1 : k + (j - k) = j := by omega
    rw [h1] at h
    exact h

private lemma monotone_block_of_no_local_max {d : ℕ → ℕ} {L m : ℕ}
    (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    (hne : ∀ j, j + 1 < L → d j ≠ d (j + 1))
    (hno : ∀ k, 1 ≤ k → k + 1 < L → ¬ (d (k - 1) < d k ∧ d (k + 1) < d k)) :
    ∃ a, a + m ≤ L ∧
      ((∀ j, a ≤ j → j + 1 < a + m → d j < d (j + 1)) ∨
       (∀ j, a ≤ j → j + 1 < a + m → d (j + 1) < d j)) := by
  by_cases hdec : ∀ j < m - 1, d (j + 1) < d j
  · refine ⟨0, by omega, Or.inr fun j _ hj => hdec j (by omega)⟩
  · push Not at hdec
    obtain ⟨k, hk, hle⟩ := hdec
    have hlt0 : d k < d (k + 1) := by
      have := hne k (by omega)
      omega
    have hinc : ∀ t, k + t + 1 < L → d (k + t) < d (k + t + 1) := by
      intro t
      induction t with
      | zero => intro _; simpa using hlt0
      | succ t iht =>
        intro ht
        have hprev := iht (by omega)
        have hne' := hne (k + t + 1) (by omega)
        have hno' := hno (k + t + 1) (by omega) (by omega)
        have hsub : k + t + 1 - 1 = k + t := by omega
        rw [hsub] at hno'
        omega
    refine ⟨k, by omega, Or.inl fun j hj1 hj2 => ?_⟩
    have h := hinc (j - k) (by omega)
    have h1 : k + (j - k) = j := by omega
    rw [h1] at h
    exact h

private lemma strictMono_of_step {d : ℕ → ℕ} {a m : ℕ}
    (hstep : ∀ j, a ≤ j → j + 1 < a + m → d j < d (j + 1)) :
    ∀ {i j}, a ≤ i → i < j → j < a + m → d i < d j := by
  intro i j hi hij hj
  obtain ⟨k, hk⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  induction k generalizing j with
  | zero =>
    have : j = i + 1 := by omega
    rw [this]
    exact hstep i hi (by omega)
  | succ k ih =>
    have hprev := ih (j := i + k + 1) (by omega) (by omega) rfl
    have hnext := hstep (i + k + 1) (by omega) (by omega)
    have : j = i + k + 1 + 1 := by omega
    rw [this]
    exact lt_trans hprev hnext

private lemma strictAnti_of_step {d : ℕ → ℕ} {a m : ℕ}
    (hstep : ∀ j, a ≤ j → j + 1 < a + m → d (j + 1) < d j) :
    ∀ {i j}, a ≤ i → i < j → j < a + m → d j < d i := by
  intro i j hi hij hj
  obtain ⟨k, hk⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  induction k generalizing j with
  | zero =>
    have : j = i + 1 := by omega
    rw [this]
    exact hstep i hi (by omega)
  | succ k ih =>
    have hprev := ih (j := i + k + 1) (by omega) (by omega) rfl
    have hnext := hstep (i + k + 1) (by omega) (by omega)
    have : j = i + k + 1 + 1 := by omega
    rw [this]
    exact lt_trans hnext hprev

/-! ### Part 5: Clean top-level definition of the stepping-up coloring -/

private def isIncSeq {r : ℕ} (s : Fin r → ℕ) : Prop :=
  ∀ i : ℕ, (h : i + 1 < r) → s ⟨i, by omega⟩ < s ⟨i + 1, h⟩

private def isDecSeq {r : ℕ} (s : Fin r → ℕ) : Prop :=
  ∀ i : ℕ, (h : i + 1 < r) → s ⟨i + 1, h⟩ < s ⟨i, by omega⟩

private noncomputable def edgeSeq {r N : ℕ} (e : Finset (Fin (2 ^ N))) (he : e.card = r + 1) :
    Fin r → ℕ :=
  fun i =>
    let f := e.orderEmbOfFin he
    delta N (f ⟨i.1, by omega⟩).1 (f ⟨i.1 + 1, by omega⟩).1

private lemma edgeSeq_lt {r N : ℕ} (e : Finset (Fin (2 ^ N))) (he : e.card = r + 1) (i : Fin r) :
    edgeSeq e he i < N := by
  dsimp only [edgeSeq]
  let f := e.orderEmbOfFin he
  have hlt : (f ⟨i.1, by omega⟩).1 < (f ⟨i.1 + 1, by omega⟩).1 :=
    f.strictMono (show (⟨i.1, by omega⟩ : Fin (r + 1)) < ⟨i.1 + 1, by omega⟩ by simp [Fin.lt_def])
  exact (delta_bits_of_lt (f _).isLt (f _).isLt hlt).1

private noncomputable def edgeImage {r N : ℕ} (e : Finset (Fin (2 ^ N))) (he : e.card = r + 1) :
    Finset (Fin N) :=
  Finset.univ.image fun i : Fin r => ⟨edgeSeq e he i, edgeSeq_lt e he i⟩

private noncomputable def stepColor (r N : ℕ) (hr : 3 ≤ r) (φ : Finset (Fin N) → Bool)
    (e : Finset (Fin (2 ^ N))) : Bool :=
  if he : e.card = r + 1 then
    let s := edgeSeq e he
    if isIncSeq s ∨ isDecSeq s then
      φ (edgeImage e he)
    else if s ⟨0, by omega⟩ < s ⟨1, by omega⟩ ∧ s ⟨2, by omega⟩ < s ⟨1, by omega⟩ then
      true
    else
      false
  else
    false

private lemma stepColor_of_monotone {r N : ℕ} (hr : 3 ≤ r) (φ : Finset (Fin N) → Bool)
    {e : Finset (Fin (2 ^ N))} (he : e.card = r + 1)
    (hmon : isIncSeq (edgeSeq e he) ∨ isDecSeq (edgeSeq e he)) :
    stepColor r N hr φ e = φ (edgeImage e he) := by
  unfold stepColor
  rw [dif_pos he, if_pos hmon]

private lemma stepColor_of_local_max {r N : ℕ} (hr : 3 ≤ r) (φ : Finset (Fin N) → Bool)
    {e : Finset (Fin (2 ^ N))} (he : e.card = r + 1)
    (h01 : edgeSeq e he ⟨0, by omega⟩ < edgeSeq e he ⟨1, by omega⟩)
    (h21 : edgeSeq e he ⟨2, by omega⟩ < edgeSeq e he ⟨1, by omega⟩) :
    stepColor r N hr φ e = true := by
  have hnot : ¬ (isIncSeq (edgeSeq e he) ∨ isDecSeq (edgeSeq e he)) := by
    rintro (hi | hd)
    · have := hi 1 (by omega); omega
    · have := hd 0 (by omega); omega
  unfold stepColor
  rw [dif_pos he, if_neg hnot, if_pos ⟨h01, h21⟩]

private lemma stepColor_of_local_min {r N : ℕ} (hr : 3 ≤ r) (φ : Finset (Fin N) → Bool)
    {e : Finset (Fin (2 ^ N))} (he : e.card = r + 1)
    (h10 : edgeSeq e he ⟨1, by omega⟩ < edgeSeq e he ⟨0, by omega⟩)
    (h12 : edgeSeq e he ⟨1, by omega⟩ < edgeSeq e he ⟨2, by omega⟩) :
    stepColor r N hr φ e = false := by
  have hnot : ¬ (isIncSeq (edgeSeq e he) ∨ isDecSeq (edgeSeq e he)) := by
    rintro (hi | hd)
    · have := hi 0 (by omega); omega
    · have := hd 1 (by omega); omega
  have hnot_max : ¬ (edgeSeq e he ⟨0, by omega⟩ < edgeSeq e he ⟨1, by omega⟩ ∧
      edgeSeq e he ⟨2, by omega⟩ < edgeSeq e he ⟨1, by omega⟩) := by omega
  unfold stepColor
  rw [dif_pos he, if_neg hnot, if_neg hnot_max]

/-! ### Part 6: Erdős-Hajnal Stepping-Up Lower Bound -/

private lemma stepping_up_coloring_exists {r m n N : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m)
    (hn : 2 * m + r - 2 ≤ n)
    (φ : Finset (Fin N) → Bool)
    (hφ : ¬ ∃ (T : Finset (Fin N)), T.card = m ∧
      ∃ (color : Bool), ∀ (E : Finset (Fin N)), E ⊆ T → E.card = r → φ E = color) :
    ∃ (χ : Finset (Fin (2 ^ N)) → Bool),
      ¬ ∃ (S : Finset (Fin (2 ^ N))), S.card = n ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin (2 ^ N))), e ⊆ S → e.card = r + 1 → χ e = color := by
  refine ⟨stepColor r N hr φ, ?_⟩
  rintro ⟨S, hSc, color, hSmono⟩
  let y : Fin n ↪o Fin (2 ^ N) := S.orderEmbOfFin hSc
  let d : ℕ → ℕ := fun j =>
    if hj : j + 1 < n then delta N (y ⟨j, by omega⟩).1 (y ⟨j + 1, hj⟩).1 else 0
  let L : ℕ := n - r + 2
  have hL_le : L ≤ n - 1 := by omega
  have h2m_le : 2 * m ≤ L := by omega
  have hd_eq : ∀ j, (hj : j + 1 < n) →
      d j = delta N (y ⟨j, by omega⟩).1 (y ⟨j + 1, hj⟩).1 := fun j hj => dif_pos hj
  have hd_ltN : ∀ j, j + 1 < n → d j < N := by
    intro j hj
    rw [hd_eq j hj]
    exact (delta_bits_of_lt (y _).isLt (y _).isLt
      (y.strictMono (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ by simp [Fin.lt_def]))).1
  have hd_ne : ∀ j, j + 1 < L → d j ≠ d (j + 1) := by
    intro j hj
    rw [hd_eq j (by omega), hd_eq (j + 1) (by omega)]
    exact delta_ne_consecutive (y _).isLt (y _).isLt (y _).isLt
      (y.strictMono (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, by omega⟩ by simp [Fin.lt_def]))
      (y.strictMono (show (⟨j + 1, by omega⟩ : Fin n) < ⟨j + 2, by omega⟩ by simp [Fin.lt_def]))
  -- Extract a contiguous monotone block d[a .. a+m-1] of length m
  have hblock : ∃ a, a + m ≤ L ∧
      ((∀ j, a ≤ j → j + 1 < a + m → d j < d (j + 1)) ∨
       (∀ j, a ≤ j → j + 1 < a + m → d (j + 1) < d j)) := by
    have hwin : ∀ (k : ℕ), 1 ≤ k → k + 1 < L →
        ∃ (e : Finset (Fin (2 ^ N))) (hec : e.card = r + 1), e ⊆ S ∧
          edgeSeq e hec ⟨0, by omega⟩ = d (k - 1) ∧
          edgeSeq e hec ⟨1, by omega⟩ = d k ∧
          edgeSeq e hec ⟨2, by omega⟩ = d (k + 1) := by
      intro k hk1 hk2
      let g : Fin (r + 1) → Fin (2 ^ N) := fun i => y ⟨k - 1 + i.1, by omega⟩
      have hg_mono : StrictMono g := by
        intro i₁ i₂ hi
        have hi' : i₁.1 < i₂.1 := hi
        exact y.strictMono (show (⟨k - 1 + i₁.1, by omega⟩ : Fin n) < ⟨k - 1 + i₂.1, by omega⟩ by
          simp [Fin.lt_def]; omega)
      let e : Finset (Fin (2 ^ N)) := Finset.univ.image g
      have hec : e.card = r + 1 := by
        rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_fin]
      have heS : e ⊆ S := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.orderEmbOfFin_mem S hSc _
      have hf_eq : ∀ i : Fin (r + 1), e.orderEmbOfFin hec i = g i :=
        orderEmbOfFin_image_eq g hg_mono hec
      refine ⟨e, hec, heS, ?_, ?_, ?_⟩
      · dsimp only [edgeSeq]
        rw [hf_eq, hf_eq, hd_eq (k - 1) (by omega)]
        have h0 : (⟨k - 1 + 0, by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ := Fin.ext (by omega)
        simp only [g, h0]
      · dsimp only [edgeSeq]
        rw [hf_eq, hf_eq, hd_eq k (by omega)]
        have h1 : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by omega)
        have h2 : (⟨k - 1 + 2, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ := Fin.ext (by omega)
        simp only [g, h1, h2]
      · dsimp only [edgeSeq]
        rw [hf_eq, hf_eq, hd_eq (k + 1) (by omega)]
        have h2 : (⟨k - 1 + 2, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ := Fin.ext (by omega)
        have h3 : (⟨k - 1 + 3, by omega⟩ : Fin n) = ⟨k + 1 + 1, by omega⟩ := Fin.ext (by omega)
        simp only [g, h2, h3]
    cases color with
    | true =>
      refine monotone_block_of_no_local_min hm h2m_le hd_ne fun k hk1 hk2 hloc => ?_
      obtain ⟨e, hec, heS, h0, h1, h2⟩ := hwin k hk1 hk2
      have htrue : stepColor r N hr φ e = true := hSmono e heS hec
      have hfalse : stepColor r N hr φ e = false :=
        stepColor_of_local_min hr φ hec (by rw [h0, h1]; exact hloc.1) (by rw [h1, h2]; exact hloc.2)
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    | false =>
      refine monotone_block_of_no_local_max hm h2m_le hd_ne fun k hk1 hk2 hloc => ?_
      obtain ⟨e, hec, heS, h0, h1, h2⟩ := hwin k hk1 hk2
      have hfalse : stepColor r N hr φ e = false := hSmono e heS hec
      have htrue : stepColor r N hr φ e = true :=
        stepColor_of_local_max hr φ hec (by rw [h0, h1]; exact hloc.1) (by rw [h1, h2]; exact hloc.2)
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
  -- Derive a monochromatic m-subset T ⊆ Fin N under φ from the monotone block
  obtain ⟨a, haL, hmon⟩ := hblock
  let dfin : Fin m → Fin N := fun t => ⟨d (a + t.1), hd_ltN (a + t.1) (by omega)⟩
  let T : Finset (Fin N) := Finset.univ.image dfin
  rcases hmon with hinc | hdec
  · -- Strictly increasing block d[a .. a+m-1]
    have hstrict : StrictMono dfin := by
      intro t₁ t₂ ht
      have ht' : t₁.1 < t₂.1 := ht
      have ht2 : t₂.1 < m := t₂.isLt
      exact strictMono_of_step hinc (by omega) (by omega) (by omega)
    have hTc : T.card = m := by
      rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_fin]
    apply hφ
    refine ⟨T, hTc, color, fun E hET hEc => ?_⟩
    let eEmb := E.orderEmbOfFin hEc
    have hex_idx : ∀ q : Fin r, ∃ t : Fin m, dfin t = eEmb q := by
      intro q
      have hmem : eEmb q ∈ T := hET (Finset.orderEmbOfFin_mem E hEc q)
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hmem
      exact ⟨t, ht⟩
    let idx : Fin r → Fin m := fun q => (hex_idx q).choose
    have hidx_eq : ∀ q : Fin r, dfin (idx q) = eEmb q := fun q => (hex_idx q).choose_spec
    have hidx_mono : StrictMono idx := by
      intro q₁ q₂ hq
      have hlt : dfin (idx q₁) < dfin (idx q₂) := by
        rw [hidx_eq, hidx_eq]
        exact eEmb.strictMono hq
      rcases lt_trichotomy (idx q₁) (idx q₂) with h | h | h
      · exact h
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact absurd (lt_trans hlt (hstrict h)) (lt_irrefl _)
    let g : Fin (r + 1) → Fin (2 ^ N) := fun q =>
      if hq : q.1 = 0 then y ⟨a + (idx ⟨0, by omega⟩).1, by omega⟩
      else y ⟨a + (idx ⟨q.1 - 1, by omega⟩).1 + 1, by omega⟩
    have hg0 : g ⟨0, by omega⟩ = y ⟨a + (idx ⟨0, by omega⟩).1, by omega⟩ := dif_pos rfl
    have hgs : ∀ (t : ℕ) (ht : t < r),
        g ⟨t + 1, by omega⟩ = y ⟨a + (idx ⟨t, ht⟩).1 + 1, by omega⟩ := by
      intro t ht
      dsimp only [g]
      rw [dif_neg (Nat.succ_ne_zero t)]
      congr 1
      refine Fin.ext ?_
      have heq : (⟨t + 1 - 1, by omega⟩ : Fin r) = ⟨t, ht⟩ := Fin.ext (by omega)
      rw [heq]
    have hg_mono : StrictMono g := by
      intro q₁ q₂ hq
      have hq' : q₁.1 < q₂.1 := hq
      have hq2 : q₂.1 < r + 1 := q₂.isLt
      dsimp only [g]
      split_ifs with h1 h2 h2
      · omega
      · apply y.strictMono
        simp only [Fin.lt_def]
        have hle : (idx ⟨0, by omega⟩).1 ≤ (idx ⟨q₂.1 - 1, by omega⟩).1 :=
          hidx_mono.monotone (show (⟨0, by omega⟩ : Fin r) ≤ ⟨q₂.1 - 1, by omega⟩ by simp [Fin.le_def])
        omega
      · omega
      · apply y.strictMono
        simp only [Fin.lt_def]
        have hlt : (idx ⟨q₁.1 - 1, by omega⟩).1 < (idx ⟨q₂.1 - 1, by omega⟩).1 :=
          hidx_mono (show (⟨q₁.1 - 1, by omega⟩ : Fin r) < ⟨q₂.1 - 1, by omega⟩ by
            simp [Fin.lt_def]; omega)
        omega
    let e : Finset (Fin (2 ^ N)) := Finset.univ.image g
    have hec : e.card = r + 1 := by
      rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_fin]
    have heS : e ⊆ S := by
      intro x hx
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [g]
      split_ifs <;> exact Finset.orderEmbOfFin_mem S hSc _
    have hcol := hSmono e heS hec
    have hf_eq : ∀ q : Fin (r + 1), e.orderEmbOfFin hec q = g q :=
      orderEmbOfFin_image_eq g hg_mono hec
    have hδ_val : ∀ q : Fin r, edgeSeq e hec q = (eEmb q).1 := by
      intro q
      dsimp only [edgeSeq]
      rw [hf_eq, hf_eq]
      by_cases hq0 : q.1 = 0
      · have hqeq : q = ⟨0, by omega⟩ := Fin.ext hq0
        subst hqeq
        rw [hg0, hgs 0 (by omega), ← hd_eq (a + (idx ⟨0, by omega⟩).1) (by omega)]
        exact congrArg Fin.val (hidx_eq ⟨0, by omega⟩).symm
      · have hq1 : q.1 - 1 < r := by have := q.isLt; omega
        have hqeq : (⟨q.1, by omega⟩ : Fin (r + 1)) = ⟨(q.1 - 1) + 1, by omega⟩ := Fin.ext (by omega)
        rw [hqeq, hgs (q.1 - 1) hq1, hgs q.1 q.isLt]
        have hlt_idx : (idx ⟨q.1 - 1, hq1⟩).1 < (idx q).1 :=
          hidx_mono (show (⟨q.1 - 1, hq1⟩ : Fin r) < q by simp [Fin.lt_def]; omega)
        have hq_idx_lt : (idx q).1 < m := (idx q).isLt
        have hchain := delta_chain_inc y y.strictMono
          (a := a + (idx ⟨q.1 - 1, hq1⟩).1 + 1) (b := a + (idx q).1 + 1)
          (by omega) (by omega) (fun j hj1 hj2 => by
            have := hinc j (by omega) (by omega)
            rwa [hd_eq j (by omega), hd_eq (j + 1) (by omega)] at this)
        have heq_b : (⟨a + (idx q).1 + 1 - 1, by omega⟩ : Fin n) = ⟨a + (idx q).1, by omega⟩ :=
          Fin.ext (by omega)
        have hq_same : (⟨q.1, q.isLt⟩ : Fin r) = q := rfl
        rw [hq_same, hchain, heq_b, ← hd_eq (a + (idx q).1) (by omega)]
        exact congrArg Fin.val (hidx_eq q).symm
    have hisInc : isIncSeq (edgeSeq e hec) := by
      intro i hi
      rw [hδ_val ⟨i, by omega⟩, hδ_val ⟨i + 1, hi⟩]
      exact eEmb.strictMono (show (⟨i, by omega⟩ : Fin r) < ⟨i + 1, hi⟩ by simp [Fin.lt_def])
    have hD_eq : edgeImage e hec = E := by
      ext x
      constructor
      · intro hx
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
        have hx' : (⟨edgeSeq e hec q, edgeSeq_lt e hec q⟩ : Fin N) = eEmb q :=
          Fin.ext (hδ_val q)
        rw [hx']
        exact Finset.orderEmbOfFin_mem E hEc q
      · intro hx
        have hx' : x ∈ (E : Set (Fin N)) := hx
        rw [← Finset.range_orderEmbOfFin E hEc] at hx'
        obtain ⟨q, rfl⟩ := hx'
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, Fin.ext (hδ_val q)⟩
    rw [stepColor_of_monotone hr φ hec (Or.inl hisInc), hD_eq] at hcol
    exact hcol
  · -- Strictly decreasing block d[a .. a+m-1]
    have hstrict : StrictAnti dfin := by
      intro t₁ t₂ ht
      have ht' : t₁.1 < t₂.1 := ht
      have ht2 : t₂.1 < m := t₂.isLt
      exact strictAnti_of_step hdec (by omega) (by omega) (by omega)
    have hTc : T.card = m := by
      rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_fin]
    apply hφ
    refine ⟨T, hTc, color, fun E hET hEc => ?_⟩
    let eEmb := E.orderEmbOfFin hEc
    have hex_idx : ∀ q : Fin r, ∃ t : Fin m, dfin t = eEmb ⟨r - 1 - q.1, by omega⟩ := by
      intro q
      have hmem : eEmb ⟨r - 1 - q.1, by omega⟩ ∈ T :=
        hET (Finset.orderEmbOfFin_mem E hEc ⟨r - 1 - q.1, by omega⟩)
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hmem
      exact ⟨t, ht⟩
    let idx : Fin r → Fin m := fun q => (hex_idx q).choose
    have hidx_eq : ∀ q : Fin r, dfin (idx q) = eEmb ⟨r - 1 - q.1, by omega⟩ :=
      fun q => (hex_idx q).choose_spec
    have hidx_mono : StrictMono idx := by
      intro q₁ q₂ hq
      have hq' : q₁.1 < q₂.1 := hq
      have hq2 : q₂.1 < r := q₂.isLt
      have hgt : dfin (idx q₂) < dfin (idx q₁) := by
        rw [hidx_eq, hidx_eq]
        exact eEmb.strictMono (show (⟨r - 1 - q₂.1, by omega⟩ : Fin r) < ⟨r - 1 - q₁.1, by omega⟩ by
          simp [Fin.lt_def]; omega)
      rcases lt_trichotomy (idx q₁) (idx q₂) with h | h | h
      · exact h
      · rw [h] at hgt; exact absurd hgt (lt_irrefl _)
      · exact absurd (lt_trans hgt (hstrict h)) (lt_irrefl _)
    let g : Fin (r + 1) → Fin (2 ^ N) := fun q =>
      if hq : q.1 < r then y ⟨a + (idx ⟨q.1, hq⟩).1, by omega⟩
      else y ⟨a + (idx ⟨r - 1, by omega⟩).1 + 1, by omega⟩
    have hglt : ∀ (t : ℕ) (ht : t < r),
        g ⟨t, by omega⟩ = y ⟨a + (idx ⟨t, ht⟩).1, by omega⟩ := fun t ht => dif_pos ht
    have hglast : g ⟨r, by omega⟩ = y ⟨a + (idx ⟨r - 1, by omega⟩).1 + 1, by omega⟩ :=
      dif_neg (by omega)
    have hg_mono : StrictMono g := by
      intro q₁ q₂ hq
      have hq' : q₁.1 < q₂.1 := hq
      have hq1 : q₁.1 < r + 1 := q₁.isLt
      have hq2 : q₂.1 < r + 1 := q₂.isLt
      dsimp only [g]
      split_ifs with h1 h2 h2
      · apply y.strictMono
        simp only [Fin.lt_def]
        have hlt : (idx ⟨q₁.1, h1⟩).1 < (idx ⟨q₂.1, h2⟩).1 :=
          hidx_mono (show (⟨q₁.1, h1⟩ : Fin r) < ⟨q₂.1, h2⟩ by simp [Fin.lt_def]; exact hq')
        omega
      · apply y.strictMono
        simp only [Fin.lt_def]
        have hle : (idx ⟨q₁.1, h1⟩).1 ≤ (idx ⟨r - 1, by omega⟩).1 :=
          hidx_mono.monotone (show (⟨q₁.1, h1⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ by
            simp [Fin.le_def]; omega)
        omega
      · omega
      · omega
    let e : Finset (Fin (2 ^ N)) := Finset.univ.image g
    have hec : e.card = r + 1 := by
      rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_fin]
    have heS : e ⊆ S := by
      intro x hx
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [g]
      split_ifs <;> exact Finset.orderEmbOfFin_mem S hSc _
    have hcol := hSmono e heS hec
    have hf_eq : ∀ q : Fin (r + 1), e.orderEmbOfFin hec q = g q :=
      orderEmbOfFin_image_eq g hg_mono hec
    have hδ_val : ∀ q : Fin r, edgeSeq e hec q = (eEmb ⟨r - 1 - q.1, by omega⟩).1 := by
      intro q
      dsimp only [edgeSeq]
      rw [hf_eq, hf_eq]
      by_cases hq1 : q.1 + 1 < r
      · rw [hglt q.1 q.isLt, hglt (q.1 + 1) hq1]
        have hq_same : (⟨q.1, q.isLt⟩ : Fin r) = q := rfl
        rw [hq_same]
        have hlt_idx : (idx q).1 < (idx ⟨q.1 + 1, hq1⟩).1 :=
          hidx_mono (show q < ⟨q.1 + 1, hq1⟩ by simp [Fin.lt_def])
        have hidx_lt : (idx ⟨q.1 + 1, hq1⟩).1 < m := (idx ⟨q.1 + 1, hq1⟩).isLt
        have hchain := delta_chain_dec y y.strictMono
          (a := a + (idx q).1) (b := a + (idx ⟨q.1 + 1, hq1⟩).1)
          (by omega) (by omega) (fun j hj1 hj2 => by
            have := hdec j (by omega) (by omega)
            rwa [hd_eq j (by omega), hd_eq (j + 1) (by omega)] at this)
        rw [hchain, ← hd_eq (a + (idx q).1) (by omega)]
        exact congrArg Fin.val (hidx_eq q).symm
      · have hqr : q.1 = r - 1 := by have := q.isLt; omega
        have hqeq : q = ⟨r - 1, by omega⟩ := Fin.ext hqr
        subst hqeq
        have hr_eq : (⟨r - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext (by omega)
        rw [hglt (r - 1) (by omega), hr_eq, hglast, ← hd_eq (a + (idx ⟨r - 1, by omega⟩).1) (by omega)]
        exact congrArg Fin.val (hidx_eq ⟨r - 1, by omega⟩).symm
    have hisDec : isDecSeq (edgeSeq e hec) := by
      intro i hi
      rw [hδ_val ⟨i, by omega⟩, hδ_val ⟨i + 1, hi⟩]
      exact eEmb.strictMono (show (⟨r - 1 - (i + 1), by omega⟩ : Fin r) < ⟨r - 1 - i, by omega⟩ by
        simp [Fin.lt_def]; omega)
    have hD_eq : edgeImage e hec = E := by
      ext x
      constructor
      · intro hx
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
        have hx' : (⟨edgeSeq e hec q, edgeSeq_lt e hec q⟩ : Fin N) =
            eEmb ⟨r - 1 - q.1, by omega⟩ := Fin.ext (hδ_val q)
        rw [hx']
        exact Finset.orderEmbOfFin_mem E hEc _
      · intro hx
        have hx' : x ∈ (E : Set (Fin N)) := hx
        rw [← Finset.range_orderEmbOfFin E hEc] at hx'
        obtain ⟨q, rfl⟩ := hx'
        have hq_lt : q.1 < r := q.isLt
        refine Finset.mem_image.mpr ⟨⟨r - 1 - q.1, by omega⟩, Finset.mem_univ _, ?_⟩
        refine Fin.ext ?_
        rw [hδ_val ⟨r - 1 - q.1, by omega⟩]
        have hback : (⟨r - 1 - (r - 1 - q.1), by omega⟩ : Fin r) = q := Fin.ext (by omega)
        rw [hback]
    rw [stepColor_of_monotone hr φ hec (Or.inr hisDec), hD_eq] at hcol
    exact hcol

/-! ### Part 7: Numeric bridge `exp (R / 2) ≤ 2 ^ (R - 1)` for `R ≥ 7` -/

private lemma exp_nat_eq_pow (k : ℕ) : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Real.exp_add, ih, pow_succ]

private lemma exp_half_le_two_pow_pred {R : ℕ} (hR : 7 ≤ R) :
    Real.exp ((R : ℝ) / 2) ≤ ((2 ^ (R - 1) : ℕ) : ℝ) := by
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h34 : ∀ k : ℕ, 7 ≤ k → (3 : ℝ) ^ k ≤ (4 : ℝ) ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]
      have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ (k - 1) := by positivity
      nlinarith
  have hsq_lhs : (Real.exp ((R : ℝ) / 2)) ^ 2 = Real.exp (R : ℝ) := by
    rw [sq, ← Real.exp_add, add_halves]
  have hsq_rhs : (((2 ^ (R - 1) : ℕ) : ℝ)) ^ 2 = (4 : ℝ) ^ (R - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm (R - 1) 2, pow_mul]
    norm_num
  have hsq_le : (Real.exp ((R : ℝ) / 2)) ^ 2 ≤ (((2 ^ (R - 1) : ℕ) : ℝ)) ^ 2 := by
    rw [hsq_lhs, hsq_rhs, exp_nat_eq_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 R).trans (h34 R hR)
  have hlhs_nn : 0 ≤ Real.exp ((R : ℝ) / 2) := (Real.exp_pos _).le
  have hrhs_nn : 0 ≤ ((2 ^ (R - 1) : ℕ) : ℝ) := by positivity
  nlinarith

private lemma main_stepping_up : OMA.R_Erdos562_erdos_562_R1_H2_R1.H2 := by
  intro r hr
  refine Filter.eventually_atTop.mpr ⟨4 * r + 16, fun n hn => ?_⟩
  let m : ℕ := n / 4
  have hm_ge : 7 ≤ m := by omega
  have h2mr : 2 * m + r - 2 ≤ n := by omega
  let R : ℕ := hypergraphRamsey r m
  have hR_ge_m : m ≤ R := le_hypergraphRamsey r m (ramseySet_nonempty r m)
  have hR_ge7 : 7 ≤ R := le_trans hm_ge hR_ge_m
  let N : ℕ := R - 1
  have hN_lt : N < R := by omega
  have hN_not_mem : N ∉ { k | ∀ (c : Finset (Fin k) → Bool),
      ∃ (S : Finset (Fin k)), S.card = m ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin k)), e ⊆ S → e.card = r → c e = color } := by
    intro h
    have hle : R ≤ N := Nat.sInf_le h
    omega
  simp only [Set.mem_setOf_eq, not_forall] at hN_not_mem
  obtain ⟨φ, hφ⟩ := hN_not_mem
  obtain ⟨χ, hχ⟩ := stepping_up_coloring_exists hr (by omega : 1 ≤ m) h2mr φ hφ
  have hpow_le : 2 ^ N ≤ hypergraphRamsey (r + 1) n := by
    refine le_csInf (ramseySet_nonempty (r + 1) n) fun M hM => ?_
    by_contra hlt
    have hM_lt : M < 2 ^ N := by omega
    let emb : Fin M ↪ Fin (2 ^ N) := ⟨fun i => ⟨i.1, lt_trans i.isLt hM_lt⟩, fun a b h =>
      Fin.ext (congrArg Fin.val h)⟩
    let χM : Finset (Fin M) → Bool := fun e => χ (e.map emb)
    obtain ⟨S, hSc, color, hSmono⟩ := hM χM
    apply hχ
    refine ⟨S.map emb, by rw [Finset.card_map, hSc], color, fun e heS hec => ?_⟩
    let e0 : Finset (Fin M) := S.filter fun x => emb x ∈ e
    have he0_map : e0.map emb = e := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp (heS hy)
        exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hy⟩, rfl⟩
    have he0_sub : e0 ⊆ S := Finset.filter_subset _ S
    have he0_card : e0.card = r + 1 := by
      rw [← Finset.card_map emb, he0_map, hec]
    have h1 := hSmono e0 he0_sub he0_card
    simpa [χM, he0_map] using h1
  have hpow_R : ((2 ^ N : ℕ) : ℝ) ≤ (hypergraphRamsey (r + 1) n : ℝ) := by
    exact_mod_cast hpow_le
  exact (exp_half_le_two_pow_pred hR_ge7).trans hpow_R

end Erdos562_R1_H2_R1_H2_Proof

theorem OMA.solution : OMA.R_Erdos562_erdos_562_R1_H2_R1.H2 :=
  Erdos562_R1_H2_R1_H2_Proof.main_stepping_up
