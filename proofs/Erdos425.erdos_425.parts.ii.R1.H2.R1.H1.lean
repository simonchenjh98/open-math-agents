import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1_H2_R1

namespace OMA.Erdos425_R2_H1_Proof
open Finset
open scoped Classical

private lemma card_primes_range (m : ℕ) :
    ((Finset.range m).filter Nat.Prime).card = Nat.count Nat.Prime m := by
  induction m with
  | zero => simp [Nat.count_zero]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Nat.count_succ]
    by_cases hp : Nat.Prime m
    · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem (by simp), ih]
    · rw [if_neg hp, if_neg hp, add_zero, ih]

private lemma card_lt_pairs_eq (B : Finset ℕ) :
    2 * ((B ×ˢ B).filter (fun p => p.1 < p.2)).card = B.card * (B.card - 1) := by
  let P₁ := (B ×ˢ B).filter (fun p => p.1 < p.2)
  let P₂ := (B ×ˢ B).filter (fun p => p.2 < p.1)
  let D := (B ×ˢ B).filter (fun p => p.1 = p.2)
  have hP12 : P₁.card = P₂.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hDB : D.card = B.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    · intro x hx
      refine ⟨(x, x), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hx⟩, rfl⟩
  have hd12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hd12D : Disjoint (P₁ ∪ P₂) D := by
    rw [Finset.disjoint_left]
    intro p hp12 hpD
    have hD := (Finset.mem_filter.mp hpD).2
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · have h1 := (Finset.mem_filter.mp hp1).2; omega
    · have h2 := (Finset.mem_filter.mp hp2).2; omega
  have hunion : (P₁ ∪ P₂) ∪ D = B ×ˢ B := by
    ext p
    simp only [P₁, P₂, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd12D, Finset.card_union_of_disjoint hd12,
    Finset.card_product, ← hP12, hDB] at hcard
  cases hBc : B.card with
  | zero =>
    rw [hBc] at hcard
    change 2 * P₁.card = 0 * (0 - 1)
    omega
  | succ m =>
    rw [hBc] at hcard
    change 2 * P₁.card = (m + 1) * m
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private lemma weighted_cs {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (sq_nonneg _)
  have h1 : ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, (a i * b i ^ 2) * a j) -
      2 * (∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j)) +
      (∑ i ∈ s, ∑ j ∈ s, a i * (a j * b j ^ 2)) := by
    have hterm : ∀ i j : ι, a i * a j * (b i - b j) ^ 2 =
        (a i * b i ^ 2) * a j - 2 * ((a i * b i) * (a j * b j)) + a i * (a j * b j ^ 2) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hm : ∑ i ∈ s, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j)) =
        2 * ∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    linarith
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (a i * b i ^ 2) * a j = (∑ i ∈ s, a i * b i ^ 2) * (∑ j ∈ s, a j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, a i * (a j * b j ^ 2) = (∑ i ∈ s, a i) * (∑ j ∈ s, a j * b j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h4 : ∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j) = (∑ i ∈ s, a i * b i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  linarith

private lemma cs_nat_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have hR : ((∑ i ∈ s, f i : ℕ) : ℝ) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ((f i : ℕ) : ℝ) ^ 2 := by
    have h := weighted_cs s (fun _ => (1 : ℝ)) (fun i => (f i : ℝ)) (fun _ _ => by norm_num)
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    simpa [Nat.cast_sum] using h
  exact_mod_cast hR

private lemma half_geom_sum_le (L : ℕ) :
    ∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have hexact : ∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k + 2 * ((1 : ℝ) / 2) ^ L = 2 := by
    induction L with
    | zero => norm_num
    | succ L ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hpos : 0 ≤ 2 * ((1 : ℝ) / 2) ^ L := by positivity
  linarith

private lemma no_three_common_neighbors {A U V : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hA : Erdos425.RProductsDistinct 2 A)
    (hU : ∀ u ∈ U, 1 ≤ u) (hV : ∀ v ∈ V, 1 ≤ v)
    (hEA : ∀ e ∈ E, e.1 * e.2 ∈ A)
    {v₁ v₂ : ℕ} (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) (hvlt : v₁ < v₂) :
    (U.filter (fun u => (u, v₁) ∈ E ∧ (u, v₂) ∈ E)).card ≤ 2 := by
  let W := U.filter (fun u => (u, v₁) ∈ E ∧ (u, v₂) ∈ E)
  have hcross : ∀ u₁ ∈ W, ∀ u₂ ∈ W, u₁ < u₂ → u₁ * v₂ = u₂ * v₁ := by
    intro u₁ hu₁ u₂ hu₂ hult
    obtain ⟨hu₁U, he11, he12⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨hu₂U, he21, he22⟩ := Finset.mem_filter.mp hu₂
    have hu1_pos : 1 ≤ u₁ := hU u₁ hu₁U
    have hu2_pos : 1 ≤ u₂ := hU u₂ hu₂U
    have hv1_pos : 1 ≤ v₁ := hV v₁ hv₁
    have hv2_pos : 1 ≤ v₂ := hV v₂ hv₂
    by_contra hne
    let S : Finset ℕ := {u₁ * v₁, u₂ * v₂}
    let T : Finset ℕ := {u₁ * v₂, u₂ * v₁}
    have hlt1 : u₁ * v₁ < u₁ * v₂ := Nat.mul_lt_mul_of_pos_left hvlt (by omega)
    have hlt2 : u₁ * v₁ < u₂ * v₁ := Nat.mul_lt_mul_of_pos_right hult (by omega)
    have hlt3 : u₁ * v₂ < u₂ * v₂ := Nat.mul_lt_mul_of_pos_right hult (by omega)
    have hSA : S ⊆ A := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hEA (u₁, v₁) he11
      · exact hEA (u₂, v₂) he22
    have hTA : T ⊆ A := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hEA (u₁, v₂) he12
      · exact hEA (u₂, v₁) he21
    have hSc : S.card = 2 := Finset.card_pair (ne_of_lt (lt_trans hlt1 hlt3))
    have hTc : T.card = 2 := Finset.card_pair hne
    have hprod : S.prod id = T.prod id := by
      dsimp only [S, T]
      rw [Finset.prod_pair (ne_of_lt (lt_trans hlt1 hlt3)), Finset.prod_pair hne]
      simp only [id_eq]
      ring
    have hST : S = T := hA hSA hTA hSc hTc hprod
    have hmem : u₁ * v₁ ∈ T := hST ▸ Finset.mem_insert_self (u₁ * v₁) _
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · omega
    · omega
  by_contra hgt
  have h3 : 3 ≤ W.card := by omega
  have hW1 : W.Nonempty := Finset.card_pos.mp (by omega)
  let u₁ := W.min' hW1
  have hu₁W : u₁ ∈ W := Finset.min'_mem W hW1
  let W' := W.erase u₁
  have hW'c : W'.card = W.card - 1 := Finset.card_erase_of_mem hu₁W
  have hW2 : W'.Nonempty := Finset.card_pos.mp (by omega)
  let u₂ := W'.min' hW2
  have hu₂W' : u₂ ∈ W' := Finset.min'_mem W' hW2
  have hu₂W : u₂ ∈ W := (Finset.mem_erase.mp hu₂W').2
  have hu₁₂ : u₁ < u₂ := lt_of_le_of_ne (Finset.min'_le W u₂ hu₂W) (Finset.mem_erase.mp hu₂W').1.symm
  let W'' := W'.erase u₂
  have hW''c : W''.card = W'.card - 1 := Finset.card_erase_of_mem hu₂W'
  have hW3 : W''.Nonempty := Finset.card_pos.mp (by omega)
  let u₃ := W''.min' hW3
  have hu₃W'' : u₃ ∈ W'' := Finset.min'_mem W'' hW3
  have hu₃W' : u₃ ∈ W' := (Finset.mem_erase.mp hu₃W'').2
  have hu₃W : u₃ ∈ W := (Finset.mem_erase.mp hu₃W').2
  have hu₂₃ : u₂ < u₃ := lt_of_le_of_ne (Finset.min'_le W' u₃ hu₃W') (Finset.mem_erase.mp hu₃W'').1.symm
  have hu₁₃ : u₁ < u₃ := lt_trans hu₁₂ hu₂₃
  have heq12 : u₁ * v₂ = u₂ * v₁ := hcross u₁ hu₁W u₂ hu₂W hu₁₂
  have heq13 : u₁ * v₂ = u₃ * v₁ := hcross u₁ hu₁W u₃ hu₃W hu₁₃
  have hv1_pos : 0 < v₁ := by have := hV v₁ hv₁; omega
  have heq23 : u₂ = u₃ := Nat.eq_of_mul_eq_mul_right hv1_pos (heq12.symm.trans heq13)
  omega

private lemma kst_bound {A U V : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hA : Erdos425.RProductsDistinct 2 A)
    (hU : ∀ u ∈ U, 1 ≤ u) (hV : ∀ v ∈ V, 1 ≤ v)
    (hEsub : E ⊆ U ×ˢ V)
    (hEA : ∀ e ∈ E, e.1 * e.2 ∈ A) :
    let deg (u : ℕ) := (V.filter (fun v => (u, v) ∈ E)).card
    let exc := ∑ u ∈ U, (deg u - 1)
    E.card ≤ U.card + exc ∧ exc ^ 2 ≤ 2 * U.card * V.card ^ 2 := by
  dsimp only
  let deg (u : ℕ) := (V.filter (fun v => (u, v) ∈ E)).card
  let exc := ∑ u ∈ U, (deg u - 1)
  have hE_eq : E = (U ×ˢ V).filter (fun e => e ∈ E) := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hEsub h, h⟩, fun h => h.2⟩
  have hE_sum : E.card = ∑ u ∈ U, deg u := by
    rw [hE_eq, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [deg]
    rw [Finset.card_filter]
  have hpart1 : E.card ≤ U.card + exc := by
    rw [hE_sum]
    have hle : ∑ u ∈ U, deg u ≤ ∑ u ∈ U, (1 + (deg u - 1)) :=
      Finset.sum_le_sum fun u _ => by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
    exact hle
  let VP := (V ×ˢ V).filter (fun p => p.1 < p.2)
  have hQ_lhs : ∑ u ∈ U, 2 * (VP.filter (fun p => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card =
      ∑ u ∈ U, deg u * (deg u - 1) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    let N := V.filter (fun v => (u, v) ∈ E)
    have hset : VP.filter (fun p => (u, p.1) ∈ E ∧ (u, p.2) ∈ E) =
        (N ×ˢ N).filter (fun p => p.1 < p.2) := by
      ext p
      simp only [VP, N, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hset, card_lt_pairs_eq N]
  have hQ_double :
      ∑ u ∈ U, (VP.filter (fun p => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card =
      ∑ p ∈ VP, (U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hQ_rhs : ∑ p ∈ VP, (U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card ≤
      2 * VP.card := by
    calc ∑ p ∈ VP, (U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card
        ≤ ∑ _p ∈ VP, 2 := Finset.sum_le_sum fun p hp => by
          obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hmem
          exact no_three_common_neighbors hA hU hV hEA hv1 hv2 hlt
      _ = 2 * VP.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hVP_bound : 2 * VP.card ≤ V.card ^ 2 := by
    have h1 := card_lt_pairs_eq V
    have h2 : V.card * (V.card - 1) ≤ V.card * V.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [sq]
    exact h1.le.trans h2
  have hsum_exc_sq : ∑ u ∈ U, (deg u - 1) ^ 2 ≤ 2 * V.card ^ 2 := by
    have h1 : ∑ u ∈ U, (deg u - 1) ^ 2 ≤ ∑ u ∈ U, deg u * (deg u - 1) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : ∑ u ∈ U, deg u * (deg u - 1) =
        2 * ∑ p ∈ VP, (U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card := by
      rw [← hQ_lhs, ← Finset.mul_sum, hQ_double]
    have h3 : 2 * ∑ p ∈ VP, (U.filter (fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E)).card ≤
        2 * (2 * VP.card) := Nat.mul_le_mul_left 2 hQ_rhs
    have h4 : 2 * (2 * VP.card) ≤ 2 * V.card ^ 2 := Nat.mul_le_mul_left 2 hVP_bound
    omega
  have hpart2 : exc ^ 2 ≤ 2 * U.card * V.card ^ 2 := by
    have hcs := cs_nat_sq U (fun u => deg u - 1)
    have hmul : U.card * ∑ u ∈ U, (deg u - 1) ^ 2 ≤ U.card * (2 * V.card ^ 2) :=
      Nat.mul_le_mul_left U.card hsum_exc_sq
    calc exc ^ 2 ≤ U.card * ∑ u ∈ U, (deg u - 1) ^ 2 := hcs
      _ ≤ U.card * (2 * V.card ^ 2) := hmul
      _ = 2 * U.card * V.card ^ 2 := by ring
  exact ⟨hpart1, hpart2⟩

private lemma lt_four_pow : ∀ m : ℕ, m < 4 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := lt_four_pow m
    rw [pow_succ]
    omega

private lemma dyadic_shell_bound {A U_all : Finset ℕ} {E_all : Finset (ℕ × ℕ)} {S : ℕ}
    (hA : Erdos425.RProductsDistinct 2 A)
    (hS : 1 ≤ S)
    (hU_gt : ∀ u ∈ U_all, S < u)
    (hE_prop : ∀ e ∈ E_all, e.1 ∈ U_all ∧ 1 ≤ e.2 ∧ e.1 * e.2 < S ^ 2 ∧ e.1 * e.2 ∈ A) :
    ∃ exc : ℕ, E_all.card ≤ U_all.card + exc ∧ exc ^ 2 ≤ 32 * S ^ 3 := by
  let M : ℕ := U_all.sup id + 1
  let L : ℕ := M
  have hML : M ≤ 4 ^ L * S := by
    have h1 : M < 4 ^ L := lt_four_pow M
    have h2 : 4 ^ L ≤ 4 ^ L * S := Nat.le_mul_of_pos_right _ hS
    omega
  let Us (k : ℕ) : Finset ℕ := U_all.filter (fun u => 4 ^ k * S < u ∧ u ≤ 4 ^ (k + 1) * S)
  let Vs (k : ℕ) : Finset ℕ := Finset.Icc 1 (S / 4 ^ k)
  let Es (k : ℕ) : Finset (ℕ × ℕ) := E_all.filter (fun e => e.1 ∈ Us k)
  have hU_cover : ∀ u ∈ U_all, ∃ k ∈ Finset.range L, u ∈ Us k := by
    intro u hu
    have hu_lt : u < M := by
      have := Finset.le_sup (f := id) hu
      dsimp only [M]; omega
    have hex : ∃ t : ℕ, u ≤ 4 ^ t * S := ⟨L, by omega⟩
    let t := Nat.find hex
    have ht_le : u ≤ 4 ^ t * S := Nat.find_spec hex
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, pow_zero, one_mul] at ht_le
      have := hU_gt u hu
      omega
    let k := t - 1
    have htk : k + 1 = t := by omega
    have hk_lt : k < L := by
      have ht_le_L : t ≤ L := Nat.find_min' hex (by omega)
      omega
    have hk_gt : 4 ^ k * S < u := by
      have hnot : ¬ u ≤ 4 ^ k * S := Nat.find_min hex (by omega)
      omega
    refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hu, hk_gt, ?_⟩⟩
    rwa [htk]
  have hU_disj : Set.PairwiseDisjoint (Finset.range L : Set ℕ) Us := by
    intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 4 ^ (k₁ + 1) ≤ 4 ^ k₂ := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
      have hmul : 4 ^ (k₁ + 1) * S ≤ 4 ^ k₂ * S := Nat.mul_le_mul_right S hpow
      omega
    · have hpow : 4 ^ (k₂ + 1) ≤ 4 ^ k₁ := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
      have hmul : 4 ^ (k₂ + 1) * S ≤ 4 ^ k₁ * S := Nat.mul_le_mul_right S hpow
      omega
  have hU_sum : ∑ k ∈ Finset.range L, (Us k).card = U_all.card := by
    have hunion : (Finset.range L).biUnion Us = U_all := by
      ext u
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨k, _, hu⟩; exact (Finset.mem_filter.mp hu).1
      · intro hu; exact hU_cover u hu
    rw [← hunion, Finset.card_biUnion hU_disj]
  have hE_cover : E_all ⊆ (Finset.range L).biUnion Es := by
    intro e he
    obtain ⟨k, hk, hu⟩ := hU_cover e.1 (hE_prop e he).1
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨he, hu⟩⟩
  have hE_sum : E_all.card ≤ ∑ k ∈ Finset.range L, (Es k).card :=
    (Finset.card_le_card hE_cover).trans Finset.card_biUnion_le
  let excK (k : ℕ) : ℕ :=
    ∑ u ∈ Us k, (((Vs k).filter (fun v => (u, v) ∈ Es k)).card - 1)
  have hshell : ∀ k : ℕ, (Es k).card ≤ (Us k).card + excK k ∧
      (2 ^ k * excK k) ^ 2 ≤ 8 * S ^ 3 := by
    intro k
    have hUk_pos : ∀ u ∈ Us k, 1 ≤ u := fun u hu => by
      have := hU_gt u (Finset.mem_filter.mp hu).1; omega
    have hVk_pos : ∀ v ∈ Vs k, 1 ≤ v := fun v hv => (Finset.mem_Icc.mp hv).1
    have hEk_sub : Es k ⊆ Us k ×ˢ Vs k := by
      intro e he
      obtain ⟨heA, heU⟩ := Finset.mem_filter.mp he
      have hp := hE_prop e heA
      have hu_gt : 4 ^ k * S < e.1 := (Finset.mem_filter.mp heU).2.1
      have hv_mul : 4 ^ k * S * e.2 < S * S := by
        calc 4 ^ k * S * e.2 < e.1 * e.2 := Nat.mul_lt_mul_of_pos_right hu_gt hp.2.1
          _ < S ^ 2 := hp.2.2.1
          _ = S * S := sq S
      have hv_lt : 4 ^ k * e.2 < S := by
        have h1 : S * (4 ^ k * e.2) < S * S := by
          have : S * (4 ^ k * e.2) = 4 ^ k * S * e.2 := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left h1
      have hv_le : e.2 ≤ S / 4 ^ k :=
        (Nat.le_div_iff_mul_le (by positivity : 0 < 4 ^ k)).mpr (by
          have : e.2 * 4 ^ k = 4 ^ k * e.2 := mul_comm _ _
          omega)
      exact Finset.mem_product.mpr ⟨heU, Finset.mem_Icc.mpr ⟨hp.2.1, hv_le⟩⟩
    have hEk_A : ∀ e ∈ Es k, e.1 * e.2 ∈ A := fun e he => (hE_prop e (Finset.mem_filter.mp he).1).2.2.2
    have hkst := kst_bound hA hUk_pos hVk_pos hEk_sub hEk_A
    dsimp only at hkst
    refine ⟨hkst.1, ?_⟩
    have hUk_card : (Us k).card ≤ 4 * 4 ^ k * S := by
      have hsub : Us k ⊆ Finset.Ioc (4 ^ k * S) (4 ^ (k + 1) * S) := by
        intro u hu
        exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hu).2
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at h1
      have h2 : 4 ^ (k + 1) * S = 4 * 4 ^ k * S := by rw [pow_succ]; ring
      omega
    have hVk_card : 4 ^ k * (Vs k).card ≤ S := by
      have hc : (Vs k).card = S / 4 ^ k := by
        dsimp only [Vs]
        rw [Nat.card_Icc]
        omega
      rw [hc]
      exact Nat.mul_div_le S (4 ^ k)
    have h4pow : (2 ^ k * excK k) ^ 2 = 4 ^ k * excK k ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [h4pow]
    calc 4 ^ k * excK k ^ 2
        ≤ 4 ^ k * (2 * (Us k).card * (Vs k).card ^ 2) := Nat.mul_le_mul_left _ hkst.2
      _ ≤ 4 ^ k * (2 * (4 * 4 ^ k * S) * (Vs k).card ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hUk_card))
      _ = 8 * S * (4 ^ k * (Vs k).card) ^ 2 := by ring
      _ ≤ 8 * S * S ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hVk_card 2)
      _ = 8 * S ^ 3 := by ring
  let exc : ℕ := ∑ k ∈ Finset.range L, excK k
  refine ⟨exc, ?_, ?_⟩
  · calc E_all.card ≤ ∑ k ∈ Finset.range L, (Es k).card := hE_sum
      _ ≤ ∑ k ∈ Finset.range L, ((Us k).card + excK k) :=
          Finset.sum_le_sum fun k _ => (hshell k).1
      _ = (∑ k ∈ Finset.range L, (Us k).card) + exc := Finset.sum_add_distrib
      _ = U_all.card + exc := by rw [hU_sum]
  · have hR : ((exc : ℕ) : ℝ) ^ 2 ≤ (32 * S ^ 3 : ℕ) := by
      have hcs := weighted_cs (Finset.range L)
        (fun k => ((1 : ℝ) / 2) ^ k)
        (fun k => (2 : ℝ) ^ k * (excK k : ℝ))
        (fun k _ => by positivity)
      have hlhs : ∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k * ((2 : ℝ) ^ k * (excK k : ℝ)) =
          ((exc : ℕ) : ℝ) := by
        dsimp only [exc]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ((1 : ℝ) / 2) ^ k * (2 : ℝ) ^ k = 1 := by
          rw [← mul_pow]
          norm_num
        calc ((1 : ℝ) / 2) ^ k * ((2 : ℝ) ^ k * (excK k : ℝ))
            = (((1 : ℝ) / 2) ^ k * (2 : ℝ) ^ k) * (excK k : ℝ) := by ring
          _ = (excK k : ℝ) := by rw [h1, one_mul]
      have hgeom : ∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k ≤ 2 := half_geom_sum_le L
      have hrhs : ∑ k ∈ Finset.range L,
            ((1 : ℝ) / 2) ^ k * ((2 : ℝ) ^ k * (excK k : ℝ)) ^ 2 ≤
          2 * (8 * (S : ℝ) ^ 3) := by
        have hterm : ∀ k ∈ Finset.range L,
            ((1 : ℝ) / 2) ^ k * ((2 : ℝ) ^ k * (excK k : ℝ)) ^ 2 ≤
            ((1 : ℝ) / 2) ^ k * (8 * (S : ℝ) ^ 3) := by
          intro k _
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnat : ((2 ^ k * excK k) ^ 2 : ℕ) ≤ 8 * S ^ 3 := (hshell k).2
          have hcast : (((2 ^ k * excK k) ^ 2 : ℕ) : ℝ) ≤ ((8 * S ^ 3 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa [Nat.cast_pow, Nat.cast_mul] using hcast
        calc ∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k * ((2 : ℝ) ^ k * (excK k : ℝ)) ^ 2
            ≤ ∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k * (8 * (S : ℝ) ^ 3) :=
              Finset.sum_le_sum hterm
          _ = (∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k) * (8 * (S : ℝ) ^ 3) :=
              (Finset.sum_mul ..).symm
          _ ≤ 2 * (8 * (S : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hgeom (by positivity)
      rw [hlhs] at hcs
      have hprod : (∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k) *
            (∑ k ∈ Finset.range L, ((1 : ℝ) / 2) ^ k * ((2 : ℝ) ^ k * (excK k : ℝ)) ^ 2) ≤
          2 * (2 * (8 * (S : ℝ) ^ 3)) :=
        mul_le_mul hgeom hrhs
          (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (sq_nonneg _))
          (by norm_num)
      have hfin : ((exc : ℕ) : ℝ) ^ 2 ≤ 32 * (S : ℝ) ^ 3 := by linarith
      simpa [Nat.cast_mul, Nat.cast_pow] using hfin
    exact_mod_cast hR

private lemma smooth_factorization {n S T x : ℕ}
    (hnS : n ≤ S ^ 2) (hnT : n ≤ T ^ 3) (hTS : T ≤ S) (hT1 : 1 ≤ T)
    (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ S) :
    ∃ u v : ℕ, 1 ≤ u ∧ u ≤ S ∧ 1 ≤ v ∧ v ≤ T ^ 2 ∧ u * v = x := by
  by_cases hbig : ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ T < p
  · obtain ⟨p, hp, hpx, hTp⟩ := hbig
    obtain ⟨v, hv⟩ := hpx
    have hpS : p ≤ S := hsmooth p hp ⟨v, hv⟩
    have hp1 : 1 ≤ p := by have := hp.two_le; omega
    have hv1 : 1 ≤ v := by
      by_contra h0
      have hv0 : v = 0 := by omega
      rw [hv0, mul_zero] at hv
      omega
    have hvT2 : v ≤ T ^ 2 := by
      by_contra hgt
      have h1 : T ^ 2 + 1 ≤ v := by omega
      have h2 : T + 1 ≤ p := by omega
      have h3 : (T + 1) * (T ^ 2 + 1) ≤ p * v := Nat.mul_le_mul h2 h1
      have h4 : p * v ≤ T ^ 3 := by omega
      nlinarith
    exact ⟨p, v, hp1, hpS, hv1, hvT2, hv.symm⟩
  · have hTsmooth : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ T := by
      intro p hp hpx
      by_contra hgt
      exact hbig ⟨p, hp, hpx, by omega⟩
    by_cases hxT : x ≤ T
    · exact ⟨x, 1, hx1, hxT.trans hTS, le_rfl, by nlinarith, mul_one x⟩
    · have hex : ∃ a : ℕ, a ∣ x ∧ T < a := ⟨x, dvd_refl x, by omega⟩
      let a := Nat.find hex
      have ha_spec : a ∣ x ∧ T < a := Nat.find_spec hex
      have ha_ne1 : a ≠ 1 := by omega
      let p := a.minFac
      have hp_prime : p.Prime := Nat.minFac_prime ha_ne1
      have hp_dvd_a : p ∣ a := Nat.minFac_dvd a
      have hp_dvd_x : p ∣ x := hp_dvd_a.trans ha_spec.1
      have hp_le_T : p ≤ T := hTsmooth p hp_prime hp_dvd_x
      obtain ⟨a', ha'⟩ := hp_dvd_a
      have ha'_lt : a' < a := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        have ha'1 : 1 ≤ a' := by
          by_contra h0
          have : a' = 0 := by omega
          rw [this, mul_zero] at ha'
          omega
        nlinarith
      have ha'_dvd_a : a' ∣ a := ⟨p, by rw [ha', mul_comm]⟩
      have ha'_dvd_x : a' ∣ x := ha'_dvd_a.trans ha_spec.1
      have ha'_le_T : a' ≤ T := by
        by_contra hgt
        exact Nat.find_min hex ha'_lt ⟨ha'_dvd_x, by omega⟩
      have ha_le_T2 : a ≤ T ^ 2 := by
        rw [ha', sq]
        exact Nat.mul_le_mul hp_le_T ha'_le_T
      obtain ⟨b, hb⟩ := ha_spec.1
      have hb1 : 1 ≤ b := by
        by_contra h0
        have : b = 0 := by omega
        rw [this, mul_zero] at hb
        omega
      have hb_le_T2 : b ≤ T ^ 2 := by
        by_contra hgt
        have h1 : T ^ 2 + 1 ≤ b := by omega
        have h2 : T + 1 ≤ a := by omega
        have h3 : (T + 1) * (T ^ 2 + 1) ≤ a * b := Nat.mul_le_mul h2 h1
        have h4 : a * b ≤ T ^ 3 := by omega
        nlinarith
      have hab_min : a ≤ S ∨ b ≤ S := by
        by_contra hboth
        push_neg at hboth
        have h1 : (S + 1) * (S + 1) ≤ a * b := Nat.mul_le_mul hboth.1 hboth.2
        have h2 : a * b ≤ S ^ 2 := by omega
        nlinarith
      rcases hab_min with haS | hbS
      · exact ⟨a, b, by omega, haS, hb1, hb_le_T2, hb.symm⟩
      · exact ⟨b, a, hb1, hbS, by omega, ha_le_T2, by rw [mul_comm]; exact hb.symm⟩

private lemma add_pow_four_le (a b : ℕ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)]
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := Nat.mul_le_mul_left 4 h2
    _ = 8 * (a ^ 4 + b ^ 4) := by ring

private theorem main_H1 :
    OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1.H1 := by
  refine ⟨40000000, 16, ?_⟩
  intro n hn16 A hA_Icc hA_dist
  let S : ℕ := Nat.sqrt n + 1
  have hsqrt4 : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hS5 : 5 ≤ S := by dsimp only [S]; omega
  have hn_lt_S2 : n < S ^ 2 := by
    dsimp only [S]
    rw [sq]
    exact Nat.lt_succ_sqrt n
  have hS2_le : S ^ 2 ≤ 4 * n := by
    have h1 : S ≤ 2 * Nat.sqrt n := by dsimp only [S]; omega
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    calc S ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * (Nat.sqrt n * Nat.sqrt n) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 h2
  have hexT : ∃ t : ℕ, n ≤ t ^ 3 := ⟨n, by nlinarith⟩
  let T : ℕ := Nat.find hexT
  have hn_le_T3 : n ≤ T ^ 3 := Nat.find_spec hexT
  have hT3_ge : 3 ≤ T := by
    by_contra hlt
    have hle : T ≤ 2 := by omega
    have : T ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hTm1_lt : (T - 1) ^ 3 < n := by
    have hnot : ¬ n ≤ (T - 1) ^ 3 := Nat.find_min hexT (by omega)
    omega
  have hT3_le : T ^ 3 ≤ 8 * n := by
    have h1 : T ≤ 2 * (T - 1) := by omega
    calc T ^ 3 ≤ (2 * (T - 1)) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = 8 * (T - 1) ^ 3 := by ring
      _ ≤ 8 * n := Nat.mul_le_mul_left 8 (le_of_lt hTm1_lt)
  have hTS : T ≤ S := by
    refine Nat.find_min' hexT ?_
    calc n ≤ S ^ 2 := le_of_lt hn_lt_S2
      _ = S ^ 2 * 1 := (mul_one _).symm
      _ ≤ S ^ 2 * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hT8_le : T ^ 8 ≤ 512 * n ^ 3 := by
    by_contra hgt
    have hlt : 512 * n ^ 3 < T ^ 8 := by omega
    have hpow : (512 * n ^ 3) ^ 3 < (T ^ 8) ^ 3 :=
      Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
    have hupper : (T ^ 8) ^ 3 ≤ (512 * n ^ 3) ^ 3 := by
      calc (T ^ 8) ^ 3 = (T ^ 3) ^ 8 := by ring
        _ ≤ (8 * n) ^ 8 := Nat.pow_le_pow_left hT3_le 8
        _ = (8 * n) ^ 8 * 1 := (mul_one _).symm
        _ ≤ (8 * n) ^ 8 * (8 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = (512 * n ^ 3) ^ 3 := by ring
    omega
  let A_big := A.filter (fun x => ∃ p : ℕ, p.Prime ∧ S < p ∧ p ∣ x)
  let A_rem := A \ A_big
  let A_sq := A_rem.filter (fun x => ∃ u v : ℕ, 1 ≤ u ∧ u ≤ S ∧ 1 ≤ v ∧ v ≤ S ∧ u * v = x)
  let A_mid := A_rem \ A_sq
  have hA_split : A.card ≤ A_big.card + A_sq.card + A_mid.card := by
    have hsub : A ⊆ (A_big ∪ A_sq) ∪ A_mid := by
      intro x hx
      by_cases h1 : x ∈ A_big
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · have hrem : x ∈ A_rem := Finset.mem_sdiff.mpr ⟨hx, h1⟩
        by_cases h2 : x ∈ A_sq
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hrem, h2⟩)
    calc A.card ≤ ((A_big ∪ A_sq) ∪ A_mid).card := Finset.card_le_card hsub
      _ ≤ (A_big ∪ A_sq).card + A_mid.card := Finset.card_union_le _ _
      _ ≤ (A_big.card + A_sq.card) + A_mid.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  -- Bound 1: A_big
  have hbig_pair : ∀ x ∈ A_big, ∃ e : ℕ × ℕ,
      e.1.Prime ∧ S < e.1 ∧ e.1 ≤ n ∧ 1 ≤ e.2 ∧ e.1 * e.2 = x := by
    intro x hx
    obtain ⟨hxA, p, hp, hSp, hpx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (hA_Icc hxA)
    obtain ⟨q, hq⟩ := hpx
    have hp_le : p ≤ n := (Nat.le_of_dvd (by omega) ⟨q, hq⟩).trans hxn
    have hq1 : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    exact ⟨(p, q), hp, hSp, hp_le, hq1, hq.symm⟩
  let f_big (x : ℕ) : ℕ × ℕ := if h : x ∈ A_big then (hbig_pair x h).choose else (0, 0)
  let E_big := A_big.image f_big
  have hEbig_card : E_big.card = A_big.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hx' := (hbig_pair x hx).choose_spec
    have hy' := (hbig_pair y hy).choose_spec
    dsimp only [f_big] at hxy
    rw [dif_pos hx, dif_pos hy] at hxy
    calc x = (hbig_pair x hx).choose.1 * (hbig_pair x hx).choose.2 := hx'.2.2.2.2.symm
      _ = (hbig_pair y hy).choose.1 * (hbig_pair y hy).choose.2 := by rw [hxy]
      _ = y := hy'.2.2.2.2
  let U_big := ((Finset.range (n + 1)).filter Nat.Prime).filter (fun p => S < p)
  have hUbig_card : U_big.card ≤ Nat.primeCounting n := by
    have h1 : U_big.card ≤ ((Finset.range (n + 1)).filter Nat.Prime).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [card_primes_range (n + 1)] at h1
    exact h1
  have hbig_bound : ∃ E1 : ℕ, A_big.card ≤ Nat.primeCounting n + E1 ∧ E1 ^ 2 ≤ 32 * S ^ 3 := by
    obtain ⟨E1, hE1_le, hE1_sq⟩ := dyadic_shell_bound (U_all := U_big) (E_all := E_big) (S := S)
      hA_dist (by omega) (fun p hp => (Finset.mem_filter.mp hp).2) (fun e he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        have hs := (hbig_pair x hx).choose_spec
        have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
        have hxn : x ≤ n := (Finset.mem_Icc.mp (hA_Icc hxA)).2
        dsimp only [f_big]
        rw [dif_pos hx]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hs.1⟩, hs.2.1⟩, hs.2.2.2.1, ?_, ?_⟩
        · rw [hs.2.2.2.2]; omega
        · rw [hs.2.2.2.2]; exact hxA)
    rw [hEbig_card] at hE1_le
    exact ⟨E1, by omega, hE1_sq⟩
  -- Bound 2: A_sq
  have hsq_pair : ∀ x ∈ A_sq, ∃ e : ℕ × ℕ,
      1 ≤ e.1 ∧ e.1 ≤ S ∧ 1 ≤ e.2 ∧ e.2 ≤ S ∧ e.1 * e.2 = x := by
    intro x hx
    obtain ⟨_, u, v, h1, h2, h3, h4, h5⟩ := Finset.mem_filter.mp hx
    exact ⟨(u, v), h1, h2, h3, h4, h5⟩
  let f_sq (x : ℕ) : ℕ × ℕ := if h : x ∈ A_sq then (hsq_pair x h).choose else (0, 0)
  let E_sq := A_sq.image f_sq
  have hEsq_card : E_sq.card = A_sq.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hx' := (hsq_pair x hx).choose_spec
    have hy' := (hsq_pair y hy).choose_spec
    dsimp only [f_sq] at hxy
    rw [dif_pos hx, dif_pos hy] at hxy
    calc x = (hsq_pair x hx).choose.1 * (hsq_pair x hx).choose.2 := hx'.2.2.2.2.symm
      _ = (hsq_pair y hy).choose.1 * (hsq_pair y hy).choose.2 := by rw [hxy]
      _ = y := hy'.2.2.2.2
  have hsq_bound : ∃ E2 : ℕ, A_sq.card ≤ S + E2 ∧ E2 ^ 2 ≤ 2 * S ^ 3 := by
    let I_S := Finset.Icc 1 S
    have hkst := kst_bound (U := I_S) (V := I_S) (E := E_sq) hA_dist
      (fun u hu => (Finset.mem_Icc.mp hu).1) (fun v hv => (Finset.mem_Icc.mp hv).1)
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        have hs := (hsq_pair x hx).choose_spec
        dsimp only [f_sq]
        rw [dif_pos hx]
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs.1, hs.2.1⟩,
          Finset.mem_Icc.mpr ⟨hs.2.2.1, hs.2.2.2.1⟩⟩)
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        have hs := (hsq_pair x hx).choose_spec
        dsimp only [f_sq]
        rw [dif_pos hx, hs.2.2.2.2]
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1)
    dsimp only at hkst
    have hIS_card : I_S.card = S := by
      dsimp only [I_S]
      rw [Nat.card_Icc]
      omega
    rw [hEsq_card, hIS_card] at hkst
    refine ⟨_, hkst.1, ?_⟩
    calc _ ≤ 2 * S * S ^ 2 := hkst.2
      _ = 2 * S ^ 3 := by ring
  -- Bound 3: A_mid
  have hmid_pair : ∀ x ∈ A_mid, ∃ e : ℕ × ℕ,
      S < e.1 ∧ e.1 ≤ T ^ 2 ∧ 1 ≤ e.2 ∧ e.1 * e.2 = x := by
    intro x hx
    obtain ⟨hxrem, hxnotSq⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxA, hxnotBig⟩ := Finset.mem_sdiff.mp hxrem
    obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (hA_Icc hxA)
    have hsmooth : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ S := by
      intro p hp hpx
      by_contra hgt
      exact hxnotBig (Finset.mem_filter.mpr ⟨hxA, p, hp, by omega, hpx⟩)
    obtain ⟨u, v, hu1, huS, hv1, hvT2, huv⟩ :=
      smooth_factorization (le_of_lt hn_lt_S2) hn_le_T3 hTS (by omega) hx1 hxn hsmooth
    have hv_gt : S < v := by
      by_contra hle
      exact hxnotSq (Finset.mem_filter.mpr ⟨hxrem, u, v, hu1, huS, hv1, by omega, huv⟩)
    exact ⟨(v, u), hv_gt, hvT2, hu1, by rw [mul_comm]; exact huv⟩
  let f_mid (x : ℕ) : ℕ × ℕ := if h : x ∈ A_mid then (hmid_pair x h).choose else (0, 0)
  let E_mid := A_mid.image f_mid
  have hEmid_card : E_mid.card = A_mid.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hx' := (hmid_pair x hx).choose_spec
    have hy' := (hmid_pair y hy).choose_spec
    dsimp only [f_mid] at hxy
    rw [dif_pos hx, dif_pos hy] at hxy
    calc x = (hmid_pair x hx).choose.1 * (hmid_pair x hx).choose.2 := hx'.2.2.2.symm
      _ = (hmid_pair y hy).choose.1 * (hmid_pair y hy).choose.2 := by rw [hxy]
      _ = y := hy'.2.2.2
  have hmid_bound : ∃ E3 : ℕ, A_mid.card ≤ T ^ 2 + E3 ∧ E3 ^ 2 ≤ 32 * S ^ 3 := by
    let U_mid := Finset.Ioc S (T ^ 2)
    have hUmid_card : U_mid.card ≤ T ^ 2 := by
      dsimp only [U_mid]
      rw [Nat.card_Ioc]
      omega
    obtain ⟨E3, hE3_le, hE3_sq⟩ := dyadic_shell_bound (U_all := U_mid) (E_all := E_mid) (S := S)
      hA_dist (by omega) (fun v hv => (Finset.mem_Ioc.mp hv).1) (fun e he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        have hs := (hmid_pair x hx).choose_spec
        have hxA : x ∈ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
        have hxn : x ≤ n := (Finset.mem_Icc.mp (hA_Icc hxA)).2
        dsimp only [f_mid]
        rw [dif_pos hx]
        refine ⟨Finset.mem_Ioc.mpr ⟨hs.1, hs.2.1⟩, hs.2.2.1, ?_, ?_⟩
        · rw [hs.2.2.2]; omega
        · rw [hs.2.2.2]; exact hxA)
    rw [hEmid_card] at hE3_le
    exact ⟨E3, by omega, hE3_sq⟩
  -- Combine all bounds cleanly in ℕ!
  obtain ⟨E1, hE1_le, hE1_sq⟩ := hbig_bound
  obtain ⟨E2, hE2_le, hE2_sq⟩ := hsq_bound
  obtain ⟨E3, hE3_le, hE3_sq⟩ := hmid_bound
  have hdiff_le : A.card - Nat.primeCounting n ≤ (S + T ^ 2) + (E1 + (E2 + E3)) := by omega
  have hS4 : S ^ 4 ≤ 16 * n ^ 3 := by
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hS2_le 2
      _ = 16 * n ^ 2 * 1 := by ring
      _ ≤ 16 * n ^ 2 * n := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * n ^ 3 := by ring
  have hE1_4 : E1 ^ 4 ≤ 65536 * n ^ 3 := by
    calc E1 ^ 4 = (E1 ^ 2) ^ 2 := by ring
      _ ≤ (32 * S ^ 3) ^ 2 := Nat.pow_le_pow_left hE1_sq 2
      _ = 1024 * (S ^ 2) ^ 3 := by ring
      _ ≤ 1024 * (4 * n) ^ 3 := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hS2_le 3)
      _ = 65536 * n ^ 3 := by ring
  have hE2_4 : E2 ^ 4 ≤ 256 * n ^ 3 := by
    calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
      _ ≤ (2 * S ^ 3) ^ 2 := Nat.pow_le_pow_left hE2_sq 2
      _ = 4 * (S ^ 2) ^ 3 := by ring
      _ ≤ 4 * (4 * n) ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS2_le 3)
      _ = 256 * n ^ 3 := by ring
  have hE3_4 : E3 ^ 4 ≤ 65536 * n ^ 3 := by
    calc E3 ^ 4 = (E3 ^ 2) ^ 2 := by ring
      _ ≤ (32 * S ^ 3) ^ 2 := Nat.pow_le_pow_left hE3_sq 2
      _ = 1024 * (S ^ 2) ^ 3 := by ring
      _ ≤ 1024 * (4 * n) ^ 3 := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hS2_le 3)
      _ = 65536 * n ^ 3 := by ring
  have hT2_4 : (T ^ 2) ^ 4 ≤ 512 * n ^ 3 := by
    calc (T ^ 2) ^ 4 = T ^ 8 := by ring
      _ ≤ 512 * n ^ 3 := hT8_le
  have hST_4 : (S + T ^ 2) ^ 4 ≤ 8 * (16 * n ^ 3 + 512 * n ^ 3) :=
    (add_pow_four_le S (T ^ 2)).trans (Nat.mul_le_mul_left 8 (Nat.add_le_add hS4 hT2_4))
  have hE23_4 : (E2 + E3) ^ 4 ≤ 8 * (256 * n ^ 3 + 65536 * n ^ 3) :=
    (add_pow_four_le E2 E3).trans (Nat.mul_le_mul_left 8 (Nat.add_le_add hE2_4 hE3_4))
  have hE123_4 : (E1 + (E2 + E3)) ^ 4 ≤
      8 * (65536 * n ^ 3 + 8 * (256 * n ^ 3 + 65536 * n ^ 3)) :=
    (add_pow_four_le E1 (E2 + E3)).trans (Nat.mul_le_mul_left 8 (Nat.add_le_add hE1_4 hE23_4))
  have htot : ((S + T ^ 2) + (E1 + (E2 + E3))) ^ 4 ≤ 40000000 * n ^ 3 := by
    have h1 := add_pow_four_le (S + T ^ 2) (E1 + (E2 + E3))
    omega
  change (A.card - Nat.primeCounting n) ^ 4 ≤ 40000000 * n ^ 3
  exact (Nat.pow_le_pow_left hdiff_le 4).trans htot

end OMA.Erdos425_R2_H1_Proof

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1.H1 :=
  OMA.Erdos425_R2_H1_Proof.main_H1
