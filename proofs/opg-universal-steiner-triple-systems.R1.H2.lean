import OMAReductions.R_opg_universal_steiner_triple_systems_R1

-- Step opg-universal-steiner-triple-systems.R1.H2: every universal Steiner triple system has order at least 13
-- Credit: @simonchenjh98

open OMA.S_opg_universal_steiner_triple_systems

private def g14Adj (u v : Fin 14) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 3 || b == 5 || b == 6)) ||
  (a == 1 && (b == 4 || b == 5 || b == 6)) ||
  (a == 2 && (b == 4 || b == 5 || b == 6)) ||
  (a == 3 && (b == 4 || b == 10)) ||
  (a == 7 && (b == 10 || b == 12 || b == 13)) ||
  (a == 8 && (b == 11 || b == 12 || b == 13)) ||
  (a == 9 && (b == 11 || b == 12 || b == 13)) ||
  (a == 10 && b == 11)

private def G14 : SimpleGraph (Fin 14) where
  Adj u v := g14Adj u v = true
  symm := by
    have h : ∀ u v : Fin 14, g14Adj u v = true → g14Adj v u = true := by decide
    exact h
  loopless := by
    have h : ∀ u : Fin 14, ¬ g14Adj u u = true := by decide
    exact h

private instance : DecidableRel G14.Adj :=
  fun u v => inferInstanceAs (Decidable (g14Adj u v = true))

private lemma ncard_eq_three_of_nbrs (v w₁ w₂ w₃ : Fin 14)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hiff : ∀ u : Fin 14, G14.Adj v u ↔ u = w₁ ∨ u = w₂ ∨ u = w₃) :
    (G14.neighborSet v).ncard = 3 := by
  have hset : G14.neighborSet v = (({w₁, w₂, w₃} : Finset (Fin 14)) : Set (Fin 14)) := by
    ext u
    simp [SimpleGraph.mem_neighborSet, hiff]
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma G14_nbrs_0 : ∀ u : Fin 14, G14.Adj 0 u ↔ u = 3 ∨ u = 5 ∨ u = 6 := by decide
private lemma G14_nbrs_1 : ∀ u : Fin 14, G14.Adj 1 u ↔ u = 4 ∨ u = 5 ∨ u = 6 := by decide
private lemma G14_nbrs_2 : ∀ u : Fin 14, G14.Adj 2 u ↔ u = 4 ∨ u = 5 ∨ u = 6 := by decide
private lemma G14_nbrs_3 : ∀ u : Fin 14, G14.Adj 3 u ↔ u = 0 ∨ u = 4 ∨ u = 10 := by decide
private lemma G14_nbrs_4 : ∀ u : Fin 14, G14.Adj 4 u ↔ u = 1 ∨ u = 2 ∨ u = 3 := by decide
private lemma G14_nbrs_5 : ∀ u : Fin 14, G14.Adj 5 u ↔ u = 0 ∨ u = 1 ∨ u = 2 := by decide
private lemma G14_nbrs_6 : ∀ u : Fin 14, G14.Adj 6 u ↔ u = 0 ∨ u = 1 ∨ u = 2 := by decide
private lemma G14_nbrs_7 : ∀ u : Fin 14, G14.Adj 7 u ↔ u = 10 ∨ u = 12 ∨ u = 13 := by decide
private lemma G14_nbrs_8 : ∀ u : Fin 14, G14.Adj 8 u ↔ u = 11 ∨ u = 12 ∨ u = 13 := by decide
private lemma G14_nbrs_9 : ∀ u : Fin 14, G14.Adj 9 u ↔ u = 11 ∨ u = 12 ∨ u = 13 := by decide
private lemma G14_nbrs_10 : ∀ u : Fin 14, G14.Adj 10 u ↔ u = 3 ∨ u = 7 ∨ u = 11 := by decide
private lemma G14_nbrs_11 : ∀ u : Fin 14, G14.Adj 11 u ↔ u = 8 ∨ u = 9 ∨ u = 10 := by decide
private lemma G14_nbrs_12 : ∀ u : Fin 14, G14.Adj 12 u ↔ u = 7 ∨ u = 8 ∨ u = 9 := by decide
private lemma G14_nbrs_13 : ∀ u : Fin 14, G14.Adj 13 u ↔ u = 7 ∨ u = 8 ∨ u = 9 := by decide

private lemma G14_cubic : ∀ v : Fin 14, (G14.neighborSet v).ncard = 3 := by
  intro v
  fin_cases v
  · exact ncard_eq_three_of_nbrs 0 3 5 6 (by decide) (by decide) (by decide) G14_nbrs_0
  · exact ncard_eq_three_of_nbrs 1 4 5 6 (by decide) (by decide) (by decide) G14_nbrs_1
  · exact ncard_eq_three_of_nbrs 2 4 5 6 (by decide) (by decide) (by decide) G14_nbrs_2
  · exact ncard_eq_three_of_nbrs 3 0 4 10 (by decide) (by decide) (by decide) G14_nbrs_3
  · exact ncard_eq_three_of_nbrs 4 1 2 3 (by decide) (by decide) (by decide) G14_nbrs_4
  · exact ncard_eq_three_of_nbrs 5 0 1 2 (by decide) (by decide) (by decide) G14_nbrs_5
  · exact ncard_eq_three_of_nbrs 6 0 1 2 (by decide) (by decide) (by decide) G14_nbrs_6
  · exact ncard_eq_three_of_nbrs 7 10 12 13 (by decide) (by decide) (by decide) G14_nbrs_7
  · exact ncard_eq_three_of_nbrs 8 11 12 13 (by decide) (by decide) (by decide) G14_nbrs_8
  · exact ncard_eq_three_of_nbrs 9 11 12 13 (by decide) (by decide) (by decide) G14_nbrs_9
  · exact ncard_eq_three_of_nbrs 10 3 7 11 (by decide) (by decide) (by decide) G14_nbrs_10
  · exact ncard_eq_three_of_nbrs 11 8 9 10 (by decide) (by decide) (by decide) G14_nbrs_11
  · exact ncard_eq_three_of_nbrs 12 7 8 9 (by decide) (by decide) (by decide) G14_nbrs_12
  · exact ncard_eq_three_of_nbrs 13 7 8 9 (by decide) (by decide) (by decide) G14_nbrs_13

private def Triple {n : ℕ} (blocks : Finset (Finset (Fin n))) (x y z : Fin n) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) ∈ blocks

private lemma Triple.symm12 {n : ℕ} {blocks : Finset (Finset (Fin n))} {x y z : Fin n}
    (h : Triple blocks x y z) : Triple blocks y x z := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
  have heq : ({y, x, z} : Finset (Fin n)) = {x, y, z} := by
    ext w
    simp [or_comm, or_left_comm, or_assoc]
  rw [heq]
  exact h.2.2.2

private lemma Triple.symm23 {n : ℕ} {blocks : Finset (Finset (Fin n))} {x y z : Fin n}
    (h : Triple blocks x y z) : Triple blocks x z y := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  have heq : ({x, z, y} : Finset (Fin n)) = {x, y, z} := by
    ext w
    simp [or_comm, or_left_comm, or_assoc]
  rw [heq]
  exact h.2.2.2

private lemma Triple.symm13 {n : ℕ} {blocks : Finset (Finset (Fin n))} {x y z : Fin n}
    (h : Triple blocks x y z) : Triple blocks z y x := by
  refine ⟨h.2.2.1.symm, h.2.1.symm, h.1.symm, ?_⟩
  have heq : ({z, y, x} : Finset (Fin n)) = {x, y, z} := by
    ext w
    simp [or_comm, or_left_comm, or_assoc]
  rw [heq]
  exact h.2.2.2

private lemma Triple.unique {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) {x y z₁ z₂ : Fin n}
    (h1 : Triple blocks x y z₁) (h2 : Triple blocks x y z₂) : z₁ = z₂ := by
  obtain ⟨b, _, hbuniq⟩ := hsts.2 x y h1.1
  have heq1 : ({x, y, z₁} : Finset (Fin n)) = b :=
    hbuniq _ ⟨h1.2.2.2, by simp, by simp⟩
  have heq2 : ({x, y, z₂} : Finset (Fin n)) = b :=
    hbuniq _ ⟨h2.2.2.2, by simp, by simp⟩
  have hmem : z₁ ∈ ({x, y, z₂} : Finset (Fin n)) := by
    rw [heq2, ← heq1]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hzx | hzy | hzz
  · exact absurd hzx.symm h1.2.1
  · exact absurd hzy.symm h1.2.2.1
  · exact hzz

private lemma Triple.exists {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) {x y : Fin n} (hxy : x ≠ y) :
    ∃ z : Fin n, Triple blocks x y z := by
  obtain ⟨b, ⟨hb, hxb, hyb⟩, _⟩ := hsts.2 x y hxy
  have hcard : b.card = 3 := hsts.1 b hb
  have hcard1 : (b.erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hxb, hcard]
  have hy_er : y ∈ b.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyb⟩
  have hcard2 : ((b.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy_er, hcard1]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard2
  have hz_mem : z ∈ (b.erase x).erase y := by rw [hz]; exact Finset.mem_singleton_self z
  have hzy : z ≠ y := (Finset.mem_erase.mp hz_mem).1
  have hz_er : z ∈ b.erase x := (Finset.mem_erase.mp hz_mem).2
  have hzx : z ≠ x := (Finset.mem_erase.mp hz_er).1
  have hzb : z ∈ b := (Finset.mem_erase.mp hz_er).2
  have hb_eq : ({x, y, z} : Finset (Fin n)) = b := by
    ext w
    constructor
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hxb
      · exact hyb
      · exact hzb
    · intro hw
      by_cases hwx : w = x
      · simp [hwx]
      · by_cases hwy : w = y
        · simp [hwy]
        · have hw_er : w ∈ (b.erase x).erase y :=
            Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩
          rw [hz, Finset.mem_singleton] at hw_er
          simp [hw_er]
  exact ⟨z, hxy, hzx.symm, hzy.symm, hb_eq.symm ▸ hb⟩

private lemma vertex_triple_G14 {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks)
    (color : G14.edgeSet → Fin n)
    (hcol : ∀ v : Fin 14, ∃ b ∈ blocks,
      color '' {e : G14.edgeSet | (e : Sym2 (Fin 14)) ∈ G14.incidenceSet v} = (↑b : Set (Fin n)))
    (v w₁ w₂ w₃ : Fin 14)
    (hiff : ∀ u : Fin 14, G14.Adj v u ↔ u = w₁ ∨ u = w₂ ∨ u = w₃)
    (h1 : s(v, w₁) ∈ G14.edgeSet) (h2 : s(v, w₂) ∈ G14.edgeSet) (h3 : s(v, w₃) ∈ G14.edgeSet) :
    Triple blocks (color ⟨s(v, w₁), h1⟩) (color ⟨s(v, w₂), h2⟩) (color ⟨s(v, w₃), h3⟩) := by
  obtain ⟨b, hb, himg⟩ := hcol v
  let e1 : G14.edgeSet := ⟨s(v, w₁), h1⟩
  let e2 : G14.edgeSet := ⟨s(v, w₂), h2⟩
  let e3 : G14.edgeSet := ⟨s(v, w₃), h3⟩
  have hinc : {e : G14.edgeSet | (e : Sym2 (Fin 14)) ∈ G14.incidenceSet v} = {e1, e2, e3} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro he
      have hv_mem : v ∈ (e : Sym2 (Fin 14)) := (SimpleGraph.edge_mem_incidenceSet_iff).mp he
      obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv_mem
      have hadj : G14.Adj v u := by
        have hmem : s(v, u) ∈ G14.edgeSet := hu ▸ e.property
        exact SimpleGraph.mem_edgeSet.mp hmem
      rcases (hiff u).mp hadj with rfl | rfl | rfl
      · exact Or.inl (Subtype.ext hu)
      · exact Or.inr (Or.inl (Subtype.ext hu))
      · exact Or.inr (Or.inr (Subtype.ext hu))
    · rintro (rfl | rfl | rfl)
      · exact (SimpleGraph.mem_incidenceSet v w₁).mpr (SimpleGraph.mem_edgeSet.mp h1)
      · exact (SimpleGraph.mem_incidenceSet v w₂).mpr (SimpleGraph.mem_edgeSet.mp h2)
      · exact (SimpleGraph.mem_incidenceSet v w₃).mpr (SimpleGraph.mem_edgeSet.mp h3)
  have hb_eq : ({color e1, color e2, color e3} : Finset (Fin n)) = b := by
    apply Finset.coe_injective
    rw [← himg, hinc]
    simp [Set.image_insert_eq, Set.image_singleton]
  have hcard : ({color e1, color e2, color e3} : Finset (Fin n)).card = 3 := by
    rw [hb_eq]
    exact hsts.1 b hb
  have h12 : color e1 ≠ color e2 := by
    intro heq
    rw [heq, Finset.insert_idem] at hcard
    have hle : ({color e2, color e3} : Finset (Fin n)).card ≤ 2 := by
      have := Finset.card_insert_le (color e2) {color e3}
      simpa using this
    omega
  have h13 : color e1 ≠ color e3 := by
    intro heq
    have hsub : ({color e1, color e2, color e3} : Finset (Fin n)) = {color e2, color e3} := by
      ext x
      simp [heq, or_comm, or_left_comm, or_assoc]
    rw [hsub] at hcard
    have hle : ({color e2, color e3} : Finset (Fin n)).card ≤ 2 := by
      have := Finset.card_insert_le (color e2) {color e3}
      simpa using this
    omega
  have h23 : color e2 ≠ color e3 := by
    intro heq
    rw [heq, Finset.insert_idem] at hcard
    have hle : ({color e1, color e3} : Finset (Fin n)).card ≤ 2 := by
      have := Finset.card_insert_le (color e1) {color e3}
      simpa using this
    omega
  exact ⟨h12, h13, h23, hb_eq.symm ▸ hb⟩

private lemma sts_two_dvd_sub_one {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) (hn : 0 < n) :
    ∃ k : ℕ, n - 1 = 2 * k := by
  let x₀ : Fin n := ⟨0, hn⟩
  let S : Finset (Finset (Fin n)) := blocks.filter (fun b => x₀ ∈ b)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.erase x₀) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hyx : y ≠ x₀ := (Finset.mem_erase.mp hy₁).1
    have h1 := Finset.mem_filter.mp hb₁
    have h2 := Finset.mem_filter.mp hb₂
    obtain ⟨b, _, hbuniq⟩ := hsts.2 x₀ y hyx.symm
    have eq1 : b₁ = b := hbuniq b₁ ⟨h1.1, h1.2, (Finset.mem_erase.mp hy₁).2⟩
    have eq2 : b₂ = b := hbuniq b₂ ⟨h2.1, h2.2, (Finset.mem_erase.mp hy₂).2⟩
    exact hne (eq1.trans eq2.symm)
  have hunion : S.biUnion (fun b => b.erase x₀) = Finset.univ.erase x₀ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, S]
    constructor
    · rintro ⟨_, _, hyx, _⟩
      exact hyx
    · intro hyx
      obtain ⟨b, ⟨hb, hx0b, hyb⟩, _⟩ := hsts.2 x₀ y hyx.symm
      exact ⟨b, ⟨hb, hx0b⟩, hyx, hyb⟩
  have hcard : (Finset.univ.erase x₀).card = ∑ b ∈ S, (b.erase x₀).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  have hlhs : (Finset.univ.erase x₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
  have hrhs : ∑ b ∈ S, (b.erase x₀).card = S.card * 2 := by
    have hconst : ∀ b ∈ S, (b.erase x₀).card = 2 := by
      intro b hb
      have hf := Finset.mem_filter.mp hb
      rw [Finset.card_erase_of_mem hf.2, hsts.1 b hf.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  refine ⟨S.card, ?_⟩
  rw [← hlhs, hcard, hrhs, mul_comm]

private lemma card_off_pairs {n : ℕ} (s : Finset (Fin n)) :
    (s.biUnion (fun x => (s.erase x).image (fun y => (x, y)))).card = s.card * (s.card - 1) := by
  have hdisj : (s : Set (Fin n)).PairwiseDisjoint
      (fun x => (s.erase x).image (fun y => (x, y))) := by
    intro x₁ _ x₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨y₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ x ∈ s, ((s.erase x).image (fun y => (x, y))).card = s.card - 1 := by
    intro x hx
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

private lemma sts_six_dvd_mul_sub_one {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) :
    ∃ m : ℕ, n * (n - 1) = 6 * m := by
  let P : Finset (Fin n) → Finset (Fin n × Fin n) :=
    fun s => s.biUnion (fun x => (s.erase x).image (fun y => (x, y)))
  have hmemP : ∀ (s : Finset (Fin n)) (p : Fin n × Fin n),
      p ∈ P s ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 := by
    intro s p
    rcases p with ⟨x, y⟩
    simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x', hx', y', ⟨hyx', hy'⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hx', hy', hyx'.symm⟩
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨x, hx, y, ⟨hxy.symm, hy⟩, rfl⟩
  have hdisj : (blocks : Set (Finset (Fin n))).PairwiseDisjoint P := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (hmemP b₁ p).mp hp₁
    have h2 := (hmemP b₂ p).mp hp₂
    obtain ⟨b, _, hbuniq⟩ := hsts.2 p.1 p.2 h1.2.2
    have eq1 : b₁ = b := hbuniq b₁ ⟨hb₁, h1.1, h1.2.1⟩
    have eq2 : b₂ = b := hbuniq b₂ ⟨hb₂, h2.1, h2.2.1⟩
    exact hne (eq1.trans eq2.symm)
  have hunion : blocks.biUnion P = P Finset.univ := by
    ext p
    rw [Finset.mem_biUnion, hmemP]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, _, hp⟩
      exact ((hmemP b p).mp hp).2.2
    · intro hne
      obtain ⟨b, ⟨hb, h1, h2⟩, _⟩ := hsts.2 p.1 p.2 hne
      exact ⟨b, hb, (hmemP b p).mpr ⟨h1, h2, hne⟩⟩
  have hcard : (P Finset.univ).card = ∑ b ∈ blocks, (P b).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  have hlhs : (P Finset.univ).card = n * (n - 1) := by
    rw [card_off_pairs, Finset.card_univ, Fintype.card_fin]
  have hrhs : ∑ b ∈ blocks, (P b).card = blocks.card * 6 := by
    have hterm : ∀ b ∈ blocks, (P b).card = 6 := by
      intro b hb
      rw [card_off_pairs, hsts.1 b hb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  refine ⟨blocks.card, ?_⟩
  rw [← hlhs, hcard, hrhs, mul_comm]

private lemma zmod2_bridge_zero {a03 a05 a06 a14 a15 a16 a24 a25 a26 a34 a310 : ZMod 2}
    (h0 : a03 + a05 + a06 = 0)
    (h1 : a14 + a15 + a16 = 0)
    (h2 : a24 + a25 + a26 = 0)
    (h3 : a03 + a34 + a310 = 0)
    (h4 : a14 + a24 + a34 = 0)
    (h5 : a05 + a15 + a25 = 0)
    (h6 : a06 + a16 + a26 = 0) :
    a310 = 0 := by
  have hsum : (a03 + a05 + a06) + (a14 + a15 + a16) + (a24 + a25 + a26) +
      (a03 + a34 + a310) + (a14 + a24 + a34) + (a05 + a15 + a25) +
      (a06 + a16 + a26) = 0 := by
    rw [h0, h1, h2, h3, h4, h5, h6]
    ring
  have h2eq : (2 : ZMod 2) = 0 := by decide
  have hrew : (a03 + a05 + a06) + (a14 + a15 + a16) + (a24 + a25 + a26) +
      (a03 + a34 + a310) + (a14 + a24 + a34) + (a05 + a15 + a25) +
      (a06 + a16 + a26) =
      (2 : ZMod 2) * (a03 + a05 + a06 + a14 + a15 + a16 + a24 + a25 + a26 + a34) + a310 := by
    ring
  rw [hrew, h2eq] at hsum
  simpa using hsum

private lemma zmod3_bridge_eq {a03 a05 a06 a14 a15 a16 a24 a25 a26 a34 a310 : ZMod 3}
    (h0 : a03 + a05 + a06 = 0)
    (h1 : a14 + a15 + a16 = 0)
    (h2 : a24 + a25 + a26 = 0)
    (h3 : a03 + a34 + a310 = 0)
    (h4 : a14 + a24 + a34 = 0)
    (h5 : a05 + a15 + a25 = 0)
    (h6 : a06 + a16 + a26 = 0) :
    a310 = a34 := by
  have hsum : (a03 + a34 + a310) + (a14 + a24 + a34) + (a05 + a15 + a25) +
      (a06 + a16 + a26) - (a03 + a05 + a06) - (a14 + a15 + a16) -
      (a24 + a25 + a26) = 0 := by
    rw [h0, h1, h2, h3, h4, h5, h6]
    ring
  have h3eq : (3 : ZMod 3) = 0 := by decide
  have hrew : (a03 + a34 + a310) + (a14 + a24 + a34) + (a05 + a15 + a25) +
      (a06 + a16 + a26) - (a03 + a05 + a06) - (a14 + a15 + a16) -
      (a24 + a25 + a26) = a310 - a34 + (3 : ZMod 3) * a34 := by
    ring
  rw [hrew, h3eq] at hsum
  have hsub : a310 - a34 = 0 := by simpa using hsum
  exact sub_eq_zero.mp hsub

private lemma not_universal_of_zmod2_map {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) (huniv : IsUniversal blocks)
    (φ : Fin n → ZMod 2 × ZMod 2 × ZMod 2)
    (hne0 : ∀ x : Fin n, φ x ≠ (0, 0, 0))
    (hsum : ∀ x y z : Fin n, Triple blocks x y z → φ x + φ y + φ z = (0, 0, 0)) :
    False := by
  obtain ⟨color, hcol⟩ := huniv 14 G14 G14_cubic
  have e03 : s((0 : Fin 14), 3) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e05 : s((0 : Fin 14), 5) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e06 : s((0 : Fin 14), 6) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e14 : s((1 : Fin 14), 4) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e15 : s((1 : Fin 14), 5) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e16 : s((1 : Fin 14), 6) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e24 : s((2 : Fin 14), 4) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e25 : s((2 : Fin 14), 5) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e26 : s((2 : Fin 14), 6) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e34 : s((3 : Fin 14), 4) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e310 : s((3 : Fin 14), 10) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e30 : s((3 : Fin 14), 0) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e41 : s((4 : Fin 14), 1) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e42 : s((4 : Fin 14), 2) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e43 : s((4 : Fin 14), 3) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e50 : s((5 : Fin 14), 0) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e51 : s((5 : Fin 14), 1) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e52 : s((5 : Fin 14), 2) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e60 : s((6 : Fin 14), 0) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e61 : s((6 : Fin 14), 1) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e62 : s((6 : Fin 14), 2) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have s30 : (⟨s((3 : Fin 14), 0), e30⟩ : G14.edgeSet) = ⟨s(0, 3), e03⟩ := Subtype.ext Sym2.eq_swap
  have s41 : (⟨s((4 : Fin 14), 1), e41⟩ : G14.edgeSet) = ⟨s(1, 4), e14⟩ := Subtype.ext Sym2.eq_swap
  have s42 : (⟨s((4 : Fin 14), 2), e42⟩ : G14.edgeSet) = ⟨s(2, 4), e24⟩ := Subtype.ext Sym2.eq_swap
  have s43 : (⟨s((4 : Fin 14), 3), e43⟩ : G14.edgeSet) = ⟨s(3, 4), e34⟩ := Subtype.ext Sym2.eq_swap
  have s50 : (⟨s((5 : Fin 14), 0), e50⟩ : G14.edgeSet) = ⟨s(0, 5), e05⟩ := Subtype.ext Sym2.eq_swap
  have s51 : (⟨s((5 : Fin 14), 1), e51⟩ : G14.edgeSet) = ⟨s(1, 5), e15⟩ := Subtype.ext Sym2.eq_swap
  have s52 : (⟨s((5 : Fin 14), 2), e52⟩ : G14.edgeSet) = ⟨s(2, 5), e25⟩ := Subtype.ext Sym2.eq_swap
  have s60 : (⟨s((6 : Fin 14), 0), e60⟩ : G14.edgeSet) = ⟨s(0, 6), e06⟩ := Subtype.ext Sym2.eq_swap
  have s61 : (⟨s((6 : Fin 14), 1), e61⟩ : G14.edgeSet) = ⟨s(1, 6), e16⟩ := Subtype.ext Sym2.eq_swap
  have s62 : (⟨s((6 : Fin 14), 2), e62⟩ : G14.edgeSet) = ⟨s(2, 6), e26⟩ := Subtype.ext Sym2.eq_swap
  have hv0 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 0 3 5 6 G14_nbrs_0 e03 e05 e06)
  have hv1 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 1 4 5 6 G14_nbrs_1 e14 e15 e16)
  have hv2 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 2 4 5 6 G14_nbrs_2 e24 e25 e26)
  have hv3 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 3 0 4 10 G14_nbrs_3 e30 e34 e310)
  have hv4 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 4 1 2 3 G14_nbrs_4 e41 e42 e43)
  have hv5 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 5 0 1 2 G14_nbrs_5 e50 e51 e52)
  have hv6 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 6 0 1 2 G14_nbrs_6 e60 e61 e62)
  rw [s30] at hv3
  rw [s41, s42, s43] at hv4
  rw [s50, s51, s52] at hv5
  rw [s60, s61, s62] at hv6
  have h1 := zmod2_bridge_zero
    (congrArg Prod.fst hv0) (congrArg Prod.fst hv1) (congrArg Prod.fst hv2)
    (congrArg Prod.fst hv3) (congrArg Prod.fst hv4) (congrArg Prod.fst hv5)
    (congrArg Prod.fst hv6)
  have h2 := zmod2_bridge_zero
    (congrArg (fun p => p.2.1) hv0) (congrArg (fun p => p.2.1) hv1) (congrArg (fun p => p.2.1) hv2)
    (congrArg (fun p => p.2.1) hv3) (congrArg (fun p => p.2.1) hv4) (congrArg (fun p => p.2.1) hv5)
    (congrArg (fun p => p.2.1) hv6)
  have h3 := zmod2_bridge_zero
    (congrArg (fun p => p.2.2) hv0) (congrArg (fun p => p.2.2) hv1) (congrArg (fun p => p.2.2) hv2)
    (congrArg (fun p => p.2.2) hv3) (congrArg (fun p => p.2.2) hv4) (congrArg (fun p => p.2.2) hv5)
    (congrArg (fun p => p.2.2) hv6)
  have hzero : φ (color ⟨s((3 : Fin 14), 10), e310⟩) = (0, 0, 0) :=
    Prod.ext h1 (Prod.ext h2 h3)
  exact hne0 _ hzero

private lemma not_universal_sts3 (blocks : Finset (Finset (Fin 3)))
    (hsts : IsSteinerTripleSystem blocks) (huniv : IsUniversal blocks) : False := by
  let φ : Fin 3 → ZMod 2 × ZMod 2 × ZMod 2 := fun x =>
    if x = 0 then (1, 0, 0) else if x = 1 then (0, 1, 0) else (1, 1, 0)
  apply not_universal_of_zmod2_map hsts huniv φ
  · intro x
    fin_cases x <;> decide
  · intro x y z hxyz
    have h1 := hxyz.1
    have h2 := hxyz.2.1
    have h3 := hxyz.2.2.1
    clear hxyz
    dsimp only [φ]
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | decide

private lemma pair_sum_of_triple {n : ℕ} {G : Type*} [AddCommGroup G]
    {blocks : Finset (Finset (Fin n))} {φ : Fin n → G} {a b c : Fin n}
    (ht : Triple blocks a b c) (hs : φ a + φ b + φ c = 0) :
    (∃ w, Triple blocks a b w ∧ φ a + φ b + φ w = 0) ∧
    (∃ w, Triple blocks b a w ∧ φ b + φ a + φ w = 0) ∧
    (∃ w, Triple blocks a c w ∧ φ a + φ c + φ w = 0) ∧
    (∃ w, Triple blocks c a w ∧ φ c + φ a + φ w = 0) ∧
    (∃ w, Triple blocks b c w ∧ φ b + φ c + φ w = 0) ∧
    (∃ w, Triple blocks c b w ∧ φ c + φ b + φ w = 0) :=
  ⟨⟨c, ht, hs⟩,
   ⟨c, ht.symm12, by rw [add_comm (φ b) (φ a)]; exact hs⟩,
   ⟨b, ht.symm23, by rw [add_right_comm]; exact hs⟩,
   ⟨b, ht.symm23.symm12, by rw [add_comm (φ c) (φ a), add_right_comm]; exact hs⟩,
   ⟨a, ht.symm13.symm12, by
     have h : φ b + φ c + φ a = φ a + φ b + φ c := by abel
     rw [h]; exact hs⟩,
   ⟨a, ht.symm13, by
     have h : φ c + φ b + φ a = φ a + φ b + φ c := by abel
     rw [h]; exact hs⟩⟩

private lemma triple_forced_of_fin7 {blocks : Finset (Finset (Fin 7))}
    (hsts : IsSteinerTripleSystem blocks)
    {a b c d e f g : Fin 7}
    (hcov : ∀ w : Fin 7, w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e ∨ w = f ∨ w = g)
    (ht1 : Triple blocks a b c) (ht2 : Triple blocks a d e)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c) (hfd : f ≠ d) (hfe : f ≠ e) :
    Triple blocks a f g := by
  obtain ⟨z, hz⟩ := Triple.exists hsts hfa.symm
  rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hz.2.1
  · exact absurd (hz.symm23.unique hsts ht1) hfc
  · exact absurd (hz.symm23.unique hsts ht1.symm23) hfb
  · exact absurd (hz.symm23.unique hsts ht2) hfe
  · exact absurd (hz.symm23.unique hsts ht2.symm23) hfd
  · exact absurd rfl hz.2.2.1
  · exact hz

private lemma not_universal_sts7 (blocks : Finset (Finset (Fin 7)))
    (hsts : IsSteinerTripleSystem blocks) (huniv : IsUniversal blocks) : False := by
  let p₁ : Fin 7 := 0
  let p₂ : Fin 7 := 1
  have h12 : p₁ ≠ p₂ := by decide
  obtain ⟨q₁₂, hT1⟩ := Triple.exists hsts h12
  have hlt3 : ({p₁, p₂, q₁₂} : Finset (Fin 7)).card < (Finset.univ : Finset (Fin 7)).card := by
    have h1 := Finset.card_insert_le p₁ {p₂, q₁₂}
    have h2 := Finset.card_insert_le p₂ {q₁₂}
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
    omega
  obtain ⟨p₃, _, hp₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp₃
  obtain ⟨hp3_1, hp3_2, hp3_q12⟩ := hp₃
  obtain ⟨q₁₃, hT2⟩ := Triple.exists hsts hp3_1.symm
  obtain ⟨q₂₃, hT3⟩ := Triple.exists hsts hp3_2.symm
  have hq13_p2 : q₁₃ ≠ p₂ := by
    intro heq
    subst heq
    exact hp3_q12 (hT2.symm23.unique hsts hT1)
  have hq13_q12 : q₁₃ ≠ q₁₂ := by
    intro heq
    subst heq
    exact hp3_2 (hT2.symm23.unique hsts hT1.symm23)
  have hq23_p1 : q₂₃ ≠ p₁ := by
    intro heq
    subst heq
    exact hp3_q12 (hT3.symm23.unique hsts hT1.symm12)
  have hq23_q12 : q₂₃ ≠ q₁₂ := by
    intro heq
    subst heq
    exact hp3_1 (hT3.symm23.unique hsts hT1.symm12.symm23)
  have hq23_q13 : q₂₃ ≠ q₁₃ := by
    intro heq
    subst heq
    exact h12 (hT2.symm13.unique hsts hT3.symm13)
  have hlt6 : ({p₁, p₂, p₃, q₁₂, q₁₃, q₂₃} : Finset (Fin 7)).card <
      (Finset.univ : Finset (Fin 7)).card := by
    have h1 := Finset.card_insert_le p₁ {p₂, p₃, q₁₂, q₁₃, q₂₃}
    have h2 := Finset.card_insert_le p₂ {p₃, q₁₂, q₁₃, q₂₃}
    have h3 := Finset.card_insert_le p₃ {q₁₂, q₁₃, q₂₃}
    have h4 := Finset.card_insert_le q₁₂ {q₁₃, q₂₃}
    have h5 := Finset.card_insert_le q₁₃ {q₂₃}
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
    omega
  obtain ⟨q₁₂₃, _, hq₁₂₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt6
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq₁₂₃
  obtain ⟨hq_1, hq_2, hq_3, hq_12, hq_13, hq_23⟩ := hq₁₂₃
  have hq12_p1 : q₁₂ ≠ p₁ := hT1.2.1.symm
  have hq12_p2 : q₁₂ ≠ p₂ := hT1.2.2.1.symm
  have hq13_p1 : q₁₃ ≠ p₁ := hT2.2.1.symm
  have hq13_p3 : q₁₃ ≠ p₃ := hT2.2.2.1.symm
  have hq23_p2 : q₂₃ ≠ p₂ := hT3.2.1.symm
  have hq23_p3 : q₂₃ ≠ p₃ := hT3.2.2.1.symm
  have hcard7 : ({p₁, p₂, p₃, q₁₂, q₁₃, q₂₃, q₁₂₃} : Finset (Fin 7)).card = 7 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, hp3_1.symm, hq12_p1.symm, hq13_p1.symm, hq23_p1.symm, hq_1.symm]),
        Finset.card_insert_of_notMem (by simp [hp3_2.symm, hq12_p2.symm, hq13_p2.symm, hq23_p2.symm, hq_2.symm]),
        Finset.card_insert_of_notMem (by simp [hp3_q12, hq13_p3.symm, hq23_p3.symm, hq_3.symm]),
        Finset.card_insert_of_notMem (by simp [hq13_q12.symm, hq23_q12.symm, hq_12.symm]),
        Finset.card_insert_of_notMem (by simp [hq23_q13.symm, hq_13.symm]),
        Finset.card_insert_of_notMem (by simp [hq_23.symm]),
        Finset.card_singleton]
  have huniv7 : ({p₁, p₂, p₃, q₁₂, q₁₃, q₂₃, q₁₂₃} : Finset (Fin 7)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard7, Fintype.card_fin])
  have hcov : ∀ w : Fin 7,
      w = p₁ ∨ w = p₂ ∨ w = p₃ ∨ w = q₁₂ ∨ w = q₁₃ ∨ w = q₂₃ ∨ w = q₁₂₃ := by
    intro w
    have hw : w ∈ ({p₁, p₂, p₃, q₁₂, q₁₃, q₂₃, q₁₂₃} : Finset (Fin 7)) := by
      rw [huniv7]; exact Finset.mem_univ w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw
  have hT4 : Triple blocks p₁ q₂₃ q₁₂₃ :=
    triple_forced_of_fin7 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT1 hT2 hq23_p1 hq23_p2 hq23_q12 hq23_p3 hq23_q13
  have hT5 : Triple blocks p₂ q₁₃ q₁₂₃ :=
    triple_forced_of_fin7 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT1.symm12 hT3 hq13_p2 hq13_p1 hq13_q12 hq13_p3 hq23_q13.symm
  have hT6 : Triple blocks p₃ q₁₂ q₁₂₃ :=
    triple_forced_of_fin7 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT2.symm12 hT3.symm12 hp3_q12.symm hq12_p1 hq13_q12.symm hq12_p2 hq23_q12.symm
  have hT7 : Triple blocks q₁₂ q₁₃ q₂₃ :=
    triple_forced_of_fin7 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT1.symm13 hT6.symm12 hq13_q12 hq13_p2 hq13_p1 hq13_p3 hq_13.symm
  let φ : Fin 7 → ZMod 2 × ZMod 2 × ZMod 2 := fun x =>
    if x = p₁ then (1, 0, 0)
    else if x = p₂ then (0, 1, 0)
    else if x = p₃ then (0, 0, 1)
    else if x = q₁₂ then (1, 1, 0)
    else if x = q₁₃ then (1, 0, 1)
    else if x = q₂₃ then (0, 1, 1)
    else (1, 1, 1)
  have hφ1 : φ p₁ = (1, 0, 0) := by simp [φ]
  have hφ2 : φ p₂ = (0, 1, 0) := by simp [φ, h12.symm]
  have hφ3 : φ p₃ = (0, 0, 1) := by simp [φ, hp3_1, hp3_2]
  have hφ12 : φ q₁₂ = (1, 1, 0) := by simp [φ, hq12_p1, hq12_p2, hp3_q12.symm]
  have hφ13 : φ q₁₃ = (1, 0, 1) := by simp [φ, hq13_p1, hq13_p2, hq13_p3, hq13_q12]
  have hφ23 : φ q₂₃ = (0, 1, 1) := by simp [φ, hq23_p1, hq23_p2, hq23_p3, hq23_q12, hq23_q13]
  have hφ123 : φ q₁₂₃ = (1, 1, 1) := by simp [φ, hq_1, hq_2, hq_3, hq_12, hq_13, hq_23]
  have hs1 : φ p₁ + φ p₂ + φ q₁₂ = 0 := by rw [hφ1, hφ2, hφ12]; decide
  have hs2 : φ p₁ + φ p₃ + φ q₁₃ = 0 := by rw [hφ1, hφ3, hφ13]; decide
  have hs3 : φ p₂ + φ p₃ + φ q₂₃ = 0 := by rw [hφ2, hφ3, hφ23]; decide
  have hs4 : φ p₁ + φ q₂₃ + φ q₁₂₃ = 0 := by rw [hφ1, hφ23, hφ123]; decide
  have hs5 : φ p₂ + φ q₁₃ + φ q₁₂₃ = 0 := by rw [hφ2, hφ13, hφ123]; decide
  have hs6 : φ p₃ + φ q₁₂ + φ q₁₂₃ = 0 := by rw [hφ3, hφ12, hφ123]; decide
  have hs7 : φ q₁₂ + φ q₁₃ + φ q₂₃ = 0 := by rw [hφ12, hφ13, hφ23]; decide
  rcases pair_sum_of_triple hT1 hs1 with ⟨k1a, k1b, k1c, k1d, k1e, k1f⟩
  rcases pair_sum_of_triple hT2 hs2 with ⟨k2a, k2b, k2c, k2d, k2e, k2f⟩
  rcases pair_sum_of_triple hT3 hs3 with ⟨k3a, k3b, k3c, k3d, k3e, k3f⟩
  rcases pair_sum_of_triple hT4 hs4 with ⟨k4a, k4b, k4c, k4d, k4e, k4f⟩
  rcases pair_sum_of_triple hT5 hs5 with ⟨k5a, k5b, k5c, k5d, k5e, k5f⟩
  rcases pair_sum_of_triple hT6 hs6 with ⟨k6a, k6b, k6c, k6d, k6e, k6f⟩
  rcases pair_sum_of_triple hT7 hs7 with ⟨k7a, k7b, k7c, k7d, k7e, k7f⟩
  have hpair : ∀ x y : Fin 7, x ≠ y → ∃ w : Fin 7, Triple blocks x y w ∧ φ x + φ y + φ w = 0 := by
    intro x y hxy
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hcov y with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | assumption
  apply not_universal_of_zmod2_map hsts huniv φ
  · intro x
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hφ1]; decide
    · rw [hφ2]; decide
    · rw [hφ3]; decide
    · rw [hφ12]; decide
    · rw [hφ13]; decide
    · rw [hφ23]; decide
    · rw [hφ123]; decide
  · intro x y z hxyz
    obtain ⟨w, hxyw, hsw⟩ := hpair x y hxyz.1
    rw [hxyz.unique hsts hxyw]
    exact hsw

private lemma triple_forced_of_fin9 {blocks : Finset (Finset (Fin 9))}
    (hsts : IsSteinerTripleSystem blocks)
    {a b c d e f g u v : Fin 9}
    (hcov : ∀ w : Fin 9, w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e ∨ w = f ∨ w = g ∨ w = u ∨ w = v)
    (ht1 : Triple blocks a b c) (ht2 : Triple blocks a d e) (ht3 : Triple blocks a f g)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hue : u ≠ e)
    (huf : u ≠ f) (hug : u ≠ g) :
    Triple blocks a u v := by
  obtain ⟨z, hz⟩ := Triple.exists hsts hua.symm
  rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hz.2.1
  · exact absurd (hz.symm23.unique hsts ht1) huc
  · exact absurd (hz.symm23.unique hsts ht1.symm23) hub
  · exact absurd (hz.symm23.unique hsts ht2) hue
  · exact absurd (hz.symm23.unique hsts ht2.symm23) hud
  · exact absurd (hz.symm23.unique hsts ht3) hug
  · exact absurd (hz.symm23.unique hsts ht3.symm23) huf
  · exact absurd rfl hz.2.2.1
  · exact hz

private lemma not_universal_of_zmod3_inj {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) (huniv : IsUniversal blocks)
    (φ : Fin n → ZMod 3 × ZMod 3) (hinj : Function.Injective φ)
    (hsum : ∀ x y z : Fin n, Triple blocks x y z → φ x + φ y + φ z = (0, 0)) :
    False := by
  obtain ⟨color, hcol⟩ := huniv 14 G14 G14_cubic
  have e03 : s((0 : Fin 14), 3) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e05 : s((0 : Fin 14), 5) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e06 : s((0 : Fin 14), 6) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e14 : s((1 : Fin 14), 4) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e15 : s((1 : Fin 14), 5) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e16 : s((1 : Fin 14), 6) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e24 : s((2 : Fin 14), 4) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e25 : s((2 : Fin 14), 5) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e26 : s((2 : Fin 14), 6) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e34 : s((3 : Fin 14), 4) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e310 : s((3 : Fin 14), 10) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e30 : s((3 : Fin 14), 0) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e41 : s((4 : Fin 14), 1) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e42 : s((4 : Fin 14), 2) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e43 : s((4 : Fin 14), 3) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e50 : s((5 : Fin 14), 0) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e51 : s((5 : Fin 14), 1) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e52 : s((5 : Fin 14), 2) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e60 : s((6 : Fin 14), 0) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e61 : s((6 : Fin 14), 1) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have e62 : s((6 : Fin 14), 2) ∈ G14.edgeSet := SimpleGraph.mem_edgeSet.mpr (by decide)
  have s30 : (⟨s((3 : Fin 14), 0), e30⟩ : G14.edgeSet) = ⟨s(0, 3), e03⟩ := Subtype.ext Sym2.eq_swap
  have s41 : (⟨s((4 : Fin 14), 1), e41⟩ : G14.edgeSet) = ⟨s(1, 4), e14⟩ := Subtype.ext Sym2.eq_swap
  have s42 : (⟨s((4 : Fin 14), 2), e42⟩ : G14.edgeSet) = ⟨s(2, 4), e24⟩ := Subtype.ext Sym2.eq_swap
  have s43 : (⟨s((4 : Fin 14), 3), e43⟩ : G14.edgeSet) = ⟨s(3, 4), e34⟩ := Subtype.ext Sym2.eq_swap
  have s50 : (⟨s((5 : Fin 14), 0), e50⟩ : G14.edgeSet) = ⟨s(0, 5), e05⟩ := Subtype.ext Sym2.eq_swap
  have s51 : (⟨s((5 : Fin 14), 1), e51⟩ : G14.edgeSet) = ⟨s(1, 5), e15⟩ := Subtype.ext Sym2.eq_swap
  have s52 : (⟨s((5 : Fin 14), 2), e52⟩ : G14.edgeSet) = ⟨s(2, 5), e25⟩ := Subtype.ext Sym2.eq_swap
  have s60 : (⟨s((6 : Fin 14), 0), e60⟩ : G14.edgeSet) = ⟨s(0, 6), e06⟩ := Subtype.ext Sym2.eq_swap
  have s61 : (⟨s((6 : Fin 14), 1), e61⟩ : G14.edgeSet) = ⟨s(1, 6), e16⟩ := Subtype.ext Sym2.eq_swap
  have s62 : (⟨s((6 : Fin 14), 2), e62⟩ : G14.edgeSet) = ⟨s(2, 6), e26⟩ := Subtype.ext Sym2.eq_swap
  have ht3 := vertex_triple_G14 hsts color hcol 3 0 4 10 G14_nbrs_3 e30 e34 e310
  have hv0 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 0 3 5 6 G14_nbrs_0 e03 e05 e06)
  have hv1 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 1 4 5 6 G14_nbrs_1 e14 e15 e16)
  have hv2 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 2 4 5 6 G14_nbrs_2 e24 e25 e26)
  have hv3 := hsum _ _ _ ht3
  have hv4 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 4 1 2 3 G14_nbrs_4 e41 e42 e43)
  have hv5 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 5 0 1 2 G14_nbrs_5 e50 e51 e52)
  have hv6 := hsum _ _ _ (vertex_triple_G14 hsts color hcol 6 0 1 2 G14_nbrs_6 e60 e61 e62)
  rw [s30] at hv3
  rw [s41, s42, s43] at hv4
  rw [s50, s51, s52] at hv5
  rw [s60, s61, s62] at hv6
  have h1 := zmod3_bridge_eq
    (congrArg Prod.fst hv0) (congrArg Prod.fst hv1) (congrArg Prod.fst hv2)
    (congrArg Prod.fst hv3) (congrArg Prod.fst hv4) (congrArg Prod.fst hv5)
    (congrArg Prod.fst hv6)
  have h2 := zmod3_bridge_eq
    (congrArg Prod.snd hv0) (congrArg Prod.snd hv1) (congrArg Prod.snd hv2)
    (congrArg Prod.snd hv3) (congrArg Prod.snd hv4) (congrArg Prod.snd hv5)
    (congrArg Prod.snd hv6)
  have hφeq : φ (color ⟨s((3 : Fin 14), 10), e310⟩) = φ (color ⟨s((3 : Fin 14), 4), e34⟩) :=
    Prod.ext h1 h2
  exact ht3.2.2.1 (hinj hφeq).symm

private lemma not_universal_sts9 (blocks : Finset (Finset (Fin 9)))
    (hsts : IsSteinerTripleSystem blocks) (huniv : IsUniversal blocks) : False := by
  let O : Fin 9 := 0
  let A : Fin 9 := 1
  have hOA : O ≠ A := by decide
  obtain ⟨A', hT1⟩ := Triple.exists hsts hOA
  have hlt3 : ({O, A, A'} : Finset (Fin 9)).card < (Finset.univ : Finset (Fin 9)).card := by
    have h1 := Finset.card_insert_le O {A, A'}
    have h2 := Finset.card_insert_le A {A'}
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
    omega
  obtain ⟨B, _, hB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB
  obtain ⟨hBO, hBA, hBA'⟩ := hB
  obtain ⟨B', hT2⟩ := Triple.exists hsts hBO.symm
  have hA'O : A' ≠ O := hT1.2.1.symm
  have hA'A : A' ≠ A := hT1.2.2.1.symm
  have hB'O : B' ≠ O := hT2.2.1.symm
  have hB'B : B' ≠ B := hT2.2.2.1.symm
  have hB'A : B' ≠ A := by
    intro heq; subst heq; exact hBA' (hT2.symm23.unique hsts hT1)
  have hB'A' : B' ≠ A' := by
    intro heq; subst heq; exact hBA (hT2.symm23.unique hsts hT1.symm23)
  obtain ⟨p₂₂, hT3⟩ := Triple.exists hsts hBA.symm
  obtain ⟨p₁₂, hT4⟩ := Triple.exists hsts hBA'.symm
  obtain ⟨p₂₁, hT5⟩ := Triple.exists hsts hB'A.symm
  obtain ⟨p₁₁, hT6⟩ := Triple.exists hsts hB'A'.symm
  have hp22_A : p₂₂ ≠ A := hT3.2.1.symm
  have hp22_B : p₂₂ ≠ B := hT3.2.2.1.symm
  have hp22_O : p₂₂ ≠ O := by
    intro heq; subst heq; exact hBA' (hT3.symm23.unique hsts hT1.symm12)
  have hp22_A' : p₂₂ ≠ A' := by
    intro heq; subst heq; exact hBO (hT3.symm23.unique hsts hT1.symm12.symm23)
  have hp22_B' : p₂₂ ≠ B' := by
    intro heq; subst heq; exact hOA.symm (hT3.symm12.symm23.unique hsts hT2.symm12.symm23)
  have hp12_A' : p₁₂ ≠ A' := hT4.2.1.symm
  have hp12_B : p₁₂ ≠ B := hT4.2.2.1.symm
  have hp12_O : p₁₂ ≠ O := by
    intro heq; subst heq; exact hBA (hT4.symm23.unique hsts hT1.symm13.symm23)
  have hp12_A : p₁₂ ≠ A := by
    intro heq; subst heq; exact hBO (hT4.symm23.unique hsts hT1.symm13)
  have hp12_B' : p₁₂ ≠ B' := by
    intro heq; subst heq; exact hA'O (hT4.symm12.symm23.unique hsts hT2.symm12.symm23)
  have hp12_p22 : p₁₂ ≠ p₂₂ := by
    intro heq; subst heq; exact hA'A (hT4.symm13.unique hsts hT3.symm13)
  have hp21_A : p₂₁ ≠ A := hT5.2.1.symm
  have hp21_B' : p₂₁ ≠ B' := hT5.2.2.1.symm
  have hp21_O : p₂₁ ≠ O := by
    intro heq; subst heq; exact hB'A' (hT5.symm23.unique hsts hT1.symm12)
  have hp21_A' : p₂₁ ≠ A' := by
    intro heq; subst heq; exact hB'O (hT5.symm23.unique hsts hT1.symm12.symm23)
  have hp21_B : p₂₁ ≠ B := by
    intro heq; subst heq; exact hOA.symm (hT5.symm12.symm23.unique hsts hT2.symm13)
  have hp21_p22 : p₂₁ ≠ p₂₂ := by
    intro heq; subst heq; exact hB'B (hT5.symm23.unique hsts hT3.symm23)
  have hp11_A' : p₁₁ ≠ A' := hT6.2.1.symm
  have hp11_B' : p₁₁ ≠ B' := hT6.2.2.1.symm
  have hp11_O : p₁₁ ≠ O := by
    intro heq; subst heq; exact hB'A (hT6.symm23.unique hsts hT1.symm13.symm23)
  have hp11_A : p₁₁ ≠ A := by
    intro heq; subst heq; exact hB'O (hT6.symm23.unique hsts hT1.symm13)
  have hp11_B : p₁₁ ≠ B := by
    intro heq; subst heq; exact hA'O (hT6.symm12.symm23.unique hsts hT2.symm13)
  have hp11_p12 : p₁₁ ≠ p₁₂ := by
    intro heq; subst heq; exact hB'B (hT6.symm23.unique hsts hT4.symm23)
  have hp11_p21 : p₁₁ ≠ p₂₁ := by
    intro heq; subst heq; exact hA'A (hT6.symm13.unique hsts hT5.symm13)
  have hp12_p21 : p₁₂ ≠ p₂₁ := by
    intro heq
    have hlt7 : ({O, A, A', B, B', p₂₂, p₁₂} : Finset (Fin 9)).card <
        (Finset.univ : Finset (Fin 9)).card := by
      have c1 := Finset.card_insert_le O {A, A', B, B', p₂₂, p₁₂}
      have c2 := Finset.card_insert_le A {A', B, B', p₂₂, p₁₂}
      have c3 := Finset.card_insert_le A' {B, B', p₂₂, p₁₂}
      have c4 := Finset.card_insert_le B {B', p₂₂, p₁₂}
      have c5 := Finset.card_insert_le B' {p₂₂, p₁₂}
      have c6 := Finset.card_insert_le p₂₂ {p₁₂}
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
      omega
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt7
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    obtain ⟨huO, huA, huA', huB, huB', hup22, hup12⟩ := hu
    have hlt8 : ({O, A, A', B, B', p₂₂, p₁₂, u} : Finset (Fin 9)).card <
        (Finset.univ : Finset (Fin 9)).card := by
      have c1 := Finset.card_insert_le O {A, A', B, B', p₂₂, p₁₂, u}
      have c2 := Finset.card_insert_le A {A', B, B', p₂₂, p₁₂, u}
      have c3 := Finset.card_insert_le A' {B, B', p₂₂, p₁₂, u}
      have c4 := Finset.card_insert_le B {B', p₂₂, p₁₂, u}
      have c5 := Finset.card_insert_le B' {p₂₂, p₁₂, u}
      have c6 := Finset.card_insert_le p₂₂ {p₁₂, u}
      have c7 := Finset.card_insert_le p₁₂ {u}
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
      omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt8
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨hvO, hvA, hvA', hvB, hvB', hvp22, hvp12, hvu⟩ := hv
    have hc9 : ({O, A, A', B, B', p₂₂, p₁₂, u, v} : Finset (Fin 9)).card = 9 := by
      rw [Finset.card_insert_of_notMem (by simp [hOA, hA'O.symm, hBO.symm, hB'O.symm, hp22_O.symm, hp12_O.symm, huO.symm, hvO.symm]),
          Finset.card_insert_of_notMem (by simp [hA'A.symm, hBA.symm, hB'A.symm, hp22_A.symm, hp12_A.symm, huA.symm, hvA.symm]),
          Finset.card_insert_of_notMem (by simp [hBA'.symm, hB'A'.symm, hp22_A'.symm, hp12_A'.symm, huA'.symm, hvA'.symm]),
          Finset.card_insert_of_notMem (by simp [hB'B.symm, hp22_B.symm, hp12_B.symm, huB.symm, hvB.symm]),
          Finset.card_insert_of_notMem (by simp [hp22_B'.symm, hp12_B'.symm, huB'.symm, hvB'.symm]),
          Finset.card_insert_of_notMem (by simp [hp12_p22.symm, hup22.symm, hvp22.symm]),
          Finset.card_insert_of_notMem (by simp [hup12.symm, hvp12.symm]),
          Finset.card_insert_of_notMem (by simp [hvu.symm]),
          Finset.card_singleton]
    have huniv9' : ({O, A, A', B, B', p₂₂, p₁₂, u, v} : Finset (Fin 9)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hc9, Fintype.card_fin])
    have hcov' : ∀ w : Fin 9,
        w = O ∨ w = A ∨ w = A' ∨ w = B ∨ w = B' ∨ w = p₂₂ ∨ w = p₁₂ ∨ w = u ∨ w = v := by
      intro w
      have hw : w ∈ ({O, A, A', B, B', p₂₂, p₁₂, u, v} : Finset (Fin 9)) := by
        rw [huniv9']; exact Finset.mem_univ w
      simpa [Finset.mem_insert, Finset.mem_singleton] using hw
    have hT5' : Triple blocks A B' p₁₂ := heq.symm ▸ hT5
    have hAuv : Triple blocks A u v :=
      triple_forced_of_fin9 hsts (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
        hT1.symm12 hT3 hT5' huA huO huA' huB hup22 huB' hup12
    have hBuv : Triple blocks B u v :=
      triple_forced_of_fin9 hsts (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
        hT2.symm12 hT3.symm12 hT4.symm12 huB huO huB' huA hup22 huA' hup12
    exact hBA (hBuv.symm13.symm12.unique hsts hAuv.symm13.symm12)
  have hp11_p22 : p₁₁ ≠ p₂₂ := by
    intro heq
    have hlt8 : ({O, A, A', B, B', p₂₂, p₁₂, p₂₁} : Finset (Fin 9)).card <
        (Finset.univ : Finset (Fin 9)).card := by
      have c1 := Finset.card_insert_le O {A, A', B, B', p₂₂, p₁₂, p₂₁}
      have c2 := Finset.card_insert_le A {A', B, B', p₂₂, p₁₂, p₂₁}
      have c3 := Finset.card_insert_le A' {B, B', p₂₂, p₁₂, p₂₁}
      have c4 := Finset.card_insert_le B {B', p₂₂, p₁₂, p₂₁}
      have c5 := Finset.card_insert_le B' {p₂₂, p₁₂, p₂₁}
      have c6 := Finset.card_insert_le p₂₂ {p₁₂, p₂₁}
      have c7 := Finset.card_insert_le p₁₂ {p₂₁}
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
      omega
    obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt8
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₀
    obtain ⟨hwO, hwA, hwA', hwB, hwB', hwp22, hwp12, hwp21⟩ := hw₀
    have hc9 : ({O, A, A', B, B', p₂₂, p₁₂, p₂₁, w₀} : Finset (Fin 9)).card = 9 := by
      rw [Finset.card_insert_of_notMem (by simp [hOA, hA'O.symm, hBO.symm, hB'O.symm, hp22_O.symm, hp12_O.symm, hp21_O.symm, hwO.symm]),
          Finset.card_insert_of_notMem (by simp [hA'A.symm, hBA.symm, hB'A.symm, hp22_A.symm, hp12_A.symm, hp21_A.symm, hwA.symm]),
          Finset.card_insert_of_notMem (by simp [hBA'.symm, hB'A'.symm, hp22_A'.symm, hp12_A'.symm, hp21_A'.symm, hwA'.symm]),
          Finset.card_insert_of_notMem (by simp [hB'B.symm, hp22_B.symm, hp12_B.symm, hp21_B.symm, hwB.symm]),
          Finset.card_insert_of_notMem (by simp [hp22_B'.symm, hp12_B'.symm, hp21_B'.symm, hwB'.symm]),
          Finset.card_insert_of_notMem (by simp [hp12_p22.symm, hp21_p22.symm, hwp22.symm]),
          Finset.card_insert_of_notMem (by simp [hp12_p21, hwp12.symm]),
          Finset.card_insert_of_notMem (by simp [hwp21.symm]),
          Finset.card_singleton]
    have huniv9' : ({O, A, A', B, B', p₂₂, p₁₂, p₂₁, w₀} : Finset (Fin 9)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hc9, Fintype.card_fin])
    have hcov' : ∀ w : Fin 9,
        w = O ∨ w = A ∨ w = A' ∨ w = B ∨ w = B' ∨ w = p₂₂ ∨ w = p₁₂ ∨ w = p₂₁ ∨ w = w₀ := by
      intro w
      have hw : w ∈ ({O, A, A', B, B', p₂₂, p₁₂, p₂₁, w₀} : Finset (Fin 9)) := by
        rw [huniv9']; exact Finset.mem_univ w
      simpa [Finset.mem_insert, Finset.mem_singleton] using hw
    have hT6' : Triple blocks A' B' p₂₂ := heq ▸ hT6
    have hBp21w : Triple blocks B p₂₁ w₀ :=
      triple_forced_of_fin9 hsts (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
        hT2.symm12 hT3.symm12 hT4.symm12 hp21_B hp21_O hp21_B' hp21_A hp21_p22 hp21_A' hp12_p21.symm
    have hA'p21w : Triple blocks A' p₂₁ w₀ :=
      triple_forced_of_fin9 hsts (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
        hT1.symm13.symm23 hT4 hT6' hp21_A' hp21_O hp21_A hp21_B hp12_p21.symm hp21_B' hp21_p22
    exact hBA' (hBp21w.symm13.symm12.unique hsts hA'p21w.symm13.symm12)
  have hcard9 : ({O, A, A', B, B', p₂₂, p₁₂, p₂₁, p₁₁} : Finset (Fin 9)).card = 9 := by
    rw [Finset.card_insert_of_notMem (by simp [hOA, hA'O.symm, hBO.symm, hB'O.symm, hp22_O.symm, hp12_O.symm, hp21_O.symm, hp11_O.symm]),
        Finset.card_insert_of_notMem (by simp [hA'A.symm, hBA.symm, hB'A.symm, hp22_A.symm, hp12_A.symm, hp21_A.symm, hp11_A.symm]),
        Finset.card_insert_of_notMem (by simp [hBA'.symm, hB'A'.symm, hp22_A'.symm, hp12_A'.symm, hp21_A'.symm, hp11_A'.symm]),
        Finset.card_insert_of_notMem (by simp [hB'B.symm, hp22_B.symm, hp12_B.symm, hp21_B.symm, hp11_B.symm]),
        Finset.card_insert_of_notMem (by simp [hp22_B'.symm, hp12_B'.symm, hp21_B'.symm, hp11_B'.symm]),
        Finset.card_insert_of_notMem (by simp [hp12_p22.symm, hp21_p22.symm, hp11_p22.symm]),
        Finset.card_insert_of_notMem (by simp [hp12_p21, hp11_p12.symm]),
        Finset.card_insert_of_notMem (by simp [hp11_p21.symm]),
        Finset.card_singleton]
  have huniv9 : ({O, A, A', B, B', p₂₂, p₁₂, p₂₁, p₁₁} : Finset (Fin 9)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard9, Fintype.card_fin])
  have hcov : ∀ w : Fin 9,
      w = O ∨ w = A ∨ w = A' ∨ w = B ∨ w = B' ∨ w = p₂₂ ∨ w = p₁₂ ∨ w = p₂₁ ∨ w = p₁₁ := by
    intro w
    have hw : w ∈ ({O, A, A', B, B', p₂₂, p₁₂, p₂₁, p₁₁} : Finset (Fin 9)) := by
      rw [huniv9]; exact Finset.mem_univ w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw
  have hT7 : Triple blocks A p₁₂ p₁₁ :=
    triple_forced_of_fin9 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT1.symm12 hT3 hT5 hp12_A hp12_O hp12_A' hp12_B hp12_p22 hp12_B' hp12_p21
  have hT8 : Triple blocks A' p₂₂ p₂₁ :=
    triple_forced_of_fin9 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT1.symm13.symm23 hT4 hT6 hp22_A' hp22_O hp22_A hp22_B hp12_p22.symm hp22_B' hp11_p22.symm
  have hT9 : Triple blocks B p₂₁ p₁₁ :=
    triple_forced_of_fin9 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT2.symm12 hT3.symm12 hT4.symm12 hp21_B hp21_O hp21_B' hp21_A hp21_p22 hp21_A' hp12_p21.symm
  have hT10 : Triple blocks B' p₂₂ p₁₂ :=
    triple_forced_of_fin9 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT2.symm13.symm23 hT5.symm12 hT6.symm12 hp22_B' hp22_O hp22_B hp22_A hp21_p22.symm hp22_A' hp11_p22.symm
  have hT11 : Triple blocks p₂₂ O p₁₁ :=
    triple_forced_of_fin9 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT3.symm13 hT8.symm12 hT10.symm12 hp22_O.symm hBO.symm hOA hA'O.symm hp21_O.symm hB'O.symm hp12_O.symm
  have hT12 : Triple blocks O p₁₂ p₂₁ :=
    triple_forced_of_fin9 hsts (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      hT1 hT2 hT11.symm12 hp12_O hp12_A hp12_A' hp12_B hp12_B' hp12_p22 hp11_p12.symm
  let φ : Fin 9 → ZMod 3 × ZMod 3 := fun x =>
    if x = O then (0, 0)
    else if x = A then (1, 0)
    else if x = A' then (2, 0)
    else if x = B then (0, 1)
    else if x = B' then (0, 2)
    else if x = p₂₂ then (2, 2)
    else if x = p₁₂ then (1, 2)
    else if x = p₂₁ then (2, 1)
    else (1, 1)
  have hφO : φ O = (0, 0) := by simp [φ]
  have hφA : φ A = (1, 0) := by simp [φ, hOA.symm]
  have hφA' : φ A' = (2, 0) := by simp [φ, hA'O, hA'A]
  have hφB : φ B = (0, 1) := by simp [φ, hBO, hBA, hBA']
  have hφB' : φ B' = (0, 2) := by simp [φ, hB'O, hB'A, hB'A', hB'B]
  have hφ22 : φ p₂₂ = (2, 2) := by simp [φ, hp22_O, hp22_A, hp22_A', hp22_B, hp22_B']
  have hφ12 : φ p₁₂ = (1, 2) := by simp [φ, hp12_O, hp12_A, hp12_A', hp12_B, hp12_B', hp12_p22]
  have hφ21 : φ p₂₁ = (2, 1) := by simp [φ, hp21_O, hp21_A, hp21_A', hp21_B, hp21_B', hp21_p22, hp12_p21.symm]
  have hφ11 : φ p₁₁ = (1, 1) := by simp [φ, hp11_O, hp11_A, hp11_A', hp11_B, hp11_B', hp11_p22, hp11_p12, hp11_p21]
  have hs1 : φ O + φ A + φ A' = 0 := by rw [hφO, hφA, hφA']; decide
  have hs2 : φ O + φ B + φ B' = 0 := by rw [hφO, hφB, hφB']; decide
  have hs3 : φ A + φ B + φ p₂₂ = 0 := by rw [hφA, hφB, hφ22]; decide
  have hs4 : φ A' + φ B + φ p₁₂ = 0 := by rw [hφA', hφB, hφ12]; decide
  have hs5 : φ A + φ B' + φ p₂₁ = 0 := by rw [hφA, hφB', hφ21]; decide
  have hs6 : φ A' + φ B' + φ p₁₁ = 0 := by rw [hφA', hφB', hφ11]; decide
  have hs7 : φ A + φ p₁₂ + φ p₁₁ = 0 := by rw [hφA, hφ12, hφ11]; decide
  have hs8 : φ A' + φ p₂₂ + φ p₂₁ = 0 := by rw [hφA', hφ22, hφ21]; decide
  have hs9 : φ B + φ p₂₁ + φ p₁₁ = 0 := by rw [hφB, hφ21, hφ11]; decide
  have hs10 : φ B' + φ p₂₂ + φ p₁₂ = 0 := by rw [hφB', hφ22, hφ12]; decide
  have hs11 : φ p₂₂ + φ O + φ p₁₁ = 0 := by rw [hφ22, hφO, hφ11]; decide
  have hs12 : φ O + φ p₁₂ + φ p₂₁ = 0 := by rw [hφO, hφ12, hφ21]; decide
  rcases pair_sum_of_triple hT1 hs1 with ⟨k1a, k1b, k1c, k1d, k1e, k1f⟩
  rcases pair_sum_of_triple hT2 hs2 with ⟨k2a, k2b, k2c, k2d, k2e, k2f⟩
  rcases pair_sum_of_triple hT3 hs3 with ⟨k3a, k3b, k3c, k3d, k3e, k3f⟩
  rcases pair_sum_of_triple hT4 hs4 with ⟨k4a, k4b, k4c, k4d, k4e, k4f⟩
  rcases pair_sum_of_triple hT5 hs5 with ⟨k5a, k5b, k5c, k5d, k5e, k5f⟩
  rcases pair_sum_of_triple hT6 hs6 with ⟨k6a, k6b, k6c, k6d, k6e, k6f⟩
  rcases pair_sum_of_triple hT7 hs7 with ⟨k7a, k7b, k7c, k7d, k7e, k7f⟩
  rcases pair_sum_of_triple hT8 hs8 with ⟨k8a, k8b, k8c, k8d, k8e, k8f⟩
  rcases pair_sum_of_triple hT9 hs9 with ⟨k9a, k9b, k9c, k9d, k9e, k9f⟩
  rcases pair_sum_of_triple hT10 hs10 with ⟨k10a, k10b, k10c, k10d, k10e, k10f⟩
  rcases pair_sum_of_triple hT11 hs11 with ⟨k11a, k11b, k11c, k11d, k11e, k11f⟩
  rcases pair_sum_of_triple hT12 hs12 with ⟨k12a, k12b, k12c, k12d, k12e, k12f⟩
  have hpair : ∀ x y : Fin 9, x ≠ y → ∃ w : Fin 9, Triple blocks x y w ∧ φ x + φ y + φ w = 0 := by
    intro x y hxy
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hcov y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | assumption
  have hinj : Function.Injective φ := by
    intro x y hxy
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hcov y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try rfl
    all_goals (
      simp only [hφO, hφA, hφA', hφB, hφB', hφ22, hφ12, hφ21, hφ11] at hxy
      exact absurd hxy (by decide))
  apply not_universal_of_zmod3_inj hsts huniv φ hinj
  intro x y z hxyz
  obtain ⟨w, hxyw, hsw⟩ := hpair x y hxyz.1
  rw [hxyz.unique hsts hxyw]
  exact hsw

theorem OMA.solution : OMA.R_opg_universal_steiner_triple_systems_R1.H2 := by
  intro n hn
  by_contra hlt
  push_neg at hlt
  rcases hn with ⟨blocks, hsts, huniv⟩
  have h3 : 3 ≤ n := by
    obtain ⟨_, hcol⟩ := huniv 14 G14 G14_cubic
    obtain ⟨b, hb, _⟩ := hcol 0
    have hcard : b.card = 3 := hsts.1 b hb
    have hle : b.card ≤ n := by
      simpa using Finset.card_le_univ b
    omega
  obtain ⟨k, hk⟩ := sts_two_dvd_sub_one hsts (by omega)
  obtain ⟨m, hm⟩ := sts_six_dvd_mul_sub_one hsts
  have hodd : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 := by omega
  rcases hodd with rfl | rfl | rfl | rfl | rfl
  · exact not_universal_sts3 blocks hsts huniv
  · omega
  · exact not_universal_sts7 blocks hsts huniv
  · exact not_universal_sts9 blocks hsts huniv
  · omega
