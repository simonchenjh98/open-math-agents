import OMAReductions.R_Erdos743_erdos_743_R1

namespace OMA.P_Erdos743_R1_H1

open SimpleGraph Erdos743

private def EdgeInRegion {n : ℕ} (s M : ℕ) (u v : Fin n) : Prop :=
  s ≤ u.val ∧ s ≤ v.val ∧ (u.val - s) + (v.val - s) ≤ M

private def StrideSet (M : ℕ) : Set ℕ :=
  { k : ℕ | 2 ≤ k ∧ k ≤ M + 1 ∧ k % 2 = (M + 1) % 2 }

private def starEmbed (n s M : ℕ) (hsM : s + M < n) (c : Fin (M + 1)) (x : Fin (M + 1)) : Fin n :=
  if x = c then ⟨s, by omega⟩
  else if x.val < c.val then ⟨s + x.val + 1, by omega⟩
  else ⟨s + x.val, by omega⟩

private lemma starEmbed_injective (n s M : ℕ) (hsM : s + M < n) (c : Fin (M + 1)) :
    Function.Injective (starEmbed n s M hsM c) := by
  intro x y h
  simp only [starEmbed] at h
  split_ifs at h <;> simp only [Fin.ext_iff] at * <;> omega

private lemma starEmbed_adj {n s M : ℕ} (hsM : s + M < n) (c : Fin (M + 1))
    {u v : Fin n} (h : ((starGraph c).map (starEmbed n s M hsM c)).Adj u v) :
    EdgeInRegion s M u v ∧ (u.val = s ∨ v.val = s) := by
  rcases h with ⟨huv, a, b, hab, rfl, rfl⟩
  rw [starGraph_adj] at hab
  rcases hab with ⟨hne, rfl | rfl⟩
  · simp only [starEmbed, ite_true, hne.symm, ite_false, EdgeInRegion]
    split_ifs <;> refine ⟨⟨by omega, by dsimp; omega, by dsimp; omega⟩, Or.inl rfl⟩
  · simp only [starEmbed, ite_true, hne, ite_false, EdgeInRegion]
    split_ifs <;> refine ⟨⟨by dsimp; omega, by omega, by dsimp; omega⟩, Or.inr rfl⟩

private def pathEmbed (n s M : ℕ) (hsM : s + M < n) (t : Fin (M + 1)) : Fin n :=
  if t.val % 2 = 0 then ⟨s + (M - t.val / 2), by omega⟩
  else ⟨s + t.val / 2, by omega⟩

private lemma pathEmbed_injective (n s M : ℕ) (hsM : s + M < n) :
    Function.Injective (pathEmbed n s M hsM) := by
  intro x y h
  simp only [pathEmbed] at h
  split_ifs at h <;> simp only [Fin.ext_iff] at * <;> omega

private lemma pathEmbed_adj {n s M : ℕ} (hsM : s + M < n)
    {u v : Fin n} (h : ((pathGraph (M + 1)).map (pathEmbed n s M hsM)).Adj u v) :
    EdgeInRegion s M u v ∧ M - 1 ≤ (u.val - s) + (v.val - s) := by
  rcases h with ⟨huv, a, b, hab, rfl, rfl⟩
  rw [pathGraph_adj] at hab
  simp only [pathEmbed, EdgeInRegion]
  split_ifs <;> dsimp <;> omega

private lemma disjoint_edgeSet_of_adj {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : ∀ u v : V, G₁.Adj u v → ¬ G₂.Adj u v) :
    Disjoint G₁.edgeSet G₂.edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ u v => exact h u v he1 he2

private lemma map_iso_adj {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → U) (u v : U) :
    (G.map (g ∘ e)).Adj u v ↔ (H.map g).Adj u v := by
  constructor
  · rintro ⟨huv, a, b, hab, rfl, rfl⟩
    exact ⟨huv, e a, e b, e.map_rel_iff.mpr hab, rfl, rfl⟩
  · rintro ⟨huv, a, b, hab, rfl, rfl⟩
    refine ⟨huv, e.symm a, e.symm b, e.symm.map_rel_iff.mpr hab, by simp, by simp⟩

private lemma packStride (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) :
    ∀ M s : ℕ, s + M < n →
      (∀ k ∈ StrideSet M, (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k)) →
      ∃ f : ∀ (k : ℕ), k ∈ StrideSet M → Fin k → Fin n,
        (∀ k (hk : k ∈ StrideSet M), Function.Injective (f k hk)) ∧
        (∀ k (hk : k ∈ StrideSet M), ∀ u v : Fin n,
          ((T k).map (f k hk)).Adj u v → EdgeInRegion s M u v) ∧
        (∀ k l (hk : k ∈ StrideSet M) (hl : l ∈ StrideSet M), k < l →
          Disjoint ((T k).map (f k hk)).edgeSet ((T l).map (f l hl)).edgeSet) := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro s hsM hT
    by_cases hM0 : M = 0
    · subst hM0
      refine ⟨fun k hk => False.elim (by rcases hk with ⟨h1, h2, _⟩; omega), ?_, ?_, ?_⟩
      · intro k hk; rcases hk with ⟨h1, h2, _⟩; omega
      · intro k hk; rcases hk with ⟨h1, h2, _⟩; omega
      · intro k _ hk; rcases hk with ⟨h1, h2, _⟩; omega
    · have htop_mem : M + 1 ∈ StrideSet M := ⟨by omega, le_rfl, rfl⟩
      have hsub : ∀ k ∈ StrideSet (M - 2), k ∈ StrideSet M := by
        intro k hk
        rcases hk with ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, by omega⟩
      have hprev_mem : ∀ k ∈ StrideSet M, k ≠ M + 1 → k ∈ StrideSet (M - 2) := by
        intro k hk hne
        rcases hk with ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, by omega⟩
      rcases hT (M + 1) htop_mem with ⟨c, hc⟩ | ⟨e⟩
      · -- Top tree T (M + 1) is a star: place center at s, recurse on (s + 1, M - 2)
        have hrec_lt : M - 2 < M := by omega
        have hrec_bd : (s + 1) + (M - 2) < n := by omega
        obtain ⟨f_prev, hinj_prev, hreg_prev, hdisj_prev⟩ :=
          ih (M - 2) hrec_lt (s + 1) hrec_bd (fun k hk => hT k (hsub k hk))
        let f_top : Fin (M + 1) → Fin n := starEmbed n s M hsM c
        let f : ∀ (k : ℕ), k ∈ StrideSet M → Fin k → Fin n := fun k hk =>
          if hEq : k = M + 1 then hEq.symm ▸ f_top
          else f_prev k (hprev_mem k hk hEq)
        have hf_top_adj : ∀ u v : Fin n, ((T (M + 1)).map f_top).Adj u v →
            EdgeInRegion s M u v ∧ (u.val = s ∨ v.val = s) := by
          intro u v huv
          rw [hc] at huv
          exact starEmbed_adj hsM c huv
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk
          dsimp only [f]
          split_ifs with hEq
          · subst hEq
            exact starEmbed_injective n s M hsM c
          · exact hinj_prev k (hprev_mem k hk hEq)
        · intro k hk u v huv
          dsimp only [f] at huv
          split_ifs at huv with hEq
          · subst hEq
            exact (hf_top_adj u v huv).1
          · have hprev := hprev_mem k hk hEq
            have hM2 : 2 ≤ M := by rcases hprev with ⟨h1, h2, _⟩; omega
            have hreg := hreg_prev k hprev u v huv
            rcases hreg with ⟨hu, hv, hsum⟩
            exact ⟨by omega, by omega, by omega⟩
        · intro k l hk hl hkl
          have hk_ne : k ≠ M + 1 := by
            rcases hl with ⟨_, hl2, _⟩
            omega
          have hk_prev := hprev_mem k hk hk_ne
          have hM2 : 2 ≤ M := by rcases hk_prev with ⟨h1, h2, _⟩; omega
          by_cases hl_eq : l = M + 1
          · subst hl_eq
            apply disjoint_edgeSet_of_adj
            intro u v huvk huvl
            have hfk : f k hk = f_prev k hk_prev := dif_neg hk_ne
            have hfl : f (M + 1) hl = f_top := dif_pos rfl
            rw [hfk] at huvk
            rw [hfl] at huvl
            have hreg := hreg_prev k hk_prev u v huvk
            have htop := (hf_top_adj u v huvl).2
            rcases hreg with ⟨hu, hv, _⟩
            omega
          · have hl_prev := hprev_mem l hl hl_eq
            have hfk : f k hk = f_prev k hk_prev := dif_neg hk_ne
            have hfl : f l hl = f_prev l hl_prev := dif_neg hl_eq
            rw [hfk, hfl]
            exact hdisj_prev k l hk_prev hl_prev hkl
      · -- Top tree T (M + 1) is a path: place along anti-diagonals M-1 and M, recurse on (s, M - 2)
        have hrec_lt : M - 2 < M := by omega
        have hrec_bd : s + (M - 2) < n := by omega
        obtain ⟨f_prev, hinj_prev, hreg_prev, hdisj_prev⟩ :=
          ih (M - 2) hrec_lt s hrec_bd (fun k hk => hT k (hsub k hk))
        let f_top : Fin (M + 1) → Fin n := pathEmbed n s M hsM ∘ e
        let f : ∀ (k : ℕ), k ∈ StrideSet M → Fin k → Fin n := fun k hk =>
          if hEq : k = M + 1 then hEq.symm ▸ f_top
          else f_prev k (hprev_mem k hk hEq)
        have hf_top_adj : ∀ u v : Fin n, ((T (M + 1)).map f_top).Adj u v →
            EdgeInRegion s M u v ∧ M - 1 ≤ (u.val - s) + (v.val - s) := by
          intro u v huv
          have huv' := (map_iso_adj e (pathEmbed n s M hsM) u v).mp huv
          exact pathEmbed_adj hsM huv'
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk
          dsimp only [f]
          split_ifs with hEq
          · subst hEq
            exact (pathEmbed_injective n s M hsM).comp e.injective
          · exact hinj_prev k (hprev_mem k hk hEq)
        · intro k hk u v huv
          dsimp only [f] at huv
          split_ifs at huv with hEq
          · subst hEq
            exact (hf_top_adj u v huv).1
          · have hprev := hprev_mem k hk hEq
            have hreg := hreg_prev k hprev u v huv
            rcases hreg with ⟨hu, hv, hsum⟩
            exact ⟨hu, hv, by omega⟩
        · intro k l hk hl hkl
          have hk_ne : k ≠ M + 1 := by
            rcases hl with ⟨_, hl2, _⟩
            omega
          have hk_prev := hprev_mem k hk hk_ne
          have hM2 : 2 ≤ M := by rcases hk_prev with ⟨h1, h2, _⟩; omega
          by_cases hl_eq : l = M + 1
          · subst hl_eq
            apply disjoint_edgeSet_of_adj
            intro u v huvk huvl
            have hfk : f k hk = f_prev k hk_prev := dif_neg hk_ne
            have hfl : f (M + 1) hl = f_top := dif_pos rfl
            rw [hfk] at huvk
            rw [hfl] at huvl
            have hreg := hreg_prev k hk_prev u v huvk
            have htop := (hf_top_adj u v huvl).2
            rcases hreg with ⟨_, _, hsum⟩
            omega
          · have hl_prev := hprev_mem l hl hl_eq
            have hfk : f k hk = f_prev k hk_prev := dif_neg hk_ne
            have hfl : f l hl = f_prev l hl_prev := dif_neg hl_eq
            rw [hfk, hfl]
            exact hdisj_prev k l hk_prev hl_prev hkl

private lemma map_rev_adj {n k : ℕ} {G : SimpleGraph (Fin k)} (g : Fin k → Fin n)
    {u v : Fin n} (h : (G.map (Fin.rev ∘ g)).Adj u v) :
    (G.map g).Adj u.rev v.rev := by
  rcases h with ⟨huv, a, b, hab, hu, hv⟩
  refine ⟨fun hrev => huv (Fin.rev_injective hrev), a, b, hab, ?_, ?_⟩
  · change (g a).rev = u at hu
    rw [← hu, Fin.rev_rev]
  · change (g b).rev = v at hv
    rw [← hv, Fin.rev_rev]

theorem main_H1 : OMA.R_Erdos743_erdos_743_R1.H1 := by
  classical
  intro n T hT _hnonstar
  by_cases hn2 : n < 2
  · refine ⟨fun k => False.elim (by rcases k.2 with ⟨h1, h2⟩; omega), ?_, ?_⟩
    · intro k; rcases k.2 with ⟨h1, h2⟩; omega
    · intro k; rcases k.2 with ⟨h1, h2⟩; omega
  · have hM1_bd : 0 + (n - 1) < n := by omega
    have hM2_bd : 0 + (n - 2) < n := by omega
    have hT1 : ∀ k ∈ StrideSet (n - 1),
        (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k) := by
      intro k hk
      rcases hk with ⟨h1, h2, _⟩
      exact (hT k ⟨h1, by omega⟩).2
    have hT2 : ∀ k ∈ StrideSet (n - 2),
        (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k) := by
      intro k hk
      rcases hk with ⟨h1, h2, _⟩
      exact (hT k ⟨h1, by omega⟩).2
    obtain ⟨f₁, hinj₁, hreg₁, hdisj₁⟩ := packStride n T (n - 1) 0 hM1_bd hT1
    obtain ⟨f₂, hinj₂, hreg₂, hdisj₂⟩ := packStride n T (n - 2) 0 hM2_bd hT2
    have hmem₁ : ∀ k ∈ Set.Icc 2 n, k % 2 = n % 2 → k ∈ StrideSet (n - 1) := by
      intro k hk hpar
      rcases hk with ⟨h1, h2⟩
      exact ⟨h1, by omega, by omega⟩
    have hmem₂ : ∀ k ∈ Set.Icc 2 n, k % 2 ≠ n % 2 → k ∈ StrideSet (n - 2) := by
      intro k hk hpar
      rcases hk with ⟨h1, h2⟩
      exact ⟨h1, by omega, by omega⟩
    let f : (k : Set.Icc 2 n) → Fin k → Fin n := fun k =>
      if hpar : (k : ℕ) % 2 = n % 2 then f₁ k (hmem₁ k k.2 hpar)
      else Fin.rev ∘ f₂ k (hmem₂ k k.2 hpar)
    refine ⟨f, ?_, ?_⟩
    · intro k
      dsimp only [f]
      split_ifs with hpar
      · exact hinj₁ k (hmem₁ k k.2 hpar)
      · exact Fin.rev_injective.comp (hinj₂ k (hmem₂ k k.2 hpar))
    · intro k l hkl
      by_cases hkpar : (k : ℕ) % 2 = n % 2 <;> by_cases hlpar : (l : ℕ) % 2 = n % 2
      · have hfk : f k = f₁ k (hmem₁ k k.2 hkpar) := dif_pos hkpar
        have hfl : f l = f₁ l (hmem₁ l l.2 hlpar) := dif_pos hlpar
        rw [hfk, hfl]
        exact hdisj₁ k l (hmem₁ k k.2 hkpar) (hmem₁ l l.2 hlpar) hkl
      · apply disjoint_edgeSet_of_adj
        intro u v huvk huvl
        have hfk : f k = f₁ k (hmem₁ k k.2 hkpar) := dif_pos hkpar
        have hfl : f l = Fin.rev ∘ f₂ l (hmem₂ l l.2 hlpar) := dif_neg hlpar
        rw [hfk] at huvk
        rw [hfl] at huvl
        have hr1 := hreg₁ k (hmem₁ k k.2 hkpar) u v huvk
        have hr2 := hreg₂ l (hmem₂ l l.2 hlpar) u.rev v.rev (map_rev_adj _ huvl)
        rcases hr1 with ⟨_, _, hsum1⟩
        rcases hr2 with ⟨_, _, hsum2⟩
        simp only [Fin.val_rev, Nat.sub_zero] at hsum1 hsum2
        have hu_lt := u.isLt
        have hv_lt := v.isLt
        omega
      · apply disjoint_edgeSet_of_adj
        intro u v huvk huvl
        have hfk : f k = Fin.rev ∘ f₂ k (hmem₂ k k.2 hkpar) := dif_neg hkpar
        have hfl : f l = f₁ l (hmem₁ l l.2 hlpar) := dif_pos hlpar
        rw [hfk] at huvk
        rw [hfl] at huvl
        have hr1 := hreg₁ l (hmem₁ l l.2 hlpar) u v huvl
        have hr2 := hreg₂ k (hmem₂ k k.2 hkpar) u.rev v.rev (map_rev_adj _ huvk)
        rcases hr1 with ⟨_, _, hsum1⟩
        rcases hr2 with ⟨_, _, hsum2⟩
        simp only [Fin.val_rev, Nat.sub_zero] at hsum1 hsum2
        have hu_lt := u.isLt
        have hv_lt := v.isLt
        omega
      · apply disjoint_edgeSet_of_adj
        intro u v huvk huvl
        have hfk : f k = Fin.rev ∘ f₂ k (hmem₂ k k.2 hkpar) := dif_neg hkpar
        have hfl : f l = Fin.rev ∘ f₂ l (hmem₂ l l.2 hlpar) := dif_neg hlpar
        rw [hfk] at huvk
        rw [hfl] at huvl
        have hdisj := hdisj₂ k l (hmem₂ k k.2 hkpar) (hmem₂ l l.2 hlpar) hkl
        have he1 : Sym2.mk (u.rev, v.rev) ∈ ((T k).map (f₂ k (hmem₂ k k.2 hkpar))).edgeSet :=
          map_rev_adj _ huvk
        have he2 : Sym2.mk (u.rev, v.rev) ∈ ((T l).map (f₂ l (hmem₂ l l.2 hlpar))).edgeSet :=
          map_rev_adj _ huvl
        exact Set.disjoint_left.mp hdisj he1 he2

end OMA.P_Erdos743_R1_H1

theorem OMA.solution : OMA.R_Erdos743_erdos_743_R1.H1 :=
  OMA.P_Erdos743_R1_H1.main_H1
