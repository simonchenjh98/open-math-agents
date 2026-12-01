import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
A compact 560-bit reverse unit propagation certificate for `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2`.
Input clauses encode the signotope packet rule, cup-cap witness exclusions, and
anchor hypotheses; every learned clause and propagation chain is verified inside
the Lean 4 kernel via `decide +kernel`.
-/

namespace OMA.CupCapCertificate

private abbrev Clause := Nat × Nat

private def Holds (val : Nat → Bool) (p : Clause) : Prop :=
  ∃ i, (p.1.testBit i = true ∧ val i = true) ∨ (p.2.testBit i = true ∧ val i = false)

private def Extends (val : Nat → Bool) (known : Clause) : Prop :=
  (∀ i, known.1.testBit i = true → val i = true) ∧
  (∀ i, known.2.testBit i = true → val i = false)

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)

private def remaining (p known : Clause) : Clause := (clearBits p.1 known.2, clearBits p.2 known.1)

private theorem remaining_sound {val : Nat → Bool} {p known : Clause}
    (hv : Holds val p) (hk : Extends val known) : Holds val (remaining p known) := by
  rcases hv with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
  · have hnot : known.2.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      simpa [he] using hk.2 i hn
    exact ⟨i, Or.inl ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩
  · have hnot : known.1.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      simpa [he] using hk.1 i hn
    exact ⟨i, Or.inr ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩

private theorem not_holds_empty (val : Nat → Bool) : ¬ Holds val (0, 0) := by
  simp [Holds]

private def point (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_point (i j : Nat) : (point i).testBit j = decide (i = j) := by
  simp [point, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem positive_unit {val : Nat → Bool} {i : Nat} (h : Holds val (point i, 0)) :
    val i = true := by
  simpa [Holds] using h

private theorem negative_unit {val : Nat → Bool} {i : Nat} (h : Holds val (0, point i)) :
    val i = false := by
  simpa [Holds] using h

private theorem extend_pos {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = true) : Extends val (known.1 ||| point i, known.2) := by
  refine ⟨?_, h.2⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.1 j) (fun e => e ▸ hi)

private theorem extend_neg {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = false) : Extends val (known.1, known.2 ||| point i) := by
  refine ⟨h.1, ?_⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.2 j) (fun e => e ▸ hi)

private def fastLog2 (x : Nat) : Nat :=
  let b9 : Nat := if x >>> 512 = 0 then 0 else 512
  let x := x >>> b9
  let b8 : Nat := if x >>> 256 = 0 then 0 else 256
  let x := x >>> b8
  let b7 : Nat := if x >>> 128 = 0 then 0 else 128
  let x := x >>> b7
  let b6 : Nat := if x >>> 64 = 0 then 0 else 64
  let x := x >>> b6
  let b5 : Nat := if x >>> 32 = 0 then 0 else 32
  let x := x >>> b5
  let b4 : Nat := if x >>> 16 = 0 then 0 else 16
  let x := x >>> b4
  let b3 : Nat := if x >>> 8 = 0 then 0 else 8
  let x := x >>> b3
  let b2 : Nat := if x >>> 4 = 0 then 0 else 4
  let x := x >>> b2
  let b1 : Nat := if x >>> 2 = 0 then 0 else 2
  let x := x >>> b1
  let b0 : Nat := if x >>> 1 = 0 then 0 else 1
  b9 + b8 + b7 + b6 + b5 + b4 + b3 + b2 + b1 + b0

private def unitPropagate (database : Nat → Clause) (known : Clause) : List Nat → Bool
  | [] => false
  | i :: rest =>
    let (p, n) := remaining (database i) known
    if p = 0 ∧ n = 0 then true
    else if n = 0 ∧ p = point (fastLog2 p) then
      unitPropagate database (known.1 ||| p, known.2) rest
    else if p = 0 ∧ n = point (fastLog2 n) then
      unitPropagate database (known.1, known.2 ||| n) rest
    else false

private theorem unitPropagate_sound {database : Nat → Clause} {val : Nat → Bool}
    {known : Clause} {hints : List Nat} (hk : Extends val known)
    (hh : ∀ i ∈ hints, Holds val (database i))
    (checked : unitPropagate database known hints = true) : False := by
  induction hints generalizing known with
  | nil => simp [unitPropagate] at checked
  | cons i rest ih =>
    have hr := remaining_sound (hh i (by simp)) hk
    simp only [unitPropagate] at checked
    generalize hpn : remaining (database i) known = pair at hr checked
    rcases pair with ⟨p, n⟩
    split at checked
    · rename_i h0
      change p = 0 ∧ n = 0 at h0
      exact not_holds_empty val (by simpa [h0.1, h0.2] using hr)
    · split at checked
      · rename_i hp
        change n = 0 ∧ p = point (fastLog2 p) at hp
        have hr' : Holds val (point (fastLog2 p), 0) := by
          rw [← hp.1, ← hp.2]
          exact hr
        have hu : val (fastLog2 p) = true := positive_unit hr'
        have hk' := extend_pos hk hu
        rw [← hp.2] at hk'
        exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
      · split at checked
        · rename_i hn
          change p = 0 ∧ n = point (fastLog2 n) at hn
          have hr' : Holds val (0, point (fastLog2 n)) := by
            rw [← hn.1, ← hn.2]
            exact hr
          have hu : val (fastLog2 n) = false := negative_unit hr'
          have hk' := extend_neg hk hu
          rw [← hn.2] at hk'
          exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
        · contradiction

private theorem rup_sound {database : Nat → Clause} {clause : Clause} {hints : List Nat}
    {val : Nat → Bool} (hh : ∀ i ∈ hints, Holds val (database i))
    (checked : unitPropagate database (clause.2, clause.1) hints = true) : Holds val clause := by
  by_contra h
  apply unitPropagate_sound (val := val) (known := (clause.2, clause.1)) ?_ hh checked
  constructor
  · intro i hi
    cases he : val i
    · exact (h ⟨i, Or.inr ⟨hi, he⟩⟩).elim
    · rfl
  · intro i hi
    cases he : val i
    · rfl
    · exact (h ⟨i, Or.inl ⟨hi, he⟩⟩).elim

private def addLiteral (i : Nat) (b : Bool) (clause : Clause) : Clause :=
  if b then (point i ||| clause.1, clause.2) else (clause.1, point i ||| clause.2)

private theorem holds_add (val : Nat → Bool) (i : Nat) (b : Bool) (clause : Clause) :
    Holds val (addLiteral i b clause) ↔ val i = b ∨ Holds val clause := by
  cases b
  · simp only [addLiteral, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨j, hp | ⟨hn, hv⟩⟩
      · exact Or.inr ⟨j, Or.inl hp⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hn
        exact hn.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inr ⟨hm, hv⟩⟩)
    · rintro (hf | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inr ⟨by simp [Nat.testBit_or], hf⟩⟩
      · exact ⟨j, Or.inl hp⟩
      · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hn.1], hn.2⟩⟩
  · simp only [addLiteral, ↓reduceIte]
    constructor
    · rintro ⟨j, ⟨hp, hv⟩ | hn⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hp
        exact hp.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inl ⟨hm, hv⟩⟩)
      · exact Or.inr ⟨j, Or.inr hn⟩
    · rintro (ht | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inl ⟨by simp [Nat.testBit_or], ht⟩⟩
      · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hp.1], hp.2⟩⟩
      · exact ⟨j, Or.inr hn⟩

private def ofLiterals : List (Nat × Bool) → Clause
  | [] => (0, 0)
  | (i, b) :: rest => addLiteral i b (ofLiterals rest)

private theorem holds_ofLiterals (val : Nat → Bool) (xs : List (Nat × Bool)) :
    Holds val (ofLiterals xs) ↔ ∃ l ∈ xs, val l.1 = l.2 := by
  induction xs with
  | nil => simp [ofLiterals, not_holds_empty]
  | cons l ls ih => rcases l with ⟨i, b⟩; simp [ofLiterals, holds_add, ih]

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : Coloring) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (h a b c = h a b d ∧ h a b d = h a c d) ∨
  (h a b c = h a b d ∧ h a c d = h b c d) ∨
  (h a b d = h a c d ∧ h a c d = h b c d)

private def CupCap (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private def Anchors (h : Coloring) : Prop :=
  h 6 7 8 = false ∧ h 7 8 9 = false ∧ h 5 6 7 = false ∧
    h 8 9 10 = true ∧ h 4 5 6 = true ∧ h 9 10 11 = true

private def atom (a b c : Fin 16) : Nat :=
  c.val * (c.val - 1) * (c.val - 2) / 6 + b.val * (b.val - 1) / 2 + a.val

private theorem tri_succ16 :
    ∀ k : Fin 16, (k.val + 1) * k.val / 2 = k.val * (k.val - 1) / 2 + k.val := by decide

private theorem tet_succ16 :
    ∀ k : Fin 16, (k.val + 1) * k.val * (k.val - 1) / 6 =
      k.val * (k.val - 1) * (k.val - 2) / 6 + k.val * (k.val - 1) / 2 := by decide

private theorem tri_mono16 :
    ∀ x y : Fin 16, x ≤ y → x.val * (x.val - 1) / 2 ≤ y.val * (y.val - 1) / 2 := by decide

private theorem tet_mono16 :
    ∀ x y : Fin 16, x ≤ y →
      x.val * (x.val - 1) * (x.val - 2) / 6 ≤ y.val * (y.val - 1) * (y.val - 2) / 6 := by decide

private theorem tri_pair_lt {a b c : Fin 16} (hab : a < b) (hbc : b < c) :
    b.val * (b.val - 1) / 2 + a.val < c.val * (c.val - 1) / 2 := by
  have hb1 : b.val + 1 < 16 := by have := c.isLt; have : b.val < c.val := hbc; omega
  have hle : (⟨b.val + 1, hb1⟩ : Fin 16) ≤ c := show b.val + 1 ≤ c.val from hbc
  have hm : (b.val + 1) * ((b.val + 1) - 1) / 2 ≤ c.val * (c.val - 1) / 2 :=
    tri_mono16 ⟨b.val + 1, hb1⟩ c hle
  rw [Nat.add_sub_cancel] at hm
  have hs := tri_succ16 b
  have ha : a.val < b.val := hab
  omega

private theorem atom_lt_tet_of_lt {a b c c' : Fin 16} (hab : a < b) (hbc : b < c) (hcc' : c < c') :
    atom a b c < c'.val * (c'.val - 1) * (c'.val - 2) / 6 := by
  have hc1 : c.val + 1 < 16 := by have := c'.isLt; have : c.val < c'.val := hcc'; omega
  have hle : (⟨c.val + 1, hc1⟩ : Fin 16) ≤ c' := show c.val + 1 ≤ c'.val from hcc'
  have hm : (c.val + 1) * ((c.val + 1) - 1) * ((c.val + 1) - 2) / 6 ≤
      c'.val * (c'.val - 1) * (c'.val - 2) / 6 :=
    tet_mono16 ⟨c.val + 1, hc1⟩ c' hle
  have hsub2 : (c.val + 1) - 2 = c.val - 1 := by omega
  rw [Nat.add_sub_cancel, hsub2] at hm
  have hs := tet_succ16 c
  have ht := tri_pair_lt hab hbc
  unfold atom
  omega

private theorem atom_inj {a1 b1 c1 a2 b2 c2 : Fin 16}
    (h1a : a1 < b1) (h1b : b1 < c1) (h2a : a2 < b2) (h2b : b2 < c2)
    (heq : atom a1 b1 c1 = atom a2 b2 c2) : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have hc : c1 = c2 := by
    rcases lt_trichotomy c1 c2 with hlt | he | hgt
    · have h1 := atom_lt_tet_of_lt h1a h1b hlt
      unfold atom at h1 heq
      omega
    · exact he
    · have h2 := atom_lt_tet_of_lt h2a h2b hgt
      unfold atom at h2 heq
      omega
  subst hc
  have hba : b1.val * (b1.val - 1) / 2 + a1.val = b2.val * (b2.val - 1) / 2 + a2.val := by
    unfold atom at heq
    omega
  have hb : b1 = b2 := by
    rcases lt_trichotomy b1 b2 with hlt | he | hgt
    · have h1 := tri_pair_lt h1a hlt
      omega
    · exact he
    · have h2 := tri_pair_lt h2a hgt
      omega
  subst hb
  have ha : a1 = a2 := Fin.ext (by omega)
  exact ⟨ha, rfl, rfl⟩

open scoped Classical in
private noncomputable def value (h : Coloring) (i : Nat) : Bool :=
  if hex : ∃ t : Fin 16 × Fin 16 × Fin 16,
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ atom t.1 t.2.1 t.2.2 = i then
    h (Classical.choose hex).1 (Classical.choose hex).2.1 (Classical.choose hex).2.2
  else false

private theorem value_atom (h : Coloring) {a b c : Fin 16} (hab : a < b) (hbc : b < c) :
    value h (atom a b c) = h a b c := by
  have hex : ∃ t : Fin 16 × Fin 16 × Fin 16,
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ atom t.1 t.2.1 t.2.2 = atom a b c :=
    ⟨(a, b, c), hab, hbc, rfl⟩
  unfold value
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  obtain ⟨ha, hb, hc⟩ := atom_inj hspec.1 hspec.2.1 hab hbc hspec.2.2
  rw [ha, hb, hc]

private def lit (a b c : Fin 16) (bval : Bool) : Nat × Bool := (atom a b c, bval)

private theorem block_if (val : Nat → Bool) (test : Prop) [Decidable test]
    (xs : List (Nat × Bool)) (hs : test → ∃ l ∈ xs, val l.1 = l.2) :
    Holds val (ofLiterals (if test then xs else [(0, true), (0, false)])) := by
  rw [holds_ofLiterals]
  split
  · exact hs ‹test›
  · cases hv : val 0
    · exact ⟨(0,false), by simp, hv⟩
    · exact ⟨(0,true), by simp, hv⟩

private def packetVariables (a b c d : Fin 16) (skip : Fin 4) : Nat × Nat × Nat :=
  (![(atom a b d, atom a c d, atom b c d), (atom a b c, atom a c d, atom b c d),
    (atom a b c, atom a b d, atom b c d), (atom a b c, atom a b d, atom a c d)] : Fin 4 → Nat × Nat × Nat) skip

private def packetLits (a b c d : Fin 16) (skip : Fin 4) (flip : Bool) : List (Nat × Bool) :=
  let (i, j, k) := packetVariables a b c d skip
  [(i, !flip), (j, flip), (k, !flip)]

private lemma packet_clause_sound (h : Coloring) (a b c d : Fin 16)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (skip : Fin 4) (flip : Bool)
    (p : (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) :
    ∃ l ∈ packetLits a b c d skip flip, value h l.1 = l.2 := by
  have hac : a < c := lt_trans hab hbc
  have hbd : b < d := lt_trans hbc hcd
  have v1 : value h (atom a b c) = h a b c := value_atom h hab hbc
  have v2 : value h (atom a b d) = h a b d := value_atom h hab hbd
  have v3 : value h (atom a c d) = h a c d := value_atom h hac hcd
  have v4 : value h (atom b c d) = h b c d := value_atom h hbc hcd
  fin_cases skip <;> cases flip <;>
    simp [packetLits, packetVariables, v1, v2, v3, v4] <;>
      cases e1 : h a b c <;> cases e2 : h a b d <;> cases e3 : h a c d <;>
      cases e4 : h b c d <;> simp_all

private def guard (p : Prop) [Decidable p] (xs : List (Nat × Bool)) : List (Nat × Bool) :=
  if p then xs else [(0, true), (0, false)]

private def slot (w j : Nat) : Fin 16 := Fin.ofNat 16 (w >>> (5 + 4*j))

private def premise (w : Nat) : List (Nat × Bool) :=
  let a := slot w 0
  let b := slot w 1
  let c := slot w 2
  let d := slot w 3
  let e := slot w 4
  let f := slot w 5
  match w % 32 with
  | 0 => [lit 6 7 8 false]
  | 1 => [lit 7 8 9 false]
  | 2 => [lit 5 6 7 false]
  | 3 => [lit 8 9 10 true]
  | 4 => [lit 4 5 6 true]
  | 17 => [lit 9 10 11 true]
  | 13 => guard (a < b ∧ b < c ∧ c < d ∧ d < e)
      [lit a b c false, lit b c d false, lit c d e false]
  | 14 => guard (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f)
      [lit a b c true, lit b c d true, lit c d e true, lit d e f true]
  | 15 => guard (a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b)
      [lit a c d false, lit c d b false, lit a e f true, lit e f b true]
  | 16 => guard (a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b)
      [lit a c b false, lit a d e true, lit d e f true, lit e f b true]
  | i => guard (a < b ∧ b < c ∧ c < d)
      (packetLits a b c d (Fin.ofNat 4 ((i-5)/2)) (i % 2 == 0))

private theorem premise_sound {h : Coloring} (hp : Packet h) (ha : Anchors h)
    (hc : ¬ CupCap h) (w : Nat) : Holds (value h) (ofLiterals (premise w)) := by
  unfold premise
  split
  · simpa [holds_ofLiterals, lit, value_atom h (by decide : (6 : Fin 16) < 7) (by decide : (7 : Fin 16) < 8)] using ha.1
  · simpa [holds_ofLiterals, lit, value_atom h (by decide : (7 : Fin 16) < 8) (by decide : (8 : Fin 16) < 9)] using ha.2.1
  · simpa [holds_ofLiterals, lit, value_atom h (by decide : (5 : Fin 16) < 6) (by decide : (6 : Fin 16) < 7)] using ha.2.2.1
  · simpa [holds_ofLiterals, lit, value_atom h (by decide : (8 : Fin 16) < 9) (by decide : (9 : Fin 16) < 10)] using ha.2.2.2.1
  · simpa [holds_ofLiterals, lit, value_atom h (by decide : (4 : Fin 16) < 5) (by decide : (5 : Fin 16) < 6)] using ha.2.2.2.2.1
  · simpa [holds_ofLiterals, lit, value_atom h (by decide : (9 : Fin 16) < 10) (by decide : (10 : Fin 16) < 11)] using ha.2.2.2.2.2
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom h hab hbc, value_atom h hbc hcd, value_atom h hcd hde]
    by_contra! hn
    exact hc (Or.inl ⟨_, _, _, _, _, hab, hbc, hcd, hde, by simpa using hn.1,
      by simpa using hn.2.1, by simpa using hn.2.2⟩)
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde, hef⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom h hab hbc, value_atom h hbc hcd, value_atom h hcd hde, value_atom h hde hef]
    by_contra! hn
    exact hc (Or.inr (Or.inl ⟨_, _, _, _, _, _, hab, hbc, hcd, hde, hef,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩))
  · apply block_if
    rintro ⟨hac, hcd, hdb, hae, hef, hfb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom h hac hcd, value_atom h hcd hdb, value_atom h hae hef, value_atom h hef hfb]
    by_contra! hn
    exact hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hac, hcd, hdb, hae, hef, hfb,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩)))
  · apply block_if
    rintro ⟨hac, hcb, had, hde, hef, hfb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom h hac hcb, value_atom h had hde, value_atom h hde hef, value_atom h hef hfb]
    by_contra! hn
    exact hc (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, hac, hcb, had, hde, hef, hfb,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩)))
  · apply block_if
    rintro ⟨hab, hbc, hcd⟩
    exact packet_clause_sound h _ _ _ _ hab hbc hcd _ _ (hp _ _ _ _ hab hbc hcd)

private def premiseCount : Nat := 2757
private def finalIndex : Nat := 4665
private def premiseWords : Array Nat := #[
  0x864290008642500192a0900152a0900152609000e860a000c860a00152409000c840a000a8409000864090012a209000ca20a00128209000a82090014620900126209000c620a000a62090008620b0008620a000a4209000a4207000842090006420a00064209000000110000000400000003000000020000000100000000,
  0x152829000ca82a001526290012e6290012c62a0010c629000ec62a0014a6270010a62a000ca62a000a8625001b24290015242900152427001304290012e4290012c42a0010c42b000ec42a0012a4290012a4270010a42a000ca42a00128429000e842a000c842a000a8429000a84250012642900126427000a6429000a6427,
  0x12e6490010e6460016c6480014c6470012c64a0010c64b000ec64c000ec64a000ec6460014a6470012a64c0012a64b0012a6470010a64a000ea64c000ca64a0016864800148647001286490012864700108646000e8648000c8646000c8645000a8649000a8645001b522900170e2a0016ec2a00192a2900152a29001b2829,
  0x170e4600170c4800130c490018ec480016ec4a0016ec48001daa47001d8a47001d4a47001b2a4700192a4900192a4700172a4700152a4900152a470012ca45001528490016e8480012e8490010e8460018c8470014c8470012c84c0010c849000ec84c000ec8460012a847000ca84a0015264900152647001306490016e648,
  0x1d4a67001b4a6700194a69001d2a67001b2a69001b2a6700152a6900152a6700130a690016ea680010ea690016ca680019286700152867001508650018e8680010e86b0010e8680014c86b0012c86c0010c869000ec86c000ec8660014a86b0014a8670012a8670010a867000ca86a00172e4a00190e4800170e4a00170e48,
  0x1aea880018ea880016ea880018ca880016ca880012ca8c001b966a001b9469001b7469001fd267001fb267001d5269001d5267001b52690019526b00195267001b50690019506900190e6800170e6a00170e6800170e6600152c6700152c6500130c69001aec6a0018ec6a0018ec680016ec6a0016ec68001daa67001d8a67,
  0x1b968a001b52890019528900175288001b5087001b6e86001b2e8a00172e8a00190e8800170e8a00170e8800152c85001b0c8800190c8800170c8a00170c8800130c89001aec8a0018ec8a0018ec880016ec8a0016ec88001daa87001d8a87001d4a87001d2a87001b2a8700192a8900192a8700152a8900152a8700130a89,
  0x1f52a7001d52a9001d52a7001b52a9001b52a5001952a9001952a7001952a6001752a8001db0a8001d90a8001b90a6001d70a8001b70a8001970a8001b50a9001b50a7001950ab001950a7001750aa00196ea7001b2ea7001b2ca700152cab00190cab00150ca70018ecab0016eca90012eca90012eca70010eca90010eca7,
  0x1752c8001970c5001b6ecc001b6eca00196ecc00196eca00152ec7001b0ecb00190ecb00170ecb00170ec900130ec900130ec7001fd8a7001db8a9001fd4a7001db4ab001db4a7001b94a9001b94a6001b94a5001d74a9001b74a9001974a9001fd2a7001fb2a5001db2a7001f92a7001d92a7001b92a9001b92a7001f52a9,
  0x1b53080019530800175308001b96ec001b96ea001b96e5001d94e8001b94e6001db0e8001d90e8001b90ea001b90e6001d70e8001b70ec001b70e8001970ec001970ea001970e8001950ea001750ea001750e6001730e6001b96ca001b94c9001b74c9001974c9001b92c9001d52c7001b52c9001b52c7001952cb001952c7,
  0x1fdb87001fd968001db96c001db966001fdb45001fd947001fb947001db947001fd747001db747001f9745001d9747001b9747001b9729001fd527001db52b001db527001f9529001f9525001d952b001b952b001b9529001db706001f9708001b970b001d9506001b950b001b950600197505001db308001b9306001b7306,
  0x190620d0170620d018e620d016e620d010e620d00ec620d00ca620d0168620d0108620d00e8620d00c8620d0190420d0170420d018e420d016e420d010e420d018c420d016c420d00ec420d00ca420d0188420d0168420d0108420d00e8420d00c8420d0186420d0166420d0106420d00e6420d00c6420d0086420d001fdb88,
  0xca860d0170e40d016ec40d0190840d0170840d018e840d016e840d010e840d00ec840d00ca840d0190640d0170640d018e640d016e640d010e640d00ec640d00ca640d0168640d0108640d00e8640d00c8640d0170e20d01aec20d018ec20d016ec20d0190820d0170820d018e820d016e820d010e820d00ec820d00ca820d,
  0x18c842d016c842d00ec842d00ca842d0190642d0170642d018e642d016e642d010e642d018c642d016c642d00ec642d00ca642d0188642d0168642d0128642d0108642d00e8642d00c8642d01970e0d01750e0d0196ec0d0170e80d016ec80d0170e60d016ec60d0190860d0170860d018e860d016e860d010e860d00ec860d,
  0x197242d0175242d01b7042d0197042d01b6e42d0196e42d01b0e42d0190e42d0170e42d0174c42d0172c42d01b0c42d0190c42d0170c42d01aec42d018ec42d016ec42d0174a42d016ea42d01aca42d018ca42d016ca42d01b6842d0196842d0174842d01b0842d0190842d0170842d01ae842d018e842d016e842d010e842d,
  0x197282d0175282d01b7082d0197082d0190e82d0170e82d0174c82d018ec82d016ec82d01b7262d0197262d0175262d01b7062d0197062d0175062d0172e62d0190e62d0170e62d01b0c62d0190c62d0170c62d018ec62d016ec62d016ea62d0190862d0170862d018e862d016e862d010e862d00ec862d00ca862d01b7242d,
  0x1b6864d0196864d0174864d01b0864d0190864d0170864d01ae864d018e864d016e864d010e864d018c864d016c864d00ec864d00ca864d01d96e2d01b96e2d01752e2d01db0e2d01b90e2d01d70e2d01b70e2d01970e2d01750e2d01b96c2d01b70c2d01750c2d01daec2d01d6ec2d01b6ec2d0196ec2d0174ec2d01b7282d,
  0x16ea84d01aca84d01b9264d01b7264d0197264d0175264d01b7064d0197064d0175064d01b6e64d0196e64d0172e64d01d0e64d01b0e64d0190e64d0170e64d01b8c64d0174c64d0172c64d01b0c64d0190c64d0170c64d01aec64d018ec64d016ec64d0174a64d01aea64d018ea64d016ea64d01aca64d018ca64d016ca64d,
  0x175084d01dae84d01d8e84d01b8e84d01b6e84d0196e84d0174e84d01d0e84d0190e84d0170e84d01d6c84d01b6c84d0196c84d0174c84d01b2c84d0172c84d01b0c84d0190c84d0170c84d01aec84d018ec84d016ec84d01daa84d01d8a84d01b8a84d01d6a84d01b6a84d0196a84d0174a84d0170a84d01aea84d018ea84d,
  0x1752c4d01db0c4d01d90c4d01b90c4d01b70c4d01970c4d01750c4d01daec4d01b8ec4d01d6ec4d01b6ec4d0196ec4d0174ec4d01752a4d01970a4d01750a4d01daea4d01d8ea4d01b8ea4d01b6ea4d0196ea4d0174ea4d01db684d01b9684d01b7284d0197284d0175284d01db084d01d9084d01b9084d01b7084d0197084d,
  0x18ec86d016ec86d01daa86d01d8a86d01b8a86d01d6a86d01b6a86d0196a86d0174a86d0190a86d0170a86d01aea86d018ea86d016ea86d018ca86d016ca86d0175304d01db6e4d01d96e4d01b96e4d01b72e4d01972e4d01752e4d01db0e4d01b90e4d01d70e4d01b70e4d01970e4d01750e4d01db6c4d01b72c4d01972c4d,
  0x1b9686d01b7286d0197286d0175286d01db086d01d9086d01b9086d01b7086d0197086d0175086d01dae86d01d8e86d01b8e86d01b6e86d0196e86d0174e86d01d0e86d01b0e86d0190e86d0170e86d01b8c86d01d6c86d01b6c86d0196c86d0174c86d0192c86d0172c86d01b0c86d0190c86d0170c86d01cec86d01aec86d,
  0x1fd6c6d01fb6c6d01db6c6d01f96c6d01d96c6d01b96c6d01972c6d01752c6d01db0c6d01d90c6d01b90c6d01b70c6d01970c6d01750c6d01daec6d01d8ec6d01b8ec6d01d6ec6d01b6ec6d0196ec6d0174ec6d01752a6d01b70a6d01970a6d01750a6d01daea6d01d8ea6d01b8ea6d01b6ea6d0196ea6d0174ea6d01db686d,
  0x174ca8d01fdb86d01fdb66d01fd966d01fb966d01db966d01fdb06d01fd906d01db706d01b9706d0175306d01fdae6d01db8e6d01fd6e6d01fb6e6d01db6e6d01f96e6d01d96e6d01b96e6d01b72e6d01972e6d01752e6d01db0e6d01f90e6d01d90e6d01b90e6d01d70e6d01b70e6d01970e6d01750e6d01fdac6d01fd8c6d,
  0x1db6c8d01f96c8d01d96c8d01b96c8d01b72c8d01972c8d01752c8d01db0c8d01d90c8d01b90c8d01b70c8d01970c8d01750c8d01daec8d01d8ec8d01b8ec8d01d6ec8d01b6ec8d0196ec8d0174ec8d01752a8d01db0a8d01b90a8d01b70a8d01970a8d01750a8d01daea8d01d8ea8d01b8ea8d01b6ea8d0196ea8d0174ea8d,
  0x1fdb4ad01fdb88d01fdb68d01fd968d01fb968d01db968d01fd908d01db908d01db708d01b9708d0175308d01fd6e8d01fb6e8d01db6e8d01f96e8d01d96e8d01b96e8d01b72e8d01972e8d01752e8d01db0e8d01f90e8d01d90e8d01b90e8d01d70e8d01b70e8d01970e8d01750e8d01fdac8d01fd8c8d01fd6c8d01fb6c8d,
  0x1fd90ed01fb90ed01db90ed01fd70ed01fb70ed01db70ed01f970ed01d970ed01b970ed01fd50ed01db50ed01f950ed01d950ed01b950ed01fdb8cd01fdb6cd01fd96cd01fb96cd01db96cd01db94cd01fdaecd01fd8ecd01fb8ecd01db8ecd01fd6ecd01fb6ecd01db6ecd01f96ecd01d96ecd01b96ecd01fdb6ad01db96ad,
  0x1db970d01fdb50d01fd950d01fb950d01db950d01fdb30d01fd930d01fb930d01db930d01db730d01f9730d01d9730d01b9730d01fd530d01fb530d01db530d01d9530d01b9530d01f7530d01d7530d01b7530d0197530d01fdb8ed01fdb6ed01fd96ed01fb96ed01db96ed01fdb4ed01fd94ed01fb94ed01db94ed01fdb0ed,
  0x1f86420e1d86420e1b86420e1f46420e1d46420e1b46420e1946420e1f26420e1d26420e1b26420e1926420e1526420e1306420e12e6420e1ea6420e1ca6420e1aa6420e18a6420e14a6420e12a6420e1e86420e1c86420e1a86420e1886420e1486420e1286420e0a86420e01fdb96d01fdb90d01fdb70d01fd970d01fb970d,
  0x194a420e1f2a420e1d2a420e1b2a420e192a420e152a420e130a420e1fc8420e1fa8420e1da8420e1f88420e1d88420e1b88420e1f48420e1d48420e1b48420e1948420e1f28420e1d28420e1b28420e1928420e1528420e1308420e1ea8420e1ca8420e1aa8420e18a8420e14a8420e12a8420e1fc6420e1fa6420e1da6420e,
  0x152a620e130a620e1528620e1308620e14a8620e12a8620e1fda420e1fd8420e1fd4420e1db4420e1fd2420e1fb2420e1db2420e1f92420e1d92420e1b92420e1f52420e1d52420e1b52420e1952420e130e420e1b4c420e130c420e1fca420e1faa420e1daa420e1f8a420e1d8a420e1b8a420e1f4a420e1d4a420e1b4a420e,
  0x1b52a20e1952a20e1fda820e1fd8820e1db8820e1fd4820e1f52820e1d52820e1b52820e1952820e1fca820e1b2a820e192a820e152a820e1fda620e1fd8620e1db8620e1fd4620e1db4620e1db2620e1f52620e1d52620e1b52620e1952620e130c620e1fca620e1d8a620e1d4a620e1b4a620e194a620e1b2a620e192a620e,
  0x1d92640e1b92640e1d52640e130e640e194c640e1faa640e1d8a640e194a640e1d2a640e152a640e1fa8640e1d48640e1b48640e12a8640e1fdb820e1fdb420e1db9420e1d97420e1fdb220e1fd9220e1db9220e1fd5220e1db5220e1b95220e1fdaa20e1fd8a20e1db8a20e1fd4a20e1db4a20e1d94a20e1f52a20e1d52a20e,
  0x1b52a80e1952a80e1fdb860e1fdb460e1db9460e1fdaa60e1db8a60e1fd4a60e1db2a60e1f52a60e1d52a60e1b52a60e1952a60e152a860e1fdb840e1fdb440e1db9440e1fdb240e1db5240e1b95240e1fdaa40e1fd8a40e1db8a40e1db2a40e1f52a40e1d52a40e1b52a40e1952a40e1fca840e194a840e152a840e1fd4640e,
  0x1fdb740e1fd9740e1db9740e1fdb920e1fdb520e1db9520e1fdb8a0e1fdb4a0e1fd94a0e1db94a0e1db74a0e1f974a0e1fdb2a0e1fd92a0e1fb92a0e1db92a0e1fd52a0e1fb52a0e1db52a0e1f952a0e1d952a0e1b952a0e130eca0e1fdb880e1fdb480e1db9480e1fdaa80e1fd8a80e1db2a80e1b92a80e1f52a80e1d52a80e,
  0x1daa642e1f8a642e1b8a642e1f4a642e1d4a642e1b4a642e1f2a642e1d2a642e1b2a642e192a642e152a642e130a642e1fc8642e1da8642e1f88642e1d88642e1b88642e1f48642e1948642e1f28642e1d28642e1b28642e1928642e1528642e1308642e1ea8642e1ca8642e1aa8642e18a8642e14a8642e12a8642e1fdb940e,
  0x1952a42e1d50a42e1950a42e130ea42e1fd8842e1fd4842e1fd2842e130e842e1b4c842e194c842e130c842e1d4a842e1b4a842e1f2a842e1d2a842e1b2a842e192a842e152a842e130a842e1fda642e1fd2642e1fb2642e1db2642e1f92642e1b52642e1952642e130e642e1d4c642e1b4c642e192c642e130c642e1fca642e,
  0x1f52a62e1d52a62e1b52a62e1952a62e1b50a62e1950a62e130ea62e1d52862e130e862e1b4a862e194a862e152a862e130a862e1fdb842e1fdb442e1db9442e1fdb242e1fb9242e1b95242e1b52c42e1952c42e130ec42e1fdaa42e1fd8a42e1db8a42e1fd4a42e1db2a42e1f92a42e1b92a42e1f52a42e1d52a42e1b52a42e,
  0x1fd52a2e1fb52a2e1db52a2e1f952a2e1d952a2e1b952a2e130eca2e1fdb482e1db9482e1b52c82e130ec82e1fdaa82e1fd8a82e1db2a82e1f52a82e1d52a82e1b52a82e1952a82e1b50a82e1fdb862e1fdb462e1db9462e1db5262e1b52c62e1952c62e1b50c62e130ec62e1fdaa62e1fd8a62e1db4a62e1f94a62e1db2a62e,
  0x1b90a64e130ea64e1fb2864e1db2864e1b92864e130e864e130c864e1daa864e1f4a864e1d4a864e1f2a864e1d2a864e1b2a864e192a864e152a864e130a864e1fdb942e1fdb742e1db9742e1fdb922e1fdb522e1db9522e1fdb8a2e1fdb4a2e1fd94a2e1db94a2e1db74a2e1b974a2e1fdb2a2e1fd92a2e1fb92a2e1db92a2e,
  0x1f52a84e1d52a84e1b52a84e1952a84e1970a84e1b50a84e1950a84e130ea84e1fdb464e1db9464e1d95264e1db2c64e1d92c64e1b52c64e1952c64e1b50c64e1950c64e130ec64e1fdaa64e1fd8a64e1db8a64e1db4a64e1fd2a64e1fb2a64e1db2a64e1f92a64e1d92a64e1b92a64e1f52a64e1d52a64e1b52a64e1952a64e,
  0x1fdb4a4e1fd94a4e1db94a4e1db74a4e1b974a4e1fdb2a4e1fd92a4e1fb92a4e1db92a4e1fd52a4e1fb52a4e1db52a4e1f952a4e1d952a4e1b952a4e130eca4e1fdb484e1fb9484e1fdb284e1db5284e1b95284e1d52c84e1b52c84e1952c84e1970c84e1b50c84e1950c84e130ec84e1fdaa84e1fd8a84e1db4a84e1b94a84e,
  0x1fb52a6e1db52a6e1f952a6e1d952a6e1b952a6e130eca6e1fdb486e1db9486e1d52c86e1b52c86e1952c86e1d50c86e1b50c86e1950c86e130ec86e1fdaa86e1db8a86e1fb4a86e1db2a86e1f52a86e1d52a86e1b52a86e1952a86e130ea86e1fdb944e1fdb744e1fd9744e1db9744e1fdb924e1fdb524e1db9524e1fdb8a4e,
  0x1db9748e1fdb8a8e1fdb4a8e1fd94a8e1db94a8e1db74a8e1b974a8e1fdb2a8e1fd92a8e1fb92a8e1db92a8e1fd52a8e1fb52a8e1db52a8e1f952a8e1d952a8e1b952a8e1fdb946e1fdb746e1db9746e1db9526e1fdb8a6e1fdb4a6e1fd94a6e1db94a6e1db74a6e1b974a6e1fdb2a6e1fd92a6e1fb92a6e1db92a6e1fd52a6e,
  0x1db50cae1f950cae1b950cae1fdaecae1db8ecae1db6ecae1d96ecae1b96ecae1db2ecae1b92ecae1b72ecae1972ecae1f52ecae1d52ecae1b52ecae1952ecae1db0ecae1d90ecae1b90ecae1d70ecae1b70ecae1970ecae1d50ecae1b50ecae1950ecae1f30ecae1d30ecae1b30ecae1930ecae1730ecae1fdb948e1fdb748e,
  0x1fdb92ae1fdb52ae1fd952ae1fb952ae1db952ae1fdb8cae1fdb6cae1fd96cae1db96cae1fdb4cae1fd94cae1db94cae1db74cae1b974cae1fdb2cae1fd92cae1fb92cae1db92cae1db72cae1d972cae1b972cae1fd52cae1fb52cae1db52cae1f952cae1d952cae1b952cae1fdb0cae1db90cae1db70cae1d970cae1b970cae,
  0x4286e0f062c4e0f06284e0f08264e0f064c2e0f06482e0f08462e0f08642e0f064a8c0f062a8c0f042a8c0f084a6c0f082a6c0f042a6c0f04286c0f086a4c0f082a4c0f062a4c0f06284c0f08264c0f086a2c0f084a2c0f064a2c0f06482c0f08462c0f08642c0f1fdb974e1fdb952e1fdb94ae1fdb74ae1fd974ae1db974ae,
  0x628520f0e86520f0e26520f0826520f10ea320f0e8a320f0e6a320f0e4a320f0e68320f0e48320f0648320f0e86320f0e46320f0846320f0e84320f0e64320f0864320f064a900f084a700f042a700f0428700f086a500f0628500f0c26500f0826500f0648300f0846300f0c84300f0c64300f0864300f042c8e0f042c6e0f,
  0x108a522f0e8a522f106a522f0e6a522f10e8522f0e68522f10e6522f0e86522f0c4a902f0e4a702f0c4a702f0c48702f0eca502f0e8a502f0c8a502f0e6a502f0c6a502f0ec8502f0e68502f0c86502f064c8e2f084c6e2f086c4e2f064a8c2f084a6c2f086a4c2f0e48720f0e28720f0428720f0e2a520f0e68520f0e28520f,
  0x108a724f0e8a724f0c8a724f10e8724f0eca904f0e6a904f0eca704f0e8a704f0ec8704f0852d62f0e52962f0e54762f0e52762f0e72562f106c922f0e4c922f0e4a922f10ec722f0e8c722f104c722f0e4c722f10ea722f104a722f0e4a722f0c4a722f0e48722f10ec522f108c522f0e8c522f106c522f0e6c522f10ea522f,
  0xe94d64f10f2d64f1092d64f1072d64f0872d64f12d4b64f10d4b64f1294b64f1094b64f0c94b64f10f4964f10d4964f12b4964f0e74964f10f4764f12d4764f10d4764f0e94764f12ea944f12ea744f12ca744f0c8a744f10ec924f106c924f0e6c924f10ea924f106a924f0e6a924f10ec724f108c724f0e8c724f10ea724f,
  0x16d0b84f1690b84f1670b84f166eb84f10d6984f1714984f16f4984f10f4984f10d4984f0ed4984f0eb4984f16ec984f172a984f16ca984f10d6784f1734784f1714784f16f4784f10f4784f10d4784f0ed4784f1712784f172a784f152a784f1095364f0e95364f0c95364f0a95364f1075364f0875364f10f4d64f1094d64f,
  0xed47a4f17127a4f14ca7a4f0e97384f0a97384f1077384f0eb5384f1695384f0e95384f1675384f0e77184f1695184f1675184f1672f84f1670f84f1694d84f1094d84f1674d84f16f2d84f1692d84f1672d84f1690d84f1670d84f166ed84f1096b84f10d4b84f0ed4b84f1694b84f1094b84f0e94b84f1674b84f1672b84f,
  0x18d0ba4f16d0ba4f1890ba4f1690ba4f1870ba4f1670ba4f188eba4f186eba4f10d89a4f0eb89a4f10d69a4f17349a4f17149a4f16f49a4f10f49a4f10d49a4f0ed49a4f18f29a4f18d09a4f14b09a4f18ec9a4f18ca9a4f14ca9a4f15387a4f10d87a4f0eb87a4f10d67a4f17347a4f17147a4f16f47a4f10f47a4f10d47a4f,
  0x16753a4f0e771a4f16951a4f16751a4f1892fa4f1872fa4f1672fa4f10f8da4f1098da4f0e98da4f1694da4f1094da4f1674da4f18f2da4f1892da4f1692da4f1872da4f1672da4f1890da4f1690da4f1870da4f1670da4f10d8ba4f0ed8ba4f1098ba4f0e98ba4f1096ba4f10d4ba4f1694ba4f1094ba4f0e94ba4f1674ba4f,
  0x152a986f16ca986f10f5366f10b5366f0eb5366f1095366f0e95366f0c95366f0a95366f10f4d66f1094d66f0e94d66f10f2d66f1092d66f12d4b66f10d4b66f1294b66f1094b66f0c94b66f10f4966f10d4966f12b4966f12ca946f10ec926f10ea926f0eca906f0e993a4f0a993a4f0e973a4f10773a4f10b53a4f16953a4f,
  0x16f5386f0eb5386f1695386f0e95386f1695186f1692f86f16f4d86f1694d86f1094d86f16f2d86f1692d86f1690d86f1096b86f10d4b86f0ed4b86f1694b86f1094b86f0e94b86f16d0b86f1690b86f168eb86f10d6986f1714986f16f4986f10f4986f16d4986f10d4986f0ed4986f12b4986f16d0986f16ec986f172a986f,
  0x1690da6f188eda6f10d8ba6f0ed8ba6f1098ba6f0e98ba6f10d6ba6f10d4ba6f0ed4ba6f1694ba6f18d0ba6f16d0ba6f1890ba6f1690ba6f18ceba6f10d89a6f0eb89a6f10d69a6f17149a6f16f49a6f10f49a6f10d49a6f0ed49a6f18f29a6f18d09a6f14b09a6f18ec9a6f172a9a6f152a9a6f18ca9a6f0e97386f0a97386f,
  0x16d0b88f0ed0b88f10b5368f0eb5368f10f4d68f10f2d68f12d4b68f10d4b68f0eb93a6f0e993a6f0a993a6f0e973a6f16f53a6f16953a6f0e953a6f16d51a6f16951a6f1892fa6f1692fa6f1538da6f10f8da6f1098da6f0e98da6f1096da6f16f4da6f1694da6f1094da6f0e94da6f18f2da6f1892da6f1692da6f1890da6f,
  0x1718da8f10f8da8f1916da8f1974da8f1714da8f18f4da8f16f4da8f10f4da8f18f2da8f16f2da8f10d8ba8f0ed8ba8f1714ba8f18f4ba8f16f4ba8f10d4ba8f0ed4ba8f1712ba8f18d0ba8f16d0ba8f16f5388f0eb5388f16d5188f1714d88f16f4d88f10f4d88f16f2d88f1714b88f16f4b88f16d4b88f10d4b88f0ed4b88f,
  0x18d71aaf0ed71aaf18f51aaf16f51aaf16d51aaf0ed738af16f538af16d538af0ed538af0ed718af16f518af16d518af0ed536af171b3c8f1b193c8f1b153c8f19153c8f18fb1c8f16fb1c8f1af91c8f1af51c8f16d95a8f16f93a8f0eb93a8f18f53a8f16f53a8f16f91a8f16d91a8f0ed71a8f18d51a8f16d51a8f1538da8f,
  0x16f95caf195b3caf191b3caf18fb3caf16fb3caf16db3caf0edb3caf1b193caf1af93caf1af53caf18fb1caf16fb1caf18db1caf16db1caf1af91caf1ad91caf16d91caf1af51caf16f95aaf16d95aaf15193aaf16f93aaf16d93aaf0ed93aaf0ed73aaf18f53aaf16f53aaf18d53aaf16d53aaf0ed53aaf16f91aaf16d91aaf,
  0x197dbecf1b7d9ecf1d7b9ecf191b5ccf171b5ccf16fb5ccf1b195ccf191b3ccf171b3ccf1b193ccf1b153ccf1af91ccf16f95acf17193acf16f93acf19153acf17153acf18f53acf16f53acf10f53acf171538cf16f538cf10f538cf10f536cf197dbeaf1b7d9eaf1d7b9eaf197b5caf18fb5caf16fb5caf16db5caf1af95caf,
  0x197d3f0f1d9b3f0f1d7b3f0f1db93f0f1d793f0f1db53f0f1d953f0f1b953f0f1d753f0f197b5d0f1b795d0f197b3d0f195b3d0f1b793d0f1b593d0f1b953d0f1b753d0f19753d0f19753b0f197dbeef1b7d9eef1d7b9eef1b9d5eef1d9b5eef1db95eef1db51eef197b5cef1b795cef197b1cef1b951cef1b751cef19751aef,
  0x642b2101042721010c2521010825210106252100862521010ec321010c8321010c632100a8632100a643210086432100864ac100862ac100842ac100642ac1006428a1008426a1008624a1008642a10197dbf4f1b7d9f4f1d7b9f4f197dbf0f1b7d9f0f1d7b9f0f1b9d5f0f1d9b5f0f1d7b5f0f1db95f0f1b9d3f0f1b7d3f0f,
  0x12c6b4100c86b41012c4b4100c84b4100c64b41012c2b4101282b4100c82b4101262b4100c62b4101242b4100c42b4100842b4100642b41012a8941012a6941012a2941006429410084274100862541012a8341012a634100a86341012a434101284341012643410086434100862b2101042b2100e42b2100c42b2100842b210,
  0x642b8100a6298100a4298100a8478100a4278100a6258100a64381012a9561012a7561012a5561012a3561012835610126356100c63561008635610124356100a435610084356100643561010a9341010a734100a87341010c534100a8534100c6534100a6534100a8334100a6334100a433410084334100643341012c8b410,
  0x10c4723010ec523010e8523010c8523010e6523010c652300864ac3012a9581012a7581012a558100a65581012a358101283581012635810124358100a43581008435810064358100a8738100a853810086538100a43381008433810064338100c86b8100c84b8100c64b8100864b8100c82b8100c62b8100c42b8100842b810,
  0x12c4b4301284b4300c84b4300c64b4300864b43012c6943012a4943012a6743012c4743012a4743012c8543012a6543010ecb23010e8b23010e6b23010c6b2301086b2300e86b23010e4b23010c4b2301084b2300e84b2300c84b2301064b2300e64b2300c64b2300864b23010ec923010c6923010c4923010ec723010e47230,
  0x1284b8300c84b8300c64b830152a983012c49830152a783012c4783012a47830152a583012a8583012c6583012a65830128658300a86583012a9563010c7563012a7563010c5563012a5563010a556300a65563010a734300a87343010a53430108534300a8534300a6534300865343012c8b43012c6b4300c86b43012e4b430,
  0x1284ba30152a9a3015249a30152a7a3015285a3015265a3012c65a301709583012a958301707583012a758301705583010c5583012a5583010a5583008655830148738301505383014a5383010a53830108538300a6538301728b8301528b83014c8b8301726b8301526b8300c86b8301724b8301524b83014c4b83012c4b830,
  0x10c6b2501086b2500e86b2500c86b25010ec925010e6925010c6925010ec725010e8725010c87250152b9a3017095a3017075a3017055a3012a55a3010a55a3012655a3014873a3015053a3010c53a3014a53a3010a53a3010853a300a653a301728ba301528ba301726ba301526ba301724ba301524ba3014c4ba3012c4ba30,
  0xc86b850152c9850152a985012a69850152c7850150c7850152a785012c8785010c9565012a9565010a9565012c7565010c7565012a7565010a7565010a9345010a73450108734500a87345012e8b45012c8b45012e6b45012c6b4501286b4500c86b45012c6945012c8745012a8745010ecb25010e8b25010c8b25010e6b250,
  0x12a87a50170b58501709585012a9585010a958501707585010c7585012a7585010a758500a875850150b38501509385014e9385016a9385014a938501507385014a7385010a7385010873850172cb850152cb850150cb8501728b8501528b8501508b85016c8b85014c8b8501726b8501526b85014c6b85012c6b8501286b850,
  0x17093a5015093a5014e93a5018a93a5014a93a5015073a5014a73a5010a73a5010873a501972ba50194cba50192cba50172cba50152cba50150cba50152aba501728ba501528ba501508ba5018c8ba5014c8ba5012c8ba501726ba501526ba5014c6ba5012c6ba501286ba50152c9a50152a9a50152c7a50190c7a50152a7a50,
  0x1b72bc501b52bc501b4cbc501b2cbc501b0cbc50150cbc501b28bc501908bc501508bc501ac8bc5018c8bc501b2c9c50152a9c501b2c7c50190c7c50150c7c5010c99a5014a99a5010c79a5012a79a50170b5a5016a95a5012a95a5010a95a5017075a5012a75a5019753a50194b3a50190b3a50170b3a50150b3a5019493a50,
  0x152cb870170cb870150cb8701728b8701528b8701508b87016c8b87014c8b87012c8b870152c9870152a987010c9567012a9567010a9567010a9347012c8b47010ecb27010e8b27010c8b27010ec9270192bbc50190bbc501b0b9c501b0b5c501b4b3c501b0b3c50150b3c501aeb3c501b093c5014e93c501aa93c5018a93c50,
  0x18a93a7016a93a7014a93a7010a93a701974ba701952ba70194cba70192cba70172cba70152cba70150cba701728ba701528ba701508ba7018c8ba7014c8ba7012c8ba70152c9a70152a9a70170b58701709587010c9587016a9587012a9587010a95870150b387014eb38701509387014e9387014a9387010a93870172cb870,
  0x1b94bc701b74bc701b92bc701b72bc701b52bc701952bc701b4cbc701b2cbc70152cbc70150cbc701b28bc701508bc701ac8bc7018c8bc701b949c70152c9c701b4a9c70152a9c70152b9a70150b9a7010a99a7019735a70170b5a7017095a7012a95a7019513a70194b3a70190b3a70150b3a7018eb3a7014eb3a7014e93a70,
  0x1b92be701d52be701b52be701952be70152cbe701db49e701daa9e701b8a9e70152a9e701975bc70150bbc701b759c701b0b9c701b975c701b935c701b0b5c701b953c701b913c701b513c7019513c701b0d3c701b4b3c701b0b3c70190b3c70150b3c701aeb3c7018eb3c7014eb3c701b093c7014e93c701aa93c7018a93c70,
  0x152aba90152b5890170b5890150b389014eb3890172cb890152cb890170cb890150cb89010ecb2901b95de701b4bde701d95be701db59e70152b9e701db95e701db75e701db35e70152b5e701db93e701db53e701db13e701d913e701b913e701d513e701b513e7019513e70150b3e701db8be701db4be701db2be701d92be70,
  0x14eb3c901b94bc901b74bc901b92bc901b72bc901b52bc901952bc901b4cbc901b2cbc90152cbc901b0cbc90190cbc90150cbc90152b9a90152b5a90170b5a9019513a90194b3a90190b3a90150b3a9018eb3a9014eb3a901974ba901972ba901952ba90194cba90192cba90172cba90152cba90190cba90170cba90150cba90,
  0x1db53e901db13e901d913e901b913e901d513e901b513e9019513e90150b3e901db8be901db4be901db2be901d92be901b92be901d52be901b52be901952be90152cbe901975bc90192bbc90190bbc901b759c901b0b9c901b975c901b0b5c901b953c901b913c901b513c9019513c901b4b3c901b0b3c90150b3c901aeb3c90,
  0x16ed5ab010ed5ab019513ab0196f3ab0196d3ab0190d3ab0170d3ab0150d3ab018ed3ab016ed3ab014ed3ab010ed3ab0170d58b016ed58b010ed58b0150d38b014ed38b010ed38b010ed56b010ed34b010ed12b01b95de901b4bde90152bde901d95be90152bbe901db59e90152b9e901db95e901db75e90152b5e901db93e90,
  0x1b513eb019513eb0150d3eb01975bcb0192dbcb0190dbcb0170dbcb016edbcb010edbcb01b759cb01b0d9cb01b975cb01b0d5cb0190d5cb01b953cb01b913cb01b513cb019513cb01b8f3cb01b6f3cb01b6d3cb0150d3cb01aed3cb018ed3cb014ed3cb0152d9ab0170d9ab016ed9ab010ed9ab0190d5ab0170d5ab018ed5ab0,
  0x1db59f301db95f301db75f301d975f301b975d301db93f101db73f101d973f101db53f101d953f101b953f101b973d101b953d101b95deb01975deb01b93deb01b6ddeb0196ddeb01b4ddeb01d95beb01d6dbeb0152dbeb01db59eb01db95eb01db75eb01db93eb01db53eb01d953eb01db13eb01d913eb01b913eb01d513eb0,
  0x1b97df501d97bf501db79f501b95df301d95bf30
]

private def learned0 : Array (Nat × Nat) := #[
  (0x1681e2, 0xe618215241c2292002800c004001),
  (0x7c21b40a802, 0x8da1634c6943c004001),
  (0x1fead23fc5141e82f, 0x17a1f6130013298e440156c22831713e800c004001),
  (0x7eab490f14510606c0a803, 0x15d23fc66c6841dd8f0c00c004),
  (0x1185c7ad457a64467835, 0x150550c9220711f4c006001),
  (0x230c277c6e3dc62d02881b804802, 0x134e27120fa3351f06392768708f427aa2498d4c94a32003288843205c555d85b41980cb1258c948f479809f161cab65313ca29b46182cb1398c4400a006002000c004001),
  (0x118614c277faf8dc7b8c5a051014802, 0x22007d816e11da3e491217a13d268c98459f3d70d4cb8a79a1200910926168292ab2c44e47a09e8588a9234627b04f81c255b0710450f28a6d1860b2c1f0006002000c004001),
  (0x44155651417803, 0x5005aa411039022a44f003000c004001),
  (0x1b631813008, 0x4737406d037055b322800c004001),
  (0x8be8d8c90a4, 0x198aae4b0e32606b800c004001),
  (0xff4c11451421b808802, 0xb922380f64022559730b8e4da14f800c004001),
  (0x8dd1320e3065ec8402f, 0x1a391407cb),
  (0xd01932181b82d014, 0x1d6d3227c910b885000c001),
  (0xe39c63744704203e82f, 0x32e96b11402f81ba9f24b1858307204546b2380003000c004001),
  (0x1fe94518e28404803, 0x9f81c619044268102a6910800a002),
  (0x5a4860c80980b40d40d018, 0x173c3d817749d181ca62317151800c004001),
  (0x1185febf571eb5d1c94505203804003, 0x2f687b4070b583c67624c72b547a0428039188441cac90e29d949f01af0daa63d3203292822aec368a1753a29c8b0e55b0710450a9a5482e2000c004001),
  (0x42944a31c1380f, 0xc1c91ca9f09f29b0926006002000c004001),
  (0x42944a2d404803, 0x50308e07282f609f0e6400c004),
  (0x15e1ac2d01ac14826, 0x99307998f048c001),
  (0x118614b8b578ae91394027031c3686b04e05007807, 0x7731a48864ec26fa45389709d84992e2852c21c30f1928d4d54c79409f2b5c92648f0030010006002),
  (0x118614b8d44e648c113818e31414809, 0xd24cd879e42126488b830905c97142966fd5060d4c44a63a1ccab6071a16856d2b64df86f824386311f25522928c0c59c276187aae026456e0abaae8a9236c2c383848c4006002000c004001),
  (0x16cabb5504e09a064, 0xc08fc279d),
  (0x714dd51ca3724e2d431809, 0x2451fd53845853f3000c004001),
  (0x1c53735a2aa51a227324608c00b50c808007009, 0x270c60a7e950388e07323940b42708a4a48b0662b0463c35056e8c0425812f17b04f84483020030010004001),
  (0x46157689d121923044e0628b511e0a413809, 0x1ed8696a0b56202c137aa0711c0e5c7323940b4149444a30e1a21bf0f2cade55c04ed5b811c1a71e5444254924726488ea36b17b04f8b0e0e1536156ca2c5c51a98d5010c006002000c004001),
  (0x8c2aa51ca363045009a8c514a1ac0a009, 0x2193c79be91d425b130126536616855223a471a47a31d271081c48a40d14946967f555c84f8b0e5850d58c38236344078a3e4c70006002000c004001),
  (0x4616e6aa548235448438628850780840a009, 0x40e4749efd3668163b19da8318215),
  (0x8c2e39b9aa95188dd121823024d4628990d60a40a009, 0xd2a8ee0b59038bca81924b1ef035224b18815495c238d19d8d3937c63a53e84501e09c404d98e0004001),
  (0x8c2aa51ca27448608c093826a31c628990d60a413809, 0x1a013d28a924610242a40101ab85e93ec4bc24698e92804783de0d2029a15f1a80d806f4ac10b685bcfea48b1cb92295c4ae0192808c27c55b2c21614a625162e284b86a6354255a3e48c4006002000c004001),
  (0x11a9fc2784d417002, 0x34022a42da5310b7800c004001),
  (0x461716b4d462352784e89c08e11a1ac0a009, 0x3500c4cfcea055062108732552572085460e76009f27149568f90030010004001)
]
private def learned1 : Array (Nat × Nat) := #[
  (0x8c2e39c5ad85aeb4d4613c2744e06288e0d60a40a009, 0x24c819c2d65520280854e22763087022154c8a61c691e8c7432557284f867634e0030010004001),
  (0x461716aed1b13c18e2941380f, 0x1dc954c25b453924c932002),
  (0x230b8e716b5d69abb556608c093818e3146188e0d60a413809, 0x14186a30eda1087323cc0b42b9ca4a30e53eab9864a28424514ec27c4ec22e05408c48f90030010004001),
  (0x8c2aed13a24324608c093818e314618990d60a413809, 0x20723a8f7a78f05f8864df425b1a592655881685522a8071a47823d18e903452537e86ac61c11b1308c206b212f57183c46acae81929d74df635e18398e06d613e2961458b8a3543d30d4d5be12e2a511891f88f90030010004001),
  (0x230be26e8dcd54a905188909e13524a4386286b0b61600a009, 0x25e3879fa554a35057091ecc7455255003c13829c403398e0004001),
  (0x230b735aeaa51ba274486d09a8c718a2943585b04e05007809, 0x3503b1ab04f7e48b2452ba88120100bb0854fc855224a008d4eaaa412d019c1e00f125c23e492249324c800c004001),
  (0x4616e6b5d46a3944e800c113826a31c628990d609c07009, 0x1521ab92313ec9e924698e92804783df2b908128190a686a46a03601bd14955821683fa9610b0a1142458e5c9144ab47c800c004001),
  (0x230aa946e89d121923046009c13518e3144c86b0b609c0a009, 0x81c7bf4771c44d2a33b53e0c7812a17402819980bc7e404020582d61680b7aa900c219323d8e348f409731d02594ea9c404dabb15d650f02c121895c32517184b004813e070956c1e00f109797146a812e1a992ad1f2006002000c004001),
  (0x11855da27448648c113818e314618990d60a413809, 0x12640ce16b2a9014042a7113b18438110aa64530e348f463a572922867634e27611702a07e11ab2bb460eadf10c02f8604ae919295246bc14b09f0384b8a12e1a991891f2006002000c004001),
  (0x230c29712aad46a37360608bd13826a31c6189905e09c0a009, 0x2611d9092821807812e06ac1760bd13287da8810b90e90aa4227013892c64a28402aa3dc47613e2ad8450914006002000c004001),
  (0x3886e8dcd51a8d46e89cc117a18e2945089904e05007809, 0x245ab044763501f49d8c2ec2152a912e04962184409258ec87bf0b904509284911d20018004001),
  (0x461852dcd6ba8d46e89d001b03045e89c13518e3146189905e09c0a009, 0x2a435724627d93d248d31ca5008f07be33f853515233d1b00de8812ac10b5a06438448b1cb86a41968f7292809d5e00f01ab1fd42a0aef1928a1005413e2c21614a62114097852c22c006002000c004001),
  (0x230abb44e890c91822704d06289905209c0d809, 0xadd55c0c784488f83ce1e5425e79614199982d016911089d40f84ae1dd12388ea30157700b44e23071928b2025854955d0c304e613e2c383854d855b09915706a6006002000c004001),
  (0x1c4373556a994623930457c9c13518a1b82c809, 0xfd231219e9c48e22aa011411ec8f448231c8b4d3880f0192a9e4fcc35609f03882287bf0a8026c61c006002000c004001),
  (0x230b73552a994628846e890c115d26a314528770dc1640d809, 0xc494f07e909d8cf46766955501f988f415955c18e46a65874772710b1209b187800c004001),
  (0x1185c72ab54ca311ca243106089e13826a3145586a02803804802, 0x871c4554c8a623d18e538a67f19d9f846acaf42072bcd1523251af0140a4a02a09f14c44ea12e1aa0d4c2d61680b485d02dc006002000c004001),
  (0x8c2a994623944e890c41822704d4628990d405007009, 0x22e0d590989c431c974c71aaf5204a0643841a9065949464a02709f156c22814b2e287406a6006002000c004001),
  (0x8c2f89c5aab4ea1bc1380d, 0x3b8212554c45c),
  (0x1c72d7520a311c9b02e643846020, 0x79413a83f54fa7ee1a70890ec60964e3038444e63a0030010006001),
  (0x22037454c8dd0f17321c4302c014, 0x978e1e7e910c0d40ec8763),
  (0x230c2944e890d818227031c628c31320a413809, 0x8ef06e18553668e93b50d4081caa53dfabe502c47b57c27104f49be55029e41e035657b80604f27e409c2a90eda18c10a954849649924992595ec21e06ea9d94ea09304d82cd5e2911579020095c02d0978a0c0542740cf09d40f607c0e82bb8c7a3461420c94258adb0a584f81c453108a171422c12e1aa0d4c8c4006002000c004001),
  (0xaad48a2430430c5086a0520980f005, 0x121a648dfa3e930ba204f2c79a0b9090077a5490150384a6254b32389d40f61d0003000c004001),
  (0x8c2aad48a27448608878c31420a413009, 0x7f51a203c8f2c2454c91be0dfa48731d18f11f2afb1f109002ec5522a492dc4960e12c283f0a9c641323811c0ca005003000c004001),
  (0x230abb44e890c110f0d60a413009, 0x26f89147c53fa8d115700f23cb1e7448a2404c91be0a926fd243961c1c258531d18f11f2047003000c004001),
  (0x461712a8d4813821e0f017829, 0x4f488053c8fb42ec35609f03882289be25b95a8110006002000c004001),
  (0x46185289d121b03044e0638c518626414809, 0x90d3246fd265185d1028450b905d8ba48aa42593b08b87c357f1ef0f2c27713a81ec3a0afd57e154844e24b120091008e06557d0d185085490a5ab6c27c0e11a9845800a006002000c004001),
  (0x461852ff5c62b9550a1112a002880a404802, 0x4424753ce0b2153eacc09a8d7827ca6c2ad853828c006002000c004001),
  (0x8c30a5feb8c544a411294421e1a814809, 0x18929e02747eb55baad82be7ad191268c19841f292a3e0f547c20b4070844219024711d44800be1640c1cfcc7c30782ae160028303e29bd4eca701e512944e827a01504b0a9259f13b89d43a032553704f8b0e0e1536156c1c453108a05394ea79453689cc1f0006002000c004001),
  (0xe31c52a25208dd12a1e324608ba96f16a1b830009, 0x13a55b8c482bea7856e9fad4e022455b129461a30113991d4ff87ad0e704b0a920fa16402146443203e184d027c587070a9b0b0812f09f83b8f8429f0660c4000a006002000c004001),
  (0x852e31c52a25208dd12a1e324608b796818e2d414809, 0x138048b3399f18ffc34e55a2ad86900f453e9eb8f862471202b5c2d052558108848ea49d2a483b459016d09f161c1c2a6c2ad9614a625861a303b95b0006002000c004001),
  (0x10a5c638a544a4113a25324608b790f18e2d414809, 0x15ae2450b41f14a4a3441872c0d34648937c053829ead82438018004001),
  (0x230c29544a4113a2528843c14809, 0x168292ab5c1982401901e74f38ab858202541dc05e4d185bc912ad8255a3e56024821a30b4d5b65492cfa9b827c587070956c1c41140a7053cf28a6d1860b2c1f0006002000c004001)
]
private def learned2 : Array (Nat × Nat) := #[
  (0x461852a894822744a51014809, 0x31253c04e8fd6ab755b057c6c432255d9f08f4222123aa6885903073f303c1570b0053b29c064030d1870330620a6f29292942d016d244ab611f01c256b9dc8488b051a32b6c25832553704f8b0ea6c2ad94c429c14f53a9e514da30c16589cc1f0006002000c004001),
  (0x8c30a55122744a51014809, 0x4893ac23e460c22413c84e0f4c7a30a6050c1f854e23c2c1868cadb2a4a9b81c25850a7053d4fe7945368c305960f8003000c004001),
  (0x87cdc912a0c410648c10a505208007002, 0x1ec0ffe3221b21ff9344a7009a0c1c61a0cc188269c25822129298e427c55b2c285a02d2006002000c004001),
  (0x10a5b929144e895061b030431c5a8a505208004802, 0xffc0f41a403b4f800ee4d1891c48024456bac20a924892459be027c0e12c2853829e09b08b021c90e006002000c004001),
  (0x8c30a551a9144e894d818218e314618a51320a404802, 0x4b70bb09107d2ad72a922002d024b0e823dc4768f958489e894a59f0b69fd027c0e22c294c422814e0a791e0a76006002000c004001),
  (0x2273042d04a805, 0x8801f4874022823b47c8018004001),
  (0x109d51a9044e894d818212a0a413009, 0xffc0f40768d2048e0ee3de1be134648b2451220912b0b0bb09006e45522a4953d37c4b712584f81c2585122019400a006002000c004001),
  (0x4615b0ae5462224106c0ba95d26842814809, 0x1a1538c33b1b12aec44e7a123aa68859030709f161d4d8006002000c004001),
  (0x8528950413518a2942c809, 0x31c91e934ea9f),
  (0x28d44a831041923042d45282904003804802, 0xf607ff1910d90ffc9a253804d060e30d0660c402582213fa269ca4a13e2ad961491648a31c85a02d2006002000c004001),
  (0x8c30a5139441320a404802, 0x29e0fd631219104e8f767f420723b161aab653e0d8863cabb3f31e84ad4b0f110889c8ea9a21640c1d61ca7053b206464030d0d48c3819831024494951f016b0b405a55aeb0c5852c1c94a14e56d89e82583250b6967d4dc13e2c3a9b0ab60e22c294c4228aff0a79e514da30c16589cc1f0006002000c004001),
  (0x118614a2728826414809, 0x15b08f90e80f284f459f5882bfc27c0e208a1e514da30c16589cc1f0006002000c004001),
  (0x44a30c17803, 0x14e23bc13d00a879413e07114c4228006002000c004001),
  (0x8c2e311294416826414814, 0x78b46804789da2791b104e0f56a7053f29d5548490248924c1e22441ab12d89940ee3d30c1c4484b425d05d82f42151f49548112274440892c44e12c0b92c4804e28447b81554dc07b0e804f81c2a6c2ad845068c13f3ca29b461827307c08ed1f2006002000c004001),
  (0x1185f138c5ac895061b4304604b994026a434828b50de0a410007, 0xf168d008f13b44f21761b11fa07c6a7030b09d03a063a4d389e883ea713d584f81c4a9f1a303b8aa4006002000c004001),
  (0x230b8c44a830da1822804e09a90d18e2d43782904e08007809, 0x1d484beac009c0d58ffa7ac244907d34e09610c089017cb1424c8c94a9221553f29d431813e0709610112552248924c8c4006002000c004001),
  (0x57687d061b016a0a413007, 0xf5624020f95253460e1122000c004001),
  (0x8c2e3112a0c360608a013826a31c5a86f05208007809, 0x2c5562c12c0c604f868c0ee08b154844e4620030010004001),
  (0x1186143e25acb55061b43041a81d027, 0x58b907962618c46591882c673d287869c2a201a3de21b817c2980cd24c90da0ee3ba8d4d54e4ed22e95104f230753683e06c47e82470e90922ac328c85301f624e538009caa4a171b604f81c2a6c1b7845c4ee06813a0740496006002000c004001),
  (0x461850f896b2d55768884185804205007809, 0x1cec430786466232d5764ed12f961d54e3623f4000c004001),
  (0x1185c7ad55765fc4180f, 0x276a330f0cabb2c3800c004001),
  (0x1186143e2520830da1823024e09a90e16a2ac1d02704205007809, 0x4751038f1c7bc1a4202954435e58d2a901e23565531dc84309a458c898134a63858c107cf5625a1a312641de18c5618c954fc0ee2a90db46d813e1aaa9bc496006002000c004001),
  (0x461850f896b2d5576894928b510a16c2c02102803c04807, 0x58c89813489a509f107c00c004),
  (0x8c2e2d6a2712802d42d809, 0x3a92b00912757),
  (0x11861420c360608a013826a31c628b50740a407809, 0x12253487fd3f404e04beb1d1ab1eb163809010c02f963608820ca05962ea7e53a9244926b1612d0d1893218c5618b8c64a54907704b0aa436c09f0384b0835508b1188496006002000c004001),
  (0x230c282885009a89905203c04802, 0x1f0985c2ec17225b01ecdfa24431e090c920b1e2a9092c50849607704f82283553ca29b46182cb07c2648476006002000c004001),
  (0x8c3099642b92884d42c820, 0x27346acac031c9e9064a22109f156d4da006002000c004001),
  (0x230c285a88309486e, 0x3133f41ea54e0003),
  (0x461850b50a21350dc1640d809, 0x4cd59022e494a4775908c3464012c5618de0198a6e1b604f8b0879416589cc1f0006002000c004001),
  (0xb551293516a2942c820, 0x20f864134e55b31c800c004001),
  (0x461850510a01351320a404802, 0x39ea32d54e40c1b10c4d4fc7e823c11e94e0b232522c8845048240c8b4c61a1a929314942d216858f84b064a16d1aaa9b827c53108a1e514da2cb13983e0476006002000c004001),
  (0x8bb111ba3575208951106e, 0x27431253c2adcb0e7eb0af800c004001)
]
private def learned3 : Array (Nat × Nat) := #[
  (0x461854e3112a0c4106c0c113418a2d45289905203804802, 0xb0d4761038f767c21912c94fcca7c53b026d61eab61b12aed5707a13ce08854e081918f8c8134447518686a46200cc1838b202da12c29284f8b0ea6c2ad94c422834508b05ac2d0006002000c004001),
  (0x38a6ae8950f18121e2d414809, 0x48a4df1fd0b0a7c33e0000c004001),
  (0x230c2a718b5513a253606089c13418e314618b51320a404802, 0x19cd38016f25589dc69ca7d04d922cf8c7fe1a42c9d56c7ae55c2aed3460f43ce9e88488247120123964c0c44d1025083e19031e91d450832518383b459054937c04f8b0e0e1536156cb0a3451a3121c8c4006002000c004001),
  (0x1ab2d4576638c116818623c32002, 0xff84a507a1eac48e24024705a02da5255361610a62348188000c004001),
  (0x718b51061822ea23c32002, 0x16824714944800cc3d58c814d83463d5000c004001),
  (0x1185139441320a404802, 0x29285a019848e1910900f667b54e61334ff87fd45c92956541345948de165022123a8c1c1da2c85920558df04875898db868cac32a485b46aa4625370db027c0e1536156cb085313ca29b46182cb13983e1622006002000c004001),
  (0x461850b515da0c41049c32020, 0xeb03063f426984487ab),
  (0x461850f796b2d54106009386404006804803, 0xd4e86918328348ba7e81b1269839c224),
  (0x230a2728826414809, 0x28250143483daa82c1607a23ceacb56589c74dea6887740c418389c41289a71cb8e6472c63a47c87416240af1aa88e068c3941c6ab0d656b1118098f42582842a491894dc36d1b60bd827c0e15361e514da30c16589cc1f0006002000c004001),
  (0x230b8e5a6aad13a24324608c093826a31c628c30760a404803, 0xba61d04262ba08b835653c826d32439724398e51f01c21928c507480cb09f156c1c4b2e28e8d4c61e0652928e3400a006002000c004001),
  (0x230aab2fc4e09b90d18e0ec1900f, 0x42297208b819a1ab12654f2325304124427c55b071019400a006002000c004001),
  (0x46171cb5d69abb556aa11b9823025749c13721a31c628c311c0a413809, 0x68b4252a0c33c33b2b52ba08b80e23f08d58006001),
  (0x230b8e6e6b5d55a3944e800d81823024e09b8c718a30c5a83b05208004802, 0x48c4f48548cfe14d4548cf46c037a1ab90255829f6008122cfea48d0bd026ca7694025e29e56626390b587096604c6114244464a05107385b495c0cb1878c3827c55b2c20388b0a5311af0090046065292889c00a006002000c004001),
  (0x8c2e396bad3556608c093826e46c638c51862383702904e08404802, 0x4be4993a285ad09018f34588a0e2284a39c043833c8a65532ba0b6e4ec22e0c4c6763563f38c94430a7d53da9e553c13e071118819630f18711e08f4006002000c004001),
  (0x8c2aad13a0c30251014809, 0x7d28812e405c833407b47c08ed1f2b3226308a00a2b3348892b805a16d5978d786005c5090032c6a83530329558aa40e7192a9c462a24e1518c5022e28405da9b827c55b07114c54deb2e3ca29b46182cb13983e000a006002000c004001),
  (0x2d541a5f8638c317a29413809, 0xc811dc83e08747c084c38409427e156c9200c4002800c004001),
  (0x8c2b5d69aab46e89cc11722704d46288e0b205004803, 0xae50e8174d09834e22e1f846aca79204826c02039701198e51f0314192acb827c55b0711570b8a2131c6801c00a006002000c004001),
  (0x230b8e5aeb4d55aa846e608ae93826e314618b511c0a40a009, 0x18c9ce554caa445311e8c726bf4e2a2a42deae40b6acd80ce4ab0cf0c80aa484a0690a8ce2a68b59729ecd3248a2bc8c941ceaba1860cec69c54327611702a013e2c38388a621482af9f846ac12f08b045c0a0006002000c004001),
  (0x1185c72bb5568e51ba27448800c91823005f8b913826e31c628c305209c07009, 0x1521aba7d89189e9246a500cfe8a9204804029a17a19e8d806f44ba56098e444848b3fa91e013654e53cacdc2d616d59b264890e02347c0c941ce13e070956cb080e22c294c46bc3541a98708040006002000c004001),
  (0x230ad544e51014809, 0x450738424211ce8a45c2dbaa9832631312f8d5812e2243f3a9e4974a9e248982092649959c2cd0b8a353538a9bd66a30010c048019630f18712180ca5562a918f45c62841928c541a424e1518c5022e46205da9b827c0e12ad838965c14c3ca29b46182cb13983e000a006002000c004001),
  (0x46144e51014809, 0x16404a51f822e42f416d25d8e58c728f80e1025092047706229c46400cb1a9aae80ca552073971462c0d21270a8c6283785972ce4c7a284192845c8c413e2c3956cb080e22989e514da30c16589cc00a006002000c004001),
  (0x45f70ead5129c32ba4d44681b, 0x13e83f10bd12ecd7a55b24f000c004001),
  (0x23022741a4e09a8c718a16414809, 0x2462b093e035359da2e467c7f31bd05ac2da3092100e593246fd1bc0de46c2094243840d4ea63d24c98e51f054e1420c946f619013984f8ab65842c294c48ee9a906215288c4006002000c004001),
  (0x46070eca15d95d2704d44688a, 0x33e3f11af53d09ea),
  (0x2303875b0b5d5da274005749c13516a23445009, 0x67f4e28cf06beac22462cf491437b2c2800c004001),
  (0x23038f70eb5cc11402744e09a8c511c16404803, 0x10985d30e819b062255210a9db46a27e20ee19bc686ab53f18c213d09ea37e808079863924ca7c05083251cc04f8ab658611da10871a006002000c004001),
  (0x1181c7a273044e09b8c718a16414809, 0xcf81c07e2388aa2d5248a623c98e567c7e11878c380a052545485ac2d016d59f916c9d69921a98d8490ea71537a9e54ea8f824cacf0a9c3250738dec27c0e22c294c48c4006002000c004001),
  (0x8c0e3dc3ad744e800c91822704d46288e0da1640a009, 0x1c486227ea5509f8867c33c0701c45510a9245311e88f263959f2ad425e30f1868c380a052545485ac2d016d59f926425832511d84f8a6258622d93acad8006002000c004001),
  (0x460716e1d962bb44a8890615d26a2ac45077, 0xdbc8cf2069ee4d7a33e1b21f9551ea90),
  (0x460520895061923044d4628a513216404802, 0xf5432120fa00534e48c1108640c7209d23cad08bca36540c84c94e0a760d48c3c61a0cc24f149425816d1b085ac2d013e2ad94c4b0c11453aa3e0932006002000c004001),
  (0x8c0e3d139923044e09a8c718a16414809, 0x269cc723961c6ad0c6a6b41537acf1324361243a9d44508f82a7120864a37b1698c5027c58508a2d008c4006002000c004001),
  (0x71adc95daa84104d093820, 0x4d30890fca79d)
]
private def learned4 : Array (Nat × Nat) := #[
  (0x2303de71eca112a083f8608a013426249c32020, 0xa0a3d90898df880b1818d1d68a9ee1a6055c23c3513d0a7bc15e9ed1108db0ab6006002000c004001),
  (0xf79c7b85658890c11812804d098820, 0x44c7af5042b14694a8e1a1846c44a36b3cb1bf000c004),
  (0x8c0e3cc11402704d0938c516a0a404803, 0x4f30c106967ea0ada8213ca11c1a7ab70fc4224181ad1c69811e1a89e713dc1593ca8d506a6b4611c26887283072a4888413a2f609f0384ab63961c68e60732006002000c004001),
  (0x1181b62d657aaed5417226849c5a820, 0x7e55382adc61a53a3f61494fe679519089546a231d3ce055044212c1b584f8b0e55b2c216300ac006002000c004001),
  (0x1181c5b726e2b595da223f85d4ae90d16a2ac0d809, 0x9eb2461b110048ce3d09eb467c3512069618fca3641b1800c004001),
  (0x1181c7b2c5acaf55d9f12e45749a12924e434638b51560a40d809, 0x4f59b109188ce401103067c7a13d52a30f5a3213f62add6949a21b1a9c01880942101fc969236531e8884320a761420d4c8ea54e5368c1c59037b2a504f8b0ea6c2ad9610b0a5865448dbc8c4006002000c004001),
  (0x1181c7a273606089c0c718a16414809, 0xf428cd40110306c67aa53803101284203f91e7064280124602756968190d48c44272ab43ca8c746caab509929d825e30f1868c38198525113888432016b0b405b48eab4816409c56883145a0121cc7a49947c0c04a9c28419295246f612c09f03854d855b2c21614a6258608a04588c4006002000c004001),
  (0x1139821682644a812, 0x1762a90fa449688047b874022823b47c8018004001),
  (0x8c0e3d5da273606089c13418e31414809, 0x15687ae3cb268c68642055a9fc86800f23cea6f848a24012212382d26f85a4122890e1905a692d08ea30118a09e860e0ed16415241ce37b09604f81c2a6c2ad96101c45852c30459698006002000c004001),
  (0x230372576aa112a082e64944285b, 0x9a43f28d44f049a5),
  (0x11815eabb550894c118026a494638b51461900a00f, 0xd44f547f320f908169e0bc0c60854aa424b24b0c5151ea71048124892021809f16101c411412002f800a006002000c004001),
  (0x2ab43e834d818226a31c628a111c0a407802, 0x1bf47d26174408f84f341720bb154848027503d92d849654912198f0488065070952c920005003000c004001),
  (0x8c0e3d6b2bb550a30a213524a4145a88e05205007802, 0x2340818816113930cc2a6163ba07404366384d29e2cf0435154692484889a74d1907c3182152a9092c92c31413d1ead4e2b513d32d402642e314215241dca6e09f03841c41141a98d58f28a6d1860b2c1f0006002000c004001),
  (0xe3d5caa8468608b99402784e00a00f, 0xc706fb13a89851507e155a9618f0412a003000c004001),
  (0x8c0f89c7b2c5aeaed542273044e09a92521c2d43205807805004802, 0xe1e25d4229fa8c2e9e34f412302ecac20b912e069e06f10c1f8417c302550aa34fc43515a98a104ae76309f2a488b64eb08b05a442a4870030010004001),
  (0x23038f5aeaed542273044e09a92518e2d43205804e05004802, 0x13184505c8028a11514c70f12e9f8d5163140cd0860c10496065892caa4b54549229c92649209f156c1c411422d93ac2d2006002000c004001),
  (0x38f576aa11394416a0a404802, 0x22a82ec84530b85c8aa46fd03d889c49624331e091008e0655aa916c9d6b5210f037412663d0b4896825848a14215253244625a629b86f613e070961569c7945368c305960f859d121c00a006002000c004001),
  (0x71eaed1394416a0a404802, 0x99b130232d19840c3c2a05952263a31c1d8134e27409505506a6a761a890802b23650ab9ee4f58a9024812484889be07803c5324b4e0c60854aa424b24b0c514f2b561b0a9d42d212c24515388c4b4c5370dec6d836b09f0388b0a1143ca29b46182cb07c2ce890e006002000c004001),
  (0x38f57689d061b030431c5a88e05203c03803, 0x425916c6a65d258915483a024b53689ccc782440329528748005003000c004001),
  (0xe3d5da272882d414809, 0x27a8c7476d0e80d4437e027546949417c0cb0e12d6018809404e8e593241905a40e34730b571b0a9d460254e31e84b05085491bd9189698a6e09f0384ab658559d1e514da30c16583e090e006002000c004001),
  (0x1c7abb44e51014809, 0x25d08902f47a61f493291021725890d4cad836553b09d00f61d002a88ed1f2b592a704b050837b53704f81c255b2c2ace8f28a6d18609cc1f0006002000c004001),
  (0x71a894a013516a23414807, 0x269c8407f318496113246fd003000c004001),
  (0x110dc6b855aca3139a253605005a88d05203c04807, 0x13464203e0aadcf8e9e12462004fe60f3123092021a9be122123860eb5b09f161d4d85842c31be0dfa006002000c004001),
  (0x886e35c2ad65189c4d81402703144286b05203c04807, 0x266c4c08cb466103502c78d551a02cf70a8f07791dc8f447907718e8590b5c06015246d813e0708d4d1f2006002000c004001),
  (0x71ee156ba713de630c117f2804f09a8c70de1ac1480f, 0x3c622a1542261562aad46867641a51d85524a8e453924c92463c1b59619324006002000c004001),
  (0x221b8f71ae1546227360608c097f27031c6286f0d60a407809, 0x1e4ab51228d0c91c79618383b56bc4eb55a2d7417e21a10c9be8df06fb2a498e031848709f03854d858623115491f2006002000c004001),
  (0x38f44e51014809, 0x42119bd3e045b1a9a4d46863d255a9fccf18308184a7a0dfa99231d077169038d1cc183c0501695af8868df448a243a1fd1f234c12e0c0c68e20413b0c3c23a3465a62d6860212c2a48dec8c4a6e09f0384b085852c32ce8f28a6d1860b2c1f0006002000c004001),
  (0x38759e3145a88e0d60e807009, 0x4f518e8edc38d1cc07002d0001),
  (0x2302d959ea40da1822704d4628b511c1ac07009, 0x1ae893a16c0b68e504709ee4f392310007ed18fa9f044822123caa4067e36555aa9d825ea7d3f08c3461c0cc292ad846c22f609f0384ab65312c329d422c006002000c004001),
  (0x11816ca90518648c113826a31435009, 0x9189e74001fb463e6ba33300cc2d802720512480202400bd1524974a7c109889044246c23c831d31aa901140d9405a4821e529d83ea23b18609cc5a627a13a0cfc1660fd53c9274258ab53f729f4fc202a09f0384ab60e2298961822812f13a874000a006002000c004001),
  (0x1181962d9520a311b93826a49432014, 0x270443036505f2a414fa7e1),
  (0x2302d95aeb3d139923045009c13518e31414809, 0x9188004f20984d5c8a83c1902952081a40606ac68ab6410b15482e006712d124874849937dad88c786382558d856c6a75245153864a12c2a48dec6d613e0709614b0c14b4c908ec8c4006002000c004001)
]
private def learned5 : Array (Nat × Nat) := #[
  (0x2302d95aeb3d139923044e09a8c718a30c14809, 0x11004ca13d0d954f2a763f089d04ea1d047c921d6ca54e0960dec27c0e22c28450296006002000c004001),
  (0x118165a3946e8d09f0b50c603804802, 0x13ce6ba2462000fda49d18f85b4ccc0e129896182d8168003000c004001),
  (0x2303755b2b2d482373244f89c0b511e19010009, 0x2384f70e50730b6756e8c054f848e096088448022417b04f94d855b53e9f8425e006002000c004001),
  (0x38b5522d404803, 0x4f708e07282f609f0e6000c004),
  (0x44e51014809, 0x9189e24001f201e424535592382e01685b49e7844a6fc255949501830213a8c3868ab6837c12b890e0245a68d414f822125a11d462827a18383b45900e75b315382a833f1a905846f636a1c2ace96c05495370dac27c0e1536156c1c45852c31e514da30c16589cc1f0006002000c004001),
  (0x1f02d95509ccf81ef3046049a133, 0x7af52e0d3158a5c61a50d2423a36b3cf1e7400c004),
  (0x1181c732a5087744788a, 0x360290c6a4361),
  (0x1c5a3644e648c110f0a40a004802, 0xd18e5aaba53005216d835e55a89c9152b6b14a8a50ebaa7f1361d79488a464528adc93a17023491b08124680b6a068956ac7373a6342a836b19b04f8b0e0e1298961846c1310d589d459a34308d884c00a006002000c004001),
  (0x1185f038b5a6aed1a9822784e09a88f04405404802, 0x2b9095627939528b88d698d11417603264861719f9ce5a13e52ca98114a0050030010004001),
  (0x230b8b5a6aed1a9822784e89c13511e05404802, 0x3265d805188a158eb6e2430b8c27c84d0028018008002),
  (0x230b8e716b611ca273044e09a90f1860a004802, 0x2e4a11832660905188a0dceb6f1a32ae829035e537840c1f84ec22e12182984d61718de053e13e2c3961069c57e109821400a006002000c004001),
  (0x44a3141a809, 0x14e2477169814490413e2ad8388228006002000c004001),
  (0x230b8b5b08e5139822704d4878c51860a004802, 0xa1d2351b9d31a2285b88d4cb8ab701098014004001),
  (0x1185f038f55089d051822704d0999270c009810015, 0x45d4361e24e602703f428705262243ce8d19586a5a0c80d4c6d855b5309714090006002000c004001),
  (0x1185c5a3946e89cc113824e43c638c51860a004802, 0xf2a1461a70d796e6a6f06211a958e98d114120891c4751698c1c5900e75b91f8493a2b755c05b48d002019b04f8b0e0e15360388a621141098a4400a006002000c004001),
  (0x38d6e4aed5419226849c5a820, 0x143846a149884d6d40994c6990445041e14201443201b42c41fc027c55b2cd9fd86e07e53ce84c800a006002000c004001),
  (0x7c0e35c2b2a550895061923045009a0b51562101001b, 0x233481a7b23dc0a54eba26d52f202c68eb75234a634426a4513588a16d42b709609c493a0510da0ae894036c09f0384ab614609f815800a006002000c004001),
  (0x23038b46e89cc91822ea4e09a0c716a05404802, 0x27984dc34b3f5056d4b87e224608dd584a403829c2514a34f1120a4d4904eb3ca9e586a83535bb0d3023c3511c29e70fc20c452320548d446c563a63445019024109ac56e4752430b4c93a4680960b205c60e70b68cd827c0e1536156c1c453108a121c8c4006002000c004001),
  (0x46071ee1d6ba372704d48208a0da0a004802, 0x70513c12ac2de6bf1a89f8846e7093f19219490a435210b8c8d813e373a6344260050030010004001),
  (0x46071ee1d6ba3744e6089c13521e0a004802, 0x108c5c90c998241462285bc12191524d617185b514a29f09f14c48b64eb109821400a006002000c004001),
  (0x38b5b2a411ca372704d462809, 0x5b1ad889148f80e11248a360be120152442646c4c688a09043520638b4c6183250962ad55205a055c157c2a013e2c383841c458608a29f4fc27ee2cc962c00a006002000c004001),
  (0x38b44e648c113821e31c628c316a0a004802, 0x50e91a8dce98d1142dc46a6b791c2ade96ee36153a92986f6b74097adb44d648624e8b8c25816d09f0384b0a5311098a4400a006002000c004001),
  (0x2a926a1b414009, 0x235a8b4dce98d1098014004001),
  (0x5523141a809, 0x14f2478169814490413e2ad8388228006002000c004001),
  (0x880e2968a8e46e890c913416a18014009, 0x1a81fa55baa2b11289bc4d647551604b059029309f29b0f2c12f3ca8a4400a006002000c004001),
  (0x7c0e294828e448648c11402704d0868b51560a00d809, 0xf6ca5f4759c9c81c7c43de88946966fc56220304d83441a2adf94f013b1a311d54b634e0ab8b204e22b724e85648d036c1b58cd827c0e15361e546a63561098a4400a006002000c004001),
  (0x1185f038a6aea40c090d15622c4201b, 0x23acf6aa5f3939038f867bc),
  (0x8c2f81c53725aca4112a0c304604868af15622c4201b, 0x4669030f4435e52e8aec28ea5c0ac2028690b803d58d182ae2b71b68db027ca6f0030010006001),
  (0x1185f038a6e4b5948225418828c112721a2bc5588b1080a01001b, 0x10d873022e9e244e0a613f40d89438224149ae054b42b724e864027c0e12ad884c00a006002000c004001),
  (0x89cd818227031c628c316a0a004802, 0x2f1c0d48e7a246685bc95640c14989d0f5412a515a9d870a3511b2ae082a8a455182dfd02a0c4235089c3204750630b204e246c235ab1d6f898d1140d196fa1571ab2dec4d649d15b85b42584681b60dac66c13e070a9b0ab653108b121c0482981098a4400a006002000c004001),
  (0x30430c5a015, 0x2284c68144ab604e02a800c004001),
  (0x89ca2009, 0x4c688a070e8115c1ae10426b6a2251e514da30c16589cc1f0005003000c004001)
]
private def learned6 : Array (Nat × Nat) := #[
  (0x23038a552a41139b03045c45e88f0500840a803, 0xe06a470951e8925e3d14879eac4c00c41d50eb075c1bd4ae0d0070aa7d1498f5079a2c8515a1fd45a3511a30d1458420227e855d0184ff53b050d42e12c1b60dac66c13e07096146ca36153a8a6053e116026821400a006002000c004001),
  (0x8c2e3dc522731c608c090f18e3145e8bb11a0a010803, 0x66514d8f341e887f3fe08146907c34b792cd1681bd1d60310a0e7ab2a224bcf443460abaaec6d85872c2078800a006002000c004001),
  (0x11755498e27c4cc5788f0d20a013803, 0x7aa95f3ff183c1e848e14da9b0b0a665003000c004001),
  (0x22ebe071ca41472373025c49a084, 0x29745761472db057c60015e1af048158680a1a6a9bc248a5c52d28c020614c0ac0adc6f00ea1c284fc6da36c09f16101c811553e9e5800a006002000c004001),
  (0x1f038e714aa5512903de608c097127c4d05d8af11e21014003, 0x5620d2c68811b5c48eb437ab8852d83b456e2051a40dac27c7c43e1801400c004),
  (0x8c2e19b6a903de2bc46821, 0x4ac92c0f6c7bd),
  (0x880db11b182, 0x2b1069636b1a2046c00c004),
  (0x230c407c0e3951a903de608c097126842c5d8af10808407803, 0x9592581ed4f783485c4ae31716a5f3568ea859033609f0eb400c004),
  (0x4617c0e39c52a95207bcc11812e24f89a10f2162ec5788f1080a010803, 0xd20ffc7bc07a0f547a829b4ae199437ab8d5c5296c1da2b709f161400a006002000c004001),
  (0x8c2e29aba9030243c57827, 0x3e1a5709607bc),
  (0x4617c0e39c529044e7bcc11812e24e09a10f2162ec5788f0500840a803, 0x4ae9bfcf8c34e55b29f4f2c3443e2a5707aa7fe07a1eb85362991a424c8ccab8f0de8ea84c03461e8a43c2ae0ed1bc2e386d833609f161cb085851ab0f3400a006002000c004001),
  (0x1f038a52089cd81823025c49c13418e3145e88f0500840a803, 0xd8885aa7040f08083101df43fae4052875d06f13f0a0a1cf1bc0ee840eb8707689c459012c073ae1827ca6c2c2038822835614c045809a006002000c004001),
  (0x2a926a2ec47803, 0x3ad0dea8b4a36005),
  (0x7c0e29139b03045c49c0c718a2f45708f0500840a803, 0x53814146c43785c38deca10b9121687a50363df101003c1da2c809613fd7244c60c404f81c2a6c2c216146ac29808b029009a1df43f878800a006002000c004001),
  (0x522818c113e26843c638c51760a010803, 0xf807f43cb0d206887fe3fa83d01e429b14c8a4d26466528c86f41da3ad09f0384b0a509284031800a006002000c004001),
  (0x7c0e39c5227360608b893818e3145e88f0500840a803, 0xa2c1631fa42763501a71e54fcca3052da8ac4c03ad1d50d8837aa1c28c8a4c586b915ca0f4479ab931a30b089f815709613fc6f0b921b60cd827c0e12c20d585301160268a4400a006002000c004001),
  (0x7c0e2948227360608b893818e3145e88f0500840a803, 0x21a88ba6b73c48b1cfd0a5a50e09807583aa0de946439c2931dd0b086a6b8753083b44e22c809613fc2b2b865c90cd827c0e15362e546ac29808b013400a006002000c004001),
  (0xf81c5227360608b893818e3145e88f0500840a803, 0x29328cae1c37a37b1d6942018cb965ca83b4590b9209f0384b0a35614c013400a006002000c004001),
  (0x716a45139442682ec14003, 0xcca29a1e683cd0feaba1020d18f3a29355c14646f61bd28403b475a1b409f161c1c255b2c2831970a7941860b2c00a006002000c004001),
  (0x46171689cc11812680a013803, 0xcca29a1e683cd0feaba1020d18f3a0ed55c04f8b0e006002000c004001),
  (0x8c0aa1139823025d49a10f05009c10803, 0x2604f8e29c55b8434f82ab44991e587ac3d21a1a004fe6ab507983c85342991b51994f3c3cd14a0a550fe34c0769464a4434710204746a213e2c38384b085861bf9e74f38006002000c004001),
  (0x8c0b595eab7544878c118115e0a013803, 0x7c74c0aadcf8229c0868f586a62954008d314da5191a384741f45870709618f5c36f002000c004001),
  (0x1c7ad7472608c0934, 0x3cb0d0d568ab52c3000c004001),
  (0x230371544a41139df3046049a10f15e0a013803, 0x26087ac7c84000d14e46a7d1a90e15738b9b07983c8534299076a4c8cca13e2c30f4879a006002000c004001),
  (0x38b52089cef9823025d49a10f05009c10803, 0x103c42e0c4077d0feb9d3f90501734b99103839c27c5840710450a44006002000c004001),
  (0x1f02a84e68e0f79923046049a133, 0x5b5846c6b012f),
  (0x2303e0654b41542744e68e5061823024e09a13315e21010803, 0xa5e15d202c28ca453d91e5925e3431e90b2156a7b81a38db027c5861b50d30f3a006002000c004001),
  (0x1f038b52089cef992304604ba93826843c638bb0500840a803, 0x17146a635e52d0521586aba5d02e7c23a3463ce9e794de29414aa91921e3cd0621d744c00291d60eac75c3aa0de8db066c13e2c3ae7800a006002000c004001),
  (0x8c2b616ba8e44e5d49a133, 0x5181e5469c5c5),
  (0x230be05b0a3913a224145d49c1340ca18830803, 0x4351174d6e7891639fa14b4a611a98d897442601d506f4a3233609f038400a006002000c004001),
  (0xf81c5a273be5d4a21341760a00a803, 0xcec2c53f5210c69e45b5241e546a6a5c5229f88fca3851a8ae8d4382c43f09e7148ca401300eb075c3ad1d506f4a321ce1498b0d7423ba16104b04e24ff0da0a614dc33609f03854d855b5c29e514da30c07c2e6000a006002000c004001),
  (0x8c0e39c3a273be6089c13517623c10803, 0x5218eb8e6c1bd488244479a87f1019f846a43855c90014004001)
]
private def learned7 : Array (Nat × Nat) := #[
  (0x22526a2ec47803, 0x3ac0dea874a34005),
  (0x8c0a11139df3045c49c13517623c10803, 0xfc41dc1a899e8e6a343524290d484ab54218eb85921bd48824448b65425d29d7879852c1420d4c27c5861b0ae9800a006002000c004001),
  (0x1f02273be5c4a20bd11e0a00a803, 0xed9accfc23461a72ae908670e16506f545c9104888d794c045c2a1971574ea7528413f4ebc150296052c25c3535c92e99748b971e60a1036813e2c3956cf28a6d1860b2c1f02910268e1c00a006002000c004001),
  (0x89cc113826a2f45d88f06409c09803, 0x3d036188216a1fc6a63cd28d2444004001),
  (0x89d121df3045d49c13421e31c628bb05009c10803, 0xf8895c5cf0d2c7a850855c9fd41e42993328f350fe2031a2046cf2c29314a03b4a3213e2c38384b0a006002000c004001),
  (0x1111c72a944e77cd81822e24f89a0c718a2f44782804e0840a803, 0xdfe95d1a729f46887c53e325707aa7fe1a42e3d70cb9e5ca0a4c7a20f407694646f029b14c84f81c25842c28a60cca1df148813400a006002000c004001),
  (0x2d744e894ef9b03045c49a0c718a2f44782804e0840a803, 0x42d40f06210fe4ae5d5851840e35e55b039d568a7209f161c1c458608a1484530006002000c004001),
  (0x38e5ac4a462821, 0x2828de14e05841b1000c004001),
  (0x1c7b8a44e6c0c71823025c49c0c718a2f44788d0500840a803, 0x2e18a1037b5c396146ac298026800c004001),
  (0x1c5a273be5d4a21341760a013803, 0x2e7973029328c86d05300e12adae14f280f8003000c004001),
  (0x89cef9712881b414003, 0x87f1010f4575a3785d724c8f5cbac1a3055d75ebaa0768b2175229328c86f475eba809606d0530a6e0268db027c0e12ad961170a7945368c301f09902632634dce1e21098a4400a006002000c004001),
  (0x43e710d551aa2240c5d49a021, 0xf607ff4978d905907f409f1614f2a006002000c004001),
  (0x10f9c437a6aab551aa272e24e0948c515e22c10803, 0x6c098b5609c386a891049b2ec412aa70537956c7a25051e6800c004001),
  (0x52289cd81822e24e0638c51860a404003, 0x116e4b33d50de17643da01a984d0fc31e1900c883087f555d1ff87ea12f09904d007e30d1870c3c6200cb06607e12da5092a904b064a1b41bd86b839613e2c3956cb0858529895389e83bd03b845800a006002000c004001),
  (0x35441a648c114018e31414821, 0x1ff02683221881be4aa41ae23b96109e6507003000c004001),
  (0x230b8f7088950618226a30c37003, 0x6c9553a1ac77e61249b0c50a8845d5388740f5213e0712c486261f80030010006001),
  (0x710a40c10c70d016819029, 0xf282f87b65493de003c1c22050c4000c004001),
  (0x230b8f708b315da7144a8189a86b0d205407003, 0x4359b1c8ba6e60e11e1925cabb15b985027c58749aa4d8c1e006002000c004001),
  (0x38f710d51482273246089c13518e314618af0640a404003, 0x7806143611b8954c1500e10d5817c7ac3d58f4576e346561aa7d54ebb615b13d89f61ae2a92ed57681d05890c2c1dc9111d2018c6a604702a84e0b8a3252a486d028637b1b604f81c255b2c2a9d479a006002000c004001),
  (0x71ee21aa29044e648c113826a31c628c30640a404003, 0x2ed4aa43e10d707a49f67bc007aed840a18843faee06a64ff09c171464a1b40a18dec27c0e12ad96154ea006002000c004001),
  (0xe39c429044e6d0c11752704d4638c50d00c814808, 0x14f833b18f1c44df23e40d706c83d24fb3de2ed840a5163df83c06a835653f054175a4ff02a8530fea3250da0de025e00f13984f81c255b2c2161422c2031010620a94006002000c004001),
  (0xe39c3354552a40c91822ea5009a8c515e05004003, 0x1c7067695b53e0f5463ca7e3ff1f9175a1343068c5064430e1868c403f012c0da29e4df255209f156c1c458553a86b8364006002000c004001),
  (0x440710a411b18227c1902d00e, 0x5f9ef438634b333ab106d62b21a2046c00c004),
  (0xf89c42d35208dcc117f2704d487064, 0xa7e4050d515443483df83bcf7836d3b202f800c004),
  (0xe2148227324608b893826a31c628c30640a404003, 0x1a0c56a3c13f498452bc9620be8f5412eac153e8d4069c7633df8d514fc36249a0f6c3841e55de9f917782ab5500ac49f490e27b13ed7760631e88f350febba18a03c14f235e1ab29bc2a01030a60de17723a43dd811c9fe0550960b8c64a54904a86d028613e070956cb080e22c284514ea006002000c004001),
  (0x38c5b0b5d1a227, 0x6834220ad0c287e30e1261d5427643b68c1c74890e27893d808e3d65d813ec6c2a920b186dc35ca75285143caa45090da029008832512584f02b6ac11aa2e14f28a6d1860b2cccc1df1b48d446a0ac255b16f0a845c522d84f8b0ea6c2ad85785b62091a78c7469c006002000c004001),
  (0x3e2718cb16c2d7520a29139732704d487083, 0x6acaa61c2a57c21ca923b51d8d77ea7e),
  (0xe256c29044e608c097e2e64e09a92518e1ac2d03205205407003, 0xad976e7e85538d44f0a92e5488adc1de93554f9eb86a63625e024d121c3d11ea0f34c1e87f0c4003c7b6a8d3d584f83841e515993cc9ea4f60030010004001),
  (0x461850f89c7ad244a830da1823025fc3783204e05407006, 0xf917a90da77510324c427000f2f4aa903100f13078d5926aaa615b9dc925c9321839174a884f13c31eb8f56bb01a3081c36c1b7561a9c4a1e16828e8db027ca6c0712a9cb8a13609f96214de1ea292a85c040006002000c004001),
  (0x1181962d5572aad48225368608b89351261a003003, 0x42e0ef8f452627515480d954ec5e940f0450404188003000c004001),
  (0x8c0e31962d2520895061812fe5c4a213502a03803003, 0x2b749724d47a260f43faf0cf0c20709629c4f567a653704f81c43511a31e501f0006002000c004001),
  (0xf89c7b2c52089d12a0c3025fcb894426a1bc3203204e05403003, 0x24b8f1a2b749a8f48f70aa30600710cce3cd405983d0fe3471020d3023aa8d5e22f095220ef09629b874836c09f2a7d51e0ee3ca03e142e006002000c004001)
]
private def learned8 : Array (Nat × Nat) := #[
  (0x7c4e25962d85aca4113a0c3025fcb894426a1bc3203204e05403003, 0xf1c3484052a892b02b755224d47a23d4078983d0fe1453b008086bc34e5d68e146f0bc509606fc36851a5370e906da13e2ad96106a6a6f5c29e514da2cb07c149542e006002000c004001),
  (0x7c4e31c4b2c5b0b5d482272e64e09a86905205407003, 0x4872f007a83cd307a1fc004001),
  (0x1185f13895aeaed4823544e5fcb893826640c5782b05205403003, 0x248e0e95b2f4a58440ea791ab2a98ee490e09f03887a83cd0030010006001),
  (0x4617c4e25962d85aea411ca27400608bf9732e24e09a82902a03803003, 0x40e81e217a594ec69be07829e46ac1cf2a180b43bebc81f6803c310bc73b5072068c0dd55d07d4a5814828b03e009c04d0330d386bc35407e931931aa1709f161c1c41142e2a9f82960a406606f400a006002000c004001),
  (0x11ba273025c4a21350da16814803, 0xec890e549150870abc95e3104d7821d001386fc748a6f158811c9ea4f327b29f577c12f09615243681af5d9a9b8a4a13e070956d70a7945368c304e60f8045264098c006002000c004001),
  (0x230387658b616babb44e800fe9812e257c578a511815c10803, 0x309a11130e0571eb1c455840e03998d7c67c45b5492a4551a385),
  (0x8c0e1d6c2d7576a2913a003fa604b895f18a30c578a511815c10803, 0xd7d2c8ac2309942877cbcb),
  (0x11816babb520a291ba273fa604bf15f2704d4628c315e0e41a008, 0x1c071119f2a4951a4184239734308bcc488116c64a1b40970e1427c55b1b0a9f94eaa7d1e686d82c6006002000c004001),
  (0x2bb44a830c093115e0e404003, 0x3068c51262a711e884f81c47ab0030010006001),
  (0x8c0e2dc3b2c576894c097e2e257c9a8c718a30c578a51180e404003, 0x4c5184c7b21841bd0fd116e3bc2832f38e661b43a88d4467c55b2c22a4151a03f002800c004001),
  (0x460716e255eabb5208dd139812fc5c8af93826a31c628c315e0e41a008, 0x1eca2dc6f4bce1e91d453149364b1184c3085cd20c1cd46428012850ef979e3535e69c392203250da0c7427c55b2c216186c2a7553e8f5079a03f0db058c00a006002000c004001),
  (0x8c0e255eabb54ca411ba273025f8b915f2704d4638c51860e41a008, 0x1fa29c46a618418a15090fc87d0efaf4064a13e071045070a36553e80fc00a006002000c004001),
  (0x230aab5204e057039, 0x14f23141ab21f4a8613e07104503be006002000c004001),
  (0x461708a4112a0c3044d4948c51861b810803, 0x2ed575aa7e),
  (0x230ad8552a414528144e830c115f2704d4948c51861b804003, 0x60d4ad9c706765c51a9af4c270aa41df98486281b453c84f8ab60e24b129d43f0006002000c004001),
  (0x230b8b5ae8c4af93a1860840d803, 0xe2210e02baa990883bf),
  (0x230ad8556a41452274186c0c11812be4e09a8c51861b81a008, 0x211cb9a7110c22594c261cf5eaa59067635e2e28d4d79c45c3a88d597a87353870c8122030d55d0c943683cd09604c863a13e2c3956d7a4a6f08b032c3f030f06606d82c6006002000c004001),
  (0x11ba273025109a834, 0x12c46131ab06115803f41de141d7ac3d45e92f4407e7a609929d81961f81878c341985520d706c89f6bca5df29f5766bb026304b064a1b40db06dc2c622853704f8ab6b853ca29b46182cb13983e000a006002000c004001),
  (0x118555a8a41a4e09a8c518615c10803, 0x12c46131ab0c9558013e1de141c00c004),
  (0x8c2e294828a5028dd13a0c3045d4b915f2704d4948c51861b804003, 0x29f063cbd43f30d594ec003),
  (0x8c28dd1395f2884d457834, 0xe2210e02baa990883bf309a59067635e2e28d4d2627513870c74fc245c55c2f647a27aa537af60e6a1843d217346401f81869be4aa41ae331aae837641d1ea04c81561b95df0c0c17c06304baecca9209548801549fe3cd5d813182582e319286d836e1b40b188a14dc13e2c38384ab6b853ca29b46182cb13983e17ae006002000c004001),
  (0x4617c4e31962905148dd139732704d4870af11c22c41803, 0x3710c2d5807fd1e9a4d86a6bc03f08d58b083cd4b1000c004001),
  (0x8c2f89c638b658a414523744e5cc9c13524a438578830b41640d803, 0x1e9a4d0ffa7e809c0ad8d843c054f83b86a6bc03f0961154ca9053a800c004001),
  (0x230be2708b595da2240c4e09a86b0d205407003, 0x2edd54e36215b13ec64a13e1a98018008002),
  (0x11851ba272884d457834, 0x5529a0c56a7e91a829f06a8bc053f2f752681381e88f05548aa03d603c01e27e61ab2f70c28bdb30706202fa00f0df8f6ca4a95e0f2822856290e27b13d49e64fb0d92f6957405a09907083723d405f0c0c74809753aaef8a92992031811c9febb35d80f3412a4c630d04b064a1b40b186d836e2281050b8d4dc13e2c38384ab6b853ca29b46182cb13983e17ae006002000c004001),
  (0xc117e2f831c570a51460d014808, 0x6b89f65520f287e07b65cd20e85f43081b943e21f8004001),
  (0xa9d4828a3682942c808, 0x12bc2b127d86b8aa430d53b000c004001),
  (0x716aa5451351862942b803, 0x3098ef92c4a90),
  (0x4585a489d12138, 0x1afab0825c353),
  (0x1161c3ad257a89cb91712704d4638af11822c12803, 0x7330d926289e63d95d822dc67c1b75ef0d14f547f31bd143d0003211e90f4414814404aa00526cb853ca0dacab65842c32f8899e006002000c004001),
  (0x23038757aaed452273fa5c8b895f2704d4638af11822c12803, 0x19f1cccfc49874c30f597c6964),
  (0x8c0cb15daa844a8890617126a2bc3e803, 0x49a9838f0417d0df8f6c0941e527d13ec7480be0d9011ca9275004baec1262bd70db8f44a1e4ff3d502903683141a88cf86887941860e505c632504aa9c4fca15507d8dac5ec13e070956c1c411454784fcb10006002000c004001)
]
private def learned9 : Array (Nat × Nat) := #[
  (0x1181c5abd576a294223744e6d0c117e2704d4638c315e1f43583404a05004006, 0x6864222a488b6353188af9426aa705488ef077c6135f21c3863a3853f0af843085cd48807e061a0cc1928640aa413e2ad8d8479a1b60d706c82c6006002000c004001),
  (0x7c4e3dc4b2c5b0aed482274484e09a92515e1bc3485905205407003, 0xd0684415a1850fd49864c18f5958434f55093ecec67e2192aa488b6bc048706fc27c3531ea0f34a4a60f0030010004001),
  (0x23744e5109a834, 0xd44fe67aa1e90f45268be55f3862070a00f3f08f6d5201e50450ac49e64f627a93ed7cc3655ef107406c1e95f00f517be1bb02d04c83840ab0dc8c0c17c0975eba9d4748bbe5d9952408ebb004a93fc98c12c0db058c36e1b41140b8c64aa6e09f0384ab65845c29e514da30c16589cc1f0006002000c004001),
  (0x23042b71ce31962843be5cc9f13515e20c0a803, 0xf593088003940ae121e78354807010183aa1b58cd8b0c3521b09998cd0006002000c004001),
  (0xf89962bb514a111b1ef3da77cc11812e64f89c13521c20c0a803, 0x4ac0add2be78f1a5ab11548aa00788d5954cbe95469dcd51c36b09f04f468834508d877c00c004),
  (0x8c2f89c5ad744e7c0f690e, 0x3b98d2554c5c5),
  (0x460856e39c3aa83e07b4ef93e15e20c0a803, 0x4c21ca07ac80015c243cf061c01d5149466c5861a90334cd0006002000c004001),
  (0x44e5109a834, 0x5509e3158a90f1a50ae151cab55f60d306c2beb548055c23a3465f50f5177c0bf0e2070ccce2b233424389ec4f527d92b835c1bf307a1fc2a85522928c084063431870d14236be81d229d4a920475d9aec098c1630db86d8368228192a9b86d836b09f0384ab65865c29e514da30c16589cc1f0006002000c004001),
  (0xaf55dab844a7c4b912918e31414821, 0xa892851fb100232155b9f954e05063f9961cb08586190000c004001),
  (0x1181c7abd576a991c9752e457c9a12921631c628af0dc0a410803, 0xe6e9884980cf95183d628520086c67a153824bca0c3d23f91eb4f38bee18884e556879518e8b2156a13e2c216186ca006002000c004001),
  (0x8c0af55da904728dcef9752e457c9a12921631c628af0dc0a410803, 0x9851eb2000fda31f39907394f8a7d1dd0d4870a27127fafbc27c0e153616194ec006002000c004001),
  (0x71ce29ba357520894ba9722be4a4858c515e1b810803, 0x965388a5687a87bb3e10c8964aa702828cec6f0ab653e161cb08bad18f000c004001),
  (0x89ca2034, 0x7a89593dd9ecc6447fc3fe941cf543d14979e85576bf13ca8c78fccab83ce0c81574bf053b2ecc25e87d09904d061a30e0fc0c3c6200cc2a906b83644f15d8073c7743141388b2060e0e75f682542581b70db058c36822853704f8b0ea6c2ad96101c41145c29e514da30c16589cc1f0006002000c004001),
  (0x46171ed655c9923045d4b914018e3145788d05209410803, 0xf512b27bb3d9a5b45c04b33fe1ff41488b7283943cf54bf21e89e6525e31d3d0971957636b2c39610132006002000c004001),
  (0x46171eaad48a252fc4e09a8c718a30c5782904a0840f803, 0x3d149b1eb0c268b51ab0c943084b30a804f87ea3bd4b6942000c004),
  (0x46171eae512a0c3045d49a9291862bc37003, 0xfd0bd354f8ef477e6120288c517e42cb49b29c41f63d109f156c1c413f3d529c03f0006002000c004001),
  (0x1185c7b59572894ba972288500948af0dc0840f803, 0x3d44b11eecc2635617006115807fc1fa0ef0a0ebf45fa8b217e60a428780fc10abf206587e053e32509f1610b1a13f3d21e514da30c16589cc00a006002000c004001),
  (0x230b8f6b2ae512972288500948af0dc0840f803, 0x17a67e854f89c54e03ba1de0ef477e1cb5fb04f94d85313ca0b2c4e6006002000c004001),
  (0x1185c7a272e451057803, 0xf4525e7aa3d08b20522ba602398ec1883a41d606fca4abf716f23ed5741b909904d006e063166028c59c2cf05207a8c3412c55d8d4ca1e1b41050b8d4dc13e2c3956cb8abf21e6ae14f28a6d18603e000a006002000c004001),
  (0x1c59722682ec1d003, 0x72cf383ba52309804e23ae1d50cd827ca6c298895437e006002000c004001),
  (0x1181c7abb4726c0c11722684a4638c51762bc04003, 0xbef0d913e810a29f292afe46ca1cb0e7a9d877431428409c43680e71bd84f94d855b0711614a62114099045800a006002000c004001),
  (0x23038f5b0b5d5c9752744e06185907a06c04003, 0x1f8d5162b418a13ec9f41b2388815c1c03250da0cf8d06a9209f156c1c4114546211077c006002000c004001),
  (0x70eb615aa8a44e8910f17c2be4e89c0af11807c0d003, 0x261c7acbe24b218442fa8451719c44e1a13e399838000c004),
  (0x8c0e3d6c2b944e890d817e2f85d49c0c51862bc4605907a07c04003, 0x2590c2070d38a8cf14f6ac25f1142951833e5fe06c89f653e0f2873cc0ebfb1b0a9d43d43d4284143c64a1b41bd916d7e479409f156c1c45852988d4c97a006002000c004001),
  (0x1181c5b71572894ba93518e30c5787d07a0cc04003, 0x33e3a82a315203be0d918489f43140fc29c4f2893649881d4a9413e07104507a413f2a9021400a006002000c004001),
  (0x70edc15a97e18e2944603d04a06804003, 0xc2698a0c20f647e88b73dc9ccc3644fb0f28de8c0e584298800c004001),
  (0x1181c7b8b5b0af55ca273605f8be1752704d4638c51862bc2c83d06609404003, 0xd913e8e663143dca9c4778bff19f1fcd7fcbfd1b0a9d52205080dd8c9406e1b40a802ac27c55b2c203882287a45370f3499e006002000c004001),
  (0x8c0e3d139b03045d4b913818e314618af0dc1b004003, 0x3f50cf05a0711343015d5428441df984930ca9222d86c83a035327d0f2951e31413d1f95516a885380f58a145064009fccfc42df16f30006cabfa53b0708c382cc2a72ad44148121bd84b007e08509904bc0a213e225156cb080e22c296182281160fc032c49629f16707a859a1b5051829000a006002000c004001),
  (0x1c7a273044e09a8c70d814c07803, 0xceea480e8175909a84322d8b406a67e35d3290875c63b47d8b8c27c3a40028018008002),
  (0x1c7b2c3d84e01e815, 0x1f8c568a8b27d8c5064a4fa09f0388228006002000c004001),
  (0x4607c4e3da132c5b0b5d139822704d43605907a06c04003, 0x34307405a03ca3f509e9542a8b3f10cf86780e038886c980668302ba1100a213e2ad8388228a9222d8b3836a006002000c004001),
  (0x1c7a272e451057803, 0x9313a80f48f727330d913e867c3143f2a9c551e35360229c1520a881de0efc77c1cb600870819629f2928d946c21bf53b29d5220c022842fe86f6bf855a86ed1f612f05586e45982ce166828c2582e328786d14dc13e2ad8388b0a5312c3045079abf25c29e514da30c16589cc1f0006002000c004001)
]
private def learned10 : Array (Nat × Nat) := #[
  (0x658b495da25444830be1732e04d4578a306605407003, 0x7754370b488ba7e85538d9552078249aaa7d4ec3bd1df8a60c1c61149924d82fa3d100d0b307d07aa0d3892c09212c1698b78f280f833304b54e27e507d8f3520213e07104506bca8f07704fcb10a6f0dc82f036c4c601006f400a006002000c004001),
  (0xe3d1aa273045cc9c12918e30c5786c0a606c0a803, 0xd0c844549116c6a6c0616804d55227605380ef03a091101386f58042711718ee8a4aa7509f29b079a2ce0f503301460a41de8ef800a006002000c004001),
  (0x71eaf51aa27448608b993821631c5786c0a60680a803, 0x4b198442fa5ce14b21252221bd60124387a87630a80b8ca7c14b22d8564a4a13e1e69e546a61ea05e03301460050030010004001),
  (0x1c7b5957a834be1752e031c628af1462381382103e0680a803, 0x1ab25895803d43d229b4f784bd4b68dbc9665481b0a628c2217d1f09db437e52514faa155081121498bcc5bc2f12918c1ca320851ec9ff0fe637a09f0384b084f345a941ca0c939062924000a006002000c004001),
  (0x1c7b5957a89d129822ea4e09a8c718a2bc360530420680a803, 0xb78fe67aa1e90f4526c610169a9c581263b5d323ec5c603709f156cb080e20f5028c148006002000c004001),
  (0x5acaed0610f15e0a013803, 0x12643d13d71eac526519070800c004001),
  (0xe3d5da254185d4b813425243c638bb15e0a010803, 0x3d0aaed25e3651e8a918f5479c16f1f9548aa76130031875c3aa1d686f58162c855a0cd827c5872c329c000a006002000c004001),
  (0x38f44e51057803, 0x12da4b33dd8dec7a895c0de8eb0f847f23ce0b805bc7fc3f9a2d4a0e50606230305304f1183b0298101cf60386b8df20bc6028b6d56a8fb09900dc25e1340dc818c5982ce0f50b3459e0a305201542582e328786d14dc13e536156cb085852c32fc970a7945368c3059627307c0f3400a006002000c004001),
  (0xe3d1397c27031457033, 0x5ce292908c53e29804293cc36474054b0d8467cac03d20b788567f31bd141ca0c92b53883b86a65420de80a46ac1d353ca9d51f62d50e580a87c45cf0dc86d014811701685f570a79418609cc1f00e743e12f45a62e301ba1ec27c55b2c20388a621140ef931800a006002000c004001),
  (0x1181c632c54c55c9a92e, 0x36eaa405fc365),
  (0x10a1f138f718cb16aaa644a888d815726a2bc558770de1b013811, 0x21b8eeaaa722e8a612642d23f4303c95e363467aa488180ee),
  (0x71eaed12a0c36055c638af1561dc3786c04e06c0880f, 0x103519e7b936e9aec5fc7e83d604e05a47a96081f946c8a8f56b92794eca701838b3091c12c53a84f94d8a6e2499248922006002000c004001),
  (0x716ae50620b2ea5105d815, 0x57a52d27e1e90f54006),
  (0x38b5768951120c2ea5c0a213517623c10815, 0x24d29090027e216f8b798241bd28d04c94dc58653683e143a005003000c004001),
  (0x45888aaf5061752e02bc46821, 0x12bd25e7aa3d08b7d0048012c3000c004001),
  (0x460658b595caa24085d4ab81b, 0x8ce3609eb45fca8c),
  (0x1b62bb57089511170, 0xab73f61f94b0e2df16f000c004001),
  (0x8c0e3d12a0c2ea55ca210f1762bc4786c04206c0a80f, 0x103182a7aa60b2a2548850a24d30506c62c86098b40272ab41b2a9c1030a761660b4ca1013209629c46f60a40d38b394dc13e0711614b0c1143ca0b2c1f0006002000c004001),
  (0xe3d12a0c2ae5105786c0a60840a802, 0x99c3560c094b47f02bd27e287459092f2a21e84f487aa16f2ae9576c17148891008e63b60880682d052514f979103088427d0b4c628a7147d84c85c616d0f5029034e2ce53704f8b0e0e22988450f28a6d18603e000a006002000c004001),
  (0xe1d4728144e890fe93e2704d45d88f, 0x126837abe2488a8b9486005),
  (0xe3dc3ad75667bcc11572784e8638a50d809c0a80f, 0x4a754a0d5cd96a8b4250c5033c4fa0338a7cd0476105d0b40276a8e54929b427c0e208a0b38924026453923c932006002000c004001),
  (0xe3dc3ad856689d121822ae4e09a8c70d814c0a802, 0xa943668cf894e84a3f10d5cd0419e545aa4895631427a971c9f40850d18a7ccce5250b585a42d0c1a31db0648b64fd15e94b0cfc6bb33e92b91f64fb454927581c2e3192850c2da2cb275971427c0e10711614a6211405d16f06a61ea0518b3800a006002000c004001),
  (0x71eae513a24360608ba95727031c6286c0a60840a802, 0xcfc2fc5172b097c463b45385a0a4a29f14c0214a144f554613f45fcc1b4548af46c279529629d45b68fb253054156a2e30b693acb8a1590a584bc27c5312c30d4c22c2cd052015000a006002000c004001),
  (0xe3dc3ad844e890c11572704a46386c0a60a40a802, 0x5f867d3f52a385a076114f93e8628aa15459f885fcc1b183927521c4f10b6971495cc0e5492a2027c0e15360388a621141a987a81462ce04393d49ec006002000c004001),
  (0x1c7a274486c0c115727031c6286c0a60840a802, 0xa423f112690022df1a8b070c768a70b4149453e79514c0214522c1d1b093acb8aa7516da3ec94c1501662ad45c616d0ac852c25812f09904f8a625861a9845859a0a4167015000a006002000c004001),
  (0x1099c63876cc55c4788a, 0x5259aec5fc7fd2c2000c004001),
  (0x21338f718d99aaaab508894df9752ae4e09a8c517623c1081b, 0x158035651694b8f7696d2598d8583e49e),
  (0x1c7b866aaa10df97518a2bc46821, 0x25b4f764b04ac92ccf66361),
  (0xe3d13944, 0xfe436553b1420ffa1436109e70590c2031d92405c07fc24e05a0a4a29f3d20b7810a2913f98de89e68b548e941ca0ca8425401d9830c1e0b685882ccc0d60723ec06e1340dc84c85981ea0520b3c1462ce0960b8c0a250f53704f8ab65842c294c570abf23ca29b46182cb13983e000a006002000c004001),
  (0x23042b716b2d64aa94728dcc00c517623c36008, 0xd72a4124e85b42ce3aa13029189341bd28c8a4c9e21b339faa28a147ed400014466c13e070a9b0ab65312c306d400a006002000c004001),
  (0x8c0e2d6cacb592aa54823946e5c0a00c517623c36008, 0x1dd05884e24f14c9072c522a7c16eb08d4fa13e53614c400a006002000c004001),
  (0x46071ce255323946e89d1117c2e04e0638c51861b019808, 0x18412c43be1ea05889ea29829103c152063b183a1ed8482d328b23ec1f0a7928401545c655f3f71f846c805109f156c1c41141b28e142c22ff19f86e436c006002000c004001)
]
private def learned11 : Array (Nat × Nat) := #[
  (0x5a6a29189fe2be2301981a, 0x4b21840e1a715),
  (0x46171cb4d532905148dcb815f2702301981a, 0x1f985b8ab853e1f84676c2653d872cb0e0e2298800c004001),
  (0x46171ce1d6bad354ca411ba273045c09c1351860cc0a008, 0x15ce2210e4220ced54c45c3f08d581e2aa41dfb09d2204b01e72f483f01430289548ab65850a586d835c1b20b1000c004001),
  (0x230b8b70eb5d5eab946e6089f13a27031c6188e04e06c0a803, 0x1f9c56ca9e3610c503844fa0658a7ca4a1bf3b693ec64aaa455304f81c41141d20efd088006002000c004001),
  (0x8c2e2dc3ad75728bcc115727c4e8638951140a40a802, 0x84a0cf0c509f429f3b09a2495616f35f8439548aa609f045121c4f60030010004001),
  (0x46171ce2dc3ad757aae555a373fc6c0c113e27031c6188e04e06c0a808, 0x168292a29c53e298042b0a8d141666148bed1527e1183aae027c587276117000a006002000c004001),
  (0x1185c73875aeaf55ca3744e7f8d818227031c6188e04e06c0a808, 0x4f614c2a912b80f10780d598564b0183850c27c5850a592b805a006002000c004001),
  (0x1185c4aa95204d41981a, 0x4b10f50c2087b169a9e42da13e07114c4228006002000c004001),
  (0x8c2b4d55a905146c0c113811c0a01381a, 0x10925ce22e05f46ac61107814945c60a30f503b52c895c14f84f8dce29614b8a6010a0050030010004001),
  (0x8c2e39c3ad75a6aed5329046e89cd81822e04e0638c311c14c19808, 0x29f30394943ca1bf3b91d8d21cc2e1ea04383be34e2a0150cfc235661680982da1cf61613ed85063b16f0c1c5c632553d850d57413e2c38388b0a5310a584c822c006002000c004001),
  (0x46171ce1dabab946e89cc117c2ea5c09c1292163146188f0660a404003, 0x1e557e22dc3f32ae0f3891025721f02fa3df06615494ec1ae0d92eb4a102e327880dc28605109f161d4d855b2c2821836c006002000c004001),
  (0x1185c4b575aeaa55329051c8dd1397021e0cc1401a, 0xa783f58b445c07c43e10a512b85190de8ea84c0ab65d11e554f89621ea0b70c2087b3f30b4d570a790b68cd827c5870708388a621142630a4400a006002000c004001),
  (0x46171ce1d139b03044e0628c311e1b00d008, 0x2d23f39ac14b2a601d7a10c37a9112a191706ac79c6188a6186052e53b2eb45bc8fb0a6074059850855d0b8c6f014301505b439612c0dc814426413e2c3956cb0858529884581482cf166828c3d4228167073c00a006002000c004001),
  (0x230b8e572aad541fc3045d49f13811e1b00d808, 0x2964fce2d23580740bac84d5300ebd08616633f23ed1521bd1718bec9d845c48886e427c7e11ab1e7059a0a30028018008002),
  (0x8c2e39c4ad7556a40fe1b03044f89c08f0d80a00d808, 0xf842e03f5a9e05a27c44761a0945e67d55b0bec2cc40e3caa9f077481816e09c45a67e6516a9e5570c3329729d85bc8fb1662ae85c649d09606e426413e2c383854d80e208a04581482cf166828c34e2ce14c0a4400a006002000c004001),
  (0xe39c3a273606089c0c718a30c36008, 0x3ba0b109c49e299261a018c95c02d61928b985e52e6128d794ecbad53829bd1f614c2840b30a0a0551718de028612c09786e40a213e536156cb0858508b029059a0a30f508a059c006002000c004001),
  (0x8c2e39c32d7556a40fe1b03044f89c13417a1b00d808, 0x3f5aad94f02d11701ef4f76c3433e8becf2aa7c14893c42c41661dd0b704e230724e9f9027c587070a9b14ea0a41678b3400a006002000c004001),
  (0x230b8e70caacd818227c4e09a0c517a1b00d808, 0xd90fe87ff3d81e545c02dc3ff1fd4a1250861b0a44a004f11af058975aa705378ee85985051388b2060e37809604d025e05109f29b0ab65842c284581482cf16688a000a006002000c004001),
  (0x230b745aeb5554a274005009c13517623c0d808, 0xa4d33f22a481201317e8d815823fe27f010430235426728749f81ff15e85882cc52c516ae4800a006),
  (0x1519b03040a013802, 0x168292925053e2980428014004001),
  (0x1c42d75526c0c113e2704d46386c0c009c04002, 0x2fd33e9fa4f7a2d13b08a7c9f47bf18a0d51540a7653ca9f921c4f627a30e4fea2cc09784b027c0e22c284501e02cd08b05882cc006002000c004001),
  (0x1185c42d75aa89d001b03044e09a8c71861b00d808, 0x36470c27d0cf453e7e93de94945a21bf3431d8cf7e1d01e5022062827a1498d514eca793de29f80aeaa01d20ef47823bf61d1464c76c3816e03c0fea8fb166018c9fe05517192746ac12f0dc84b095c05109f0384ab60e22c284502a014c0520b3c59a0a308b00b436a006002000c004001),
  (0x230be26e8aa54828a50289d1220c30457c9c1352523146187d0dc1b004003, 0x38e0cf4fd231253c04ed7a895b55029d859c003),
  (0x1185c7374520a2940a273044e09a92918a30c3e86c03605004003, 0x1c440ae10e4220ced54c45c3f08d59878a7e0a6141575a3782a90144ab658416686b83641b51df800c004001),
  (0x230be2716aed55a7121c06c07003, 0x3846c23b9211154c45c),
  (0x46171ce11ba290514a05139822704d4948c718a30c3e86c05206c04003, 0x2f00c1c17d1f429f01781bf2928a7c9f42d318a29e46acc3e15b24389f6c3d1d2011d75a7a31960ba85b83cd028aa9027c55b07104505a415d53a82901461ea16700b436a3be1df8eec00a006002000c004001),
  (0x1185f138e712dd15daa954ca411215726a1b018802, 0x276a781689fa45fa2fb34a23b8bc840e40c0b4d4f213e0710451540006002000c004001),
  (0x46171ce25c32273044e09a92918e3146187d0d80a40d808, 0x8ed2070c64b8e81727d068c53e68a3b91dc05f6aa63f08d598804f627da4382cc16261fa9ec61635e488a9bc95ca7e169141575a04709c0c946f07e4028a9d427c55b2c203882284b00d3a9d859a2ce0da953805a006002000c004001),
  (0x8c2b5d55a9044e4f49c031, 0x10302d353c8d588124ec09f0388228006002000c004001),
  (0xaa54728a26a43c51853, 0x31da57145a0f0),
  (0xe19512354485f09f13c27443c5183a06609c0d815, 0xf0490f15e1b0cc1c8440b406fd14e17d2e721245bcaba099029059c79403903c14dc0663ca84286c26e81488db0b0ea7f263243800a006002000c004001),
  (0x8c2e39139b03044e0638c51861b00d808, 0xc3351718ed88857e22e0d598862dc2929f9053ea7e62129d45302130428a44a5c4b02843105876c3715e94b095c35e5378b7975a8fb0a61414376aba1660b8c6f01b905584c825805109f161cab658461a869c59a0a316707a822c22805200b400a006002000c004001)
]
private def learned12 : Array (Nat × Nat) := #[
  (0x8c2e2d3a93a1761ac07803, 0x35829810863af),
  (0x46171ce1955aa83606089c10f18a1b00d008, 0x6104b21c54e1a1b248730b92221bd62329ed22035e1691e714de1382580b791f65050e803f14fe1df55d0b8c6f002a0b6872c6761502a01170a861b9099014427c5872ad96101c45313f08d5839e2cd0518b383d4116114029000a006002000c004001),
  (0x230b8e70cd5d6baa952089cc91822804d4878c50c80cc0d008, 0x5c07bb3ff12c07aa95c43d98f05a61d05c923ed4f202a0b6872c5d41b905204f81c45852988450268a7505183c098c006002000c004001),
  (0x8c2e39c33575aeaa51ca27324608be13826a43c638c506609c0d008, 0x1b24871c3452e98b1ed0f3406a61143e05f47c433d1b02b04fea50928431209785161aa03b80c42e328c80dc2da0510dda5714e42f609f0384ab6585298afc81560f028d9484a3a006002000c004001),
  (0xe39c53886b2d5d1ca1e2ea5c8b815f2684a4858c515e1b810803, 0x2e05d89ff8a12bf15381e547a250516e0de0fea5842c2800c004001),
  (0xe39c53866b2d5d1ca3743c5d4b81402684a4858c515e05004003, 0xf2abf116e1f914ea5086250144df25522ad86d835c1b2003000c004001),
  (0x46171ce19abaa946e89cc91822f85c09c12921e42c638c506609c0d008, 0x9591ea1ed4f78b94149a4398960631e68f450f62d3164039ca42c4947daeb40aa2e355c14646f016d0e5814427c587070956cb080e2298845026812f0dc86d80cc006002000c004001),
  (0x46171ce19139b03044e0878c718a1b00d008, 0x1744a7c16e1f914ea0c61302e4875a3aa31e06f5898c475d6a3ec59814c0e80b8c25837801505b43960510dc8cd827c55b2c214c439e11616688a01480a316787a800a006002000c004001),
  (0x46171cdd1abab95208d4c11752684a4858c50660a410803, 0x5f8aae0f2a79c066154835c1b243d93c45a630707384f8b0ea6c071045071a006002000c004001),
  (0x8c2e39c3373552a411a9923045009a90e18a0cc0d008, 0x5c07bb3ff12c07aa96230821ec5a613453c85b43960a416784f81c4585298845098c006002000c004001),
  (0x1185c738652089cc9182270438858c50d80a40d008, 0x2590c2070d38a86c89f61e53038a7cee07721ea05403be5402a18d5989e5161aa29f9156c4e19da9f05bcc4253daeb434e35e5378b302985051690b700aa90155d04b06f016d0e58cb05d41383f2014437213201b84f8b0e55b2c20388a62a7516688a01480a31678b383d4006002000c004001),
  (0x1185c72273606089c0c718a30c36008, 0x131670d19e8d8158235449b24417622e03ff0f6806a3d11e7184d0fc1841fa832caa42dc0d706c8fea4f428495380eec5001b0a6189aa700e785b4396c455378b302985050960c946f012f02884d006e13e2ad9610b0a53108b30d459a2280520b3c3d4006002000c004001),
  (0x113944, 0x14214ea37b1b0b14586a50f0da2fc970ac222ad9614f28a6d1860b2c4e60f8003000c004001),
  (0x11816ca34324608a013826a3141e821, 0x4b118487a83be0b12a416f487d27d0d94628a7653c8c34a9c12f3f084b06f630c18707e027c0e22c28450132552042815000a006002000c004001),
  (0x8c0cb154a905146d09a81a, 0x17c01c35b102fc74851934d18f079c3851a92e490fe1ce0aca3f11f22023cd0dbc3a2a761a29e50f30c521860b2c2da02a1b2a0301fa3251b584f81c25315480500b12006002000c004001),
  (0x8c0e39482342884d45782903403804003, 0x5f6070c36e667307943c5642031668d14fc2c5427a93ec35cc530318f387a87a530d04b036837b0e6082864aa6e09f156cb0a5311b08d494ea34e3ca1e614dac521860b2c1f0006002000c004001),
  (0x46071ce1d5414415e03804003, 0x17d81c33338f385647a527d82f436e1ae0e0183ca1e552292880c59a30e1a29f8464a13e1c28d48f28798536b14800a006002000c004001),
  (0x23038e5208d0a213521c2bc04003, 0xbe0e11e697c03451b2a0315203be62ab1587a83a42a484b02863251220a614dc36b09f0384b0a36153a9e514dac5218609cc1f0006002000c004001),
  (0xaa54828a3044d487803, 0xf04ae18f17248fc0e88f284f479862929e41fa13e0710450280006002000c004001),
  (0x46071ca411a14426a2bc04003, 0x5219cd92203ce3d28a48c780471d70e918ac1b747e143c4ea2cd3f0b1618ae3d40da050cab65851b08d494ea34e3ca29b4618005003000c004001),
  (0x8c0e39482342884d404003, 0x13d435c6e72a907a83f087b43eae495202d318a23f06caa790e8a9d8fc202a101080c05a87f62c84b14dc13e07114c422834e3ca1e614dac5218609cc1f0006002000c004001),
  (0x1181c72902884d404003, 0x36554829d8fc22cc166943c36c3be04a872cf32c5a09629b827c55b2988e14f28a6d62909cc1f0006002000c004001),
  (0x23038e5205109a808, 0x63b612146499429301e93d45d6a902c90d94280a760979f84f3417e1660b341480a547d943c0101640b185898b612c171a9b827c0e108a8e145fe33f3ca1e614dac521860b2c1f0006002000c004001),
  (0x4605b2b3d54a9046e5109a809, 0x9693824991f6ad891f288213a08082ec552186a9d86cab7a25c0860a360be1201188a92b7c09784b0286228192a9b827c0e12c28d856faa753cd1e514dac521860b2c1f0006002000c004001),
  (0x8c0b6567aa95205109a809, 0xa9024918f02d09925b493291f2882292a0304ea2031870d156f8c5d1140dad6fa1403ca0c30596006002000c004001),
  (0x23038e5085009e13517a23c17009, 0xb6c45485c02da46c1c3884ca62992002800c004001),
  (0x23042b71ce2d4217f2884d45e8ab0d608007809, 0x35722a13c878324605c042c6384000e9009030831e1b9cdfac5f62f122081409b1141e94914051111050caa455b2c296186c23851a9032cf2830c16592ad1f263a003000c004001),
  (0x856e1d67aa83ba5105586b07805007809, 0x2790d5c48c40009851506fb2441028f4a78305e96186aca6d47c8858c70005003000c004001),
  (0x8c0e39542842884d407809, 0x317c91040a3f70b24ebc6e723491898c217023a8e358c081a255a3e531a55212d86ac4ea2cd1870d149327e119284f94d83611c28d486ac7945368c30596006002000c004001),
  (0x46071ca40a2135, 0x16c49921ca884c2d002063123e4a4a2751871f858bcc5c09629b827c3851a929d4f28a6d16583e000a006002000c004001),
  (0x8c2e38a213511e0a407009, 0x3950b423e4a4a2751871f84a3634e3cc88848ea086536156cf28a6d629264837a005003000c004001),
  (0x71caa0a214102803804802, 0x9fe2213861e64f4e33b1a71220fc28f81870c940a052509f0384ab63493ca1e614dac520b585a02d2006002000c004001)
]
private def learned13 : Array (Nat × Nat) := #[
  (0xe395414428205007009, 0xfc234e13a9e651f22211ca8e358ca55b3ca29b58a42cb003000c004001),
  (0x230b8e550510a008e05209c10009, 0xae81a32ae8f4e3091129bf4df863a18109d4fc234e1af1e6425c51911084fc6de587070956c6923563ca1e614dac521860b2c4e6006002000c004001),
  (0x8c2e395414411c05007009, 0x6767e138f0c380a05250b585a071ac676331e514dac52165884c37a005003000c004001),
  (0x230aa95208dd131f03685009a8c504205007009, 0x3f48cf54ec71e1868c48fc8050292aa9154016b0b403c54ea47a1c6800c004001),
  (0x230aa95208dca214026a05007009, 0x140e2383f48e647289c20b4122ca4a7ff06604dc6a031e182ab74e3e79911208858d230109704bc258ab809fa9b8a322f609f161c1c255b2c29e68f28798536b1485960f811d86f400a006002000c004001),
  (0x461552a40a214026a05007009, 0x18e8dfa38d18405a15c052513a8c398d432509f1e514da2cb4c9084c00a006002000c004001),
  (0xe394814426a05007009, 0x9c3a08f747c92218d631453c85018d0c6409f0388228794631884c00a006002000c004001),
  (0x2ab2885044a809, 0x4ba0bd08907d479a44009d43a005547c8384ab61143ca31484e6488003000c004001),
  (0x8c2aa54a28446e8d0a214026a05007809, 0x4e0922cffe7e909b89786a07e438eaa9154025a10c124c93212e09602f848032509fa9b8a9213e07096141e279a536b1486180f811d884c00a006002000c004001),
  (0x8c2aa54814426a05007809, 0x8ea3c789855c040e3de8d2d5880bf5522a8043249337d9be903463c31c096c3562751a231b81d60e33cc82f042a552125a64892cc6d18a09e8932a7919295246d613e070838822a11407885014ea7943cc29b58a430c165884c00a006002000c004001),
  (0x8c2e2d68a36304508a00c711c1600a00f, 0x22114cc672051dccf10aa610c924c35cab837d2068c785c62a90dacb0e25b0d589d468630e061084c00a006002000c004001),
  (0x230b8e550a48a214026a05007809, 0x8483a288a4e705b7180229824040a22e0490f4631312f9f9d53c31424b0930aa401010a85e417822155312e0e3c799249886032633b1a70900ed87203f09e698e009331e92189322841718c94a9213e070956c1c41141a48d58f28798536b1486189920fa884c00a006002000c004001),
  (0x8c2e39542372885040a00f, 0x153c3143f3925862624c3d1954899421544082f02e4799037924c7484991a702f8480284192952427c0e107104506ac7e13cd1e614dac52186084c00a006002000c004001),
  (0x1c72902884d40a009, 0x75512f84e157c7fb42a0fb02ec4b8230086468c0bf3d31e9c9948822a90c0840630e63931c46acc6f24cb1b01d43252a48db027c0e10720454692a756319e50f30a6d629084c00a006002000c004001),
  (0x8c2e39542372be5109f862, 0x3861e9c6765431a49f846ac798536b148006001),
  (0x230b8e5208dcaf94427e1881c803, 0x10fa3141e729e4280c7409f0388228006002000c004001),
  (0x38e5205109a814, 0x1dfaa803967e93cc8cf463c7e655c1f8467671e031b1d54ec30d18703306241f927f9548c341b40d9058835cc7309608294dc13e2c38384ab65316319e50f30a6d62909cc1f0006002000c004001),
  (0x71caa5482372884d404002, 0x8c40e3dea05c06667d34b8bf4fd21a355002f89ec5491489e645b87e653b0b3093a02d27d84b01482d10b6aae064aa6e28784f8b0e0e12988500f34c633ca1e614dac5218609cc1f01660b1858800a006002000c004001),
  (0x71caa5482372f85109a808, 0xf557c07ff3f484dc56a3503f21a6079c87c0be8f6d54879955002f09ec1e50e106fc5260be1d21464c78b922928a7c3a04fa1e50c504f40f153cb1dc9f612e09623ec5c632509fa9b827c0e10711614228c760a029d4f341b96319e514dac5218603e000a006002000c004001),
  (0xaa4c113518e3140a809, 0xa2d2359b9d31a2285be9188004001),
  (0x1c72a95208dca2135, 0x9727f86d18f0c79070956d8ec79a3ca31486182cb003000c004001),
  (0x1185f138b2fc5c8a206c04e06c0a803, 0x84422e1e8cd842d215b1f9d53c31427d0a7ca4a4fb0e106fc64a3a409f0388228aa63ca29b4618006002000c004001),
  (0x38e5208dca2135, 0x67d3d3950cd2e16663d943c36c0be24e811c9ec4622a482541781cb1108a44f322fb1a71f846acc7a070956ca62c761a49e68f30a6d6290c318c6005003000c004001),
  (0x8c2b4d68a362884d40a802, 0x8a53968d1957414813922a48147a753009046ac48e3af1d7545a23637389b08d246b243118893a1630b405b5034ac74c6943ca4a2e309f161c1c2a6c29886ac59a30e3ca29b4618006002000c004001),
  (0x8c2e2cc117b2844f89d13517623c46003, 0x5301acd0863461d7aae837a2ca2c3a444ebc005003000c004001),
  (0x461716b45559822fe5ec9a8c70da1ac0a803, 0x1dcd54c1c31d224389ec63c373b1f922066722e14b4a861b41c3956d31a8fc003000c004001),
  (0x8c2e354217f15e1682c803, 0x3720ad827085155f1fec8c03d01b6199c00c004),
  (0x3022ec32803, 0x37a5191d58384eba005003000c004001),
  (0x8c2b44bf97b2884d43686b0c80980a803, 0xa2d1ab31fcf4e3ad3ca29b46188fc31e090437a005003000c004001),
  (0x8c2b45552843025fca20af0c816807003, 0xc801a31e983860bf3d39e5000c003),
  (0x71ca40a2135, 0x2ef07a8bea1a32a8121c1571ab31fc9ec4f505f9b9c3869113338f3990660f1d23208552c813cc8b0c12a4ff0ed86dc36c1b41e60e1d8fa8fc43fa634a1e55215909d44062cd18713ed8f8c7663184d45083251b604f81c255b1a4a9d4f28798536b148618006002000c004001),
  (0x461714dd4d818e2d02bc14027, 0x95c3e212c06962943cc3148feaab928c94781e40c12c383854d85851b88a64530296002000c004001)
]
private def learned14 : Array (Nat × Nat) := #[
  (0x118568aab552a10bf94426819013803, 0x1ed8696a0b56202c140e2384de8e5072e3990d713c590a0bf0e1999ccca3ce47ca1fc4ea2031a203b460eab83cd154874836b17b04f8b0ea6c05f032cf287986290c301f0006002000c004001),
  (0x230ad15087bca213e26819014803, 0x160a0b3db0d2d588a0711c26f47283971cc86b8aa43441871e6839c69a47c87407943ba27889e84e23070738dac5ec13e53603882287943cc3148f3c006002000c004001),
  (0x4615a2a10f794426819014803, 0xaa41ae0fc00910fa3ce643a3e43a03ca2788c504f430707384f94d80e208a1e9cf28006002000c004001),
  (0x1185c72903de51032003, 0xb8e48789807543af0deb21836c1b41e70e1d0fe98d287880c59a2b23cd13ec530293109b2211f81d00e78f295703ba13d1e9cf3c271183839c64a33609f161d4d855b0710450692c8453a9e50f30a6d62903e000a006002000c004001),
  (0x38b5522ec07803, 0x1300ea948c33609f0eb800c004),
  (0x118167aab552638a20bb16a19014003, 0x2608e463d64001f201e429933286f479c1b75b4b2290fe50f406080c59a3453cd0dacf285866290a4c00a006002000c004001),
  (0xaacf79441321b80d003, 0x309014850f0dbafc036438d1838bfc67e7e61123211912a7638f95380c67f555a8f38c385491869f8425e79a18f0c7426479943ea3dd0244fa04284b061c0cc187872c3f224c150082839ea6e09f1e508940e12c294c4b0c1143cc29b58a430c16583e000a006002000c004001),
  (0x1c72903de51032003, 0x3455b4203079cb690120e3435c4f164583b46a05521a9058467ec8c6448d391f88f93cc87403963ca1dd0c504f47a73cf09c460e0e75370dac27c7945360388a621141a4b210f30a6d6290b2c1f0006002000c004001),
  (0x46c7b8c10c516a1900a003, 0x1bf044a3951c686b8aa43021870018004001),
  (0x2d1552a111ca243dc6089a12718a19004803, 0x5039fa53842381828d415bab691cc8890f34c8e1cb9e658a48f82a5870c18248e1ca0c1c64a0481108bd827ca6c2ad8500b120bf14a090471a006002000c004001),
  (0x38e52051032003, 0xc24052143c36ebf017f8cfd5700633f30f394ec87d18f0c343f00cc2a906c83681ae6479fb8fc234e3cc873c3963ba0a40c0c25e79a64709c49e2294646a3f11f21d01e50c0462827a0960c1c26a0e709fa9b827c7942c3a9b0ab60e22988450692c8453a9e614dac521860b2c1f0006002000c004001),
  (0x71ca40a2003, 0x7e9163296c6a07e6515b228fc22c216193fc3683873b58af44c034e1d78eb47563aa3cc86f44262916409464a92c9047e074079427a096039d4dc33609f1e501c255b0710451908a6d62903e000a006002000c004001),
  (0xe294823728823c04002, 0x3f30b714ec799166029052212c537143c9e213e3ca29b18a40f80b1858800a006002000c004001),
  (0x1c529046e5109a002, 0x16feac7235884ca9224024705a0a4a0cc18f2b740201f511db1b42f498d25d1e64450224113888490447564909ac5a627a09784b059030724e839c2da13f53704f8f280e1536156c1c453108a0dc4f34a6d62903e000a006002000c004001),
  (0x1c5290448648c11382684345e8b51560a00d809, 0x5bfab1c59ac9324403f48d63871b8884c00a004),
  (0x38a5205109a002, 0xf889be1f68d2cfeaab907909142ec24137c12d0a92c941139bf448847524412382c616840d23e510498d2879548a4a2c818386ac4ea2031668d1061c16d09fa9b827c7942c383854d8585298b24c6e2798536b1481f0006002000c004001),
  (0x71ce2d1b1442680a404802, 0x2788d567c81a92ae0f3c170246200068a0f21229bf4df04ca3d3890491c168255a3e51045251640c1c4ea203187152427c7942c383854d85861a49e618a4006002000c004001),
  (0x38e52051014809, 0x40a01980416d002347b8d402d017a0b08cfc91c4ba55c1fb84802243f084bcf3431464b039c69c79911080b48ea5490b6b25459030753704f8b0e0e1536156c1c453108a3245908a6d62909cc1f0006002000c004001),
  (0x71ca40a2009, 0x2dac5282953ae89b0fc2a4664a8add58e46c23491a0426c971a72634f32228110814493a4750b68b2066c13e3ca03854d855b298b245908798536b14800a006002000c004001),
  (0xe3948144, 0x30905fe33f55c1328fc2c932f9865ca327ee14984bcf342db3cc8b3414829147d943c9e21640b180202c430764c32459082e353704f8f28587070a9b14dac5216583e000a006002000c004001),
  (0x38f46e51014008, 0x2970fd47e3162a90075c2c23b5898075e3ab1d501342c698d28782905b634f0deaad49fe51909784b03682935371e6466c13e3ca0384ab65863cd29b58a40f81098a4400a006002000c004001),
  (0x4605509cd1c1ef3025d4b49442682ec57803, 0x3af5b589807541bd3328f3cf6e34c08eab7068633609f1e5190279a3cc29b58a40050030010006001),
  (0x23038b470604a21341762bc14003, 0x33286f479cc8a0a0326c5320f248906d12cc3871ea263459037b14a0a5459a3431b584f8f2855b2c2b204f34c521098a4400a006002000c004001),
  (0x1181c5a732884fc57803, 0xdb0e34a1e0951108b40f481351a89fc4fe0c9953a84c80ee11d1ea0d306f6a6e3db9e50ab65853cc0b2c4e60f81e78f3879a006002000c004001),
  (0x71e51014008, 0x244059275e1d586f5222c9d14ab2719022c327f858d1f887f373943cb8cab513a880c59a34364d056436836f1b59e501c255b2c3314800a006002000c004001),
  (0x46071eb654223846c7c0ef9823024f89c0c705205407003, 0x90f3c60ae0cd060f5508c1c9e234c08eab1427a34a54702fc3881c33338ac89f632628c8dac27c0e1536080c22c4f627a86f400a006002000c004001),
  (0x1181c7a8447051004003, 0x1c434e8300f6e34c08e8ad027a13555e1fc479ec9f0db93ed0a21ae43f943caa43a4181080c59a30e22f011c25e35819286d14dc5491b584f8f280e12ad9e614dac5218603e193c006002000c004001),
  (0x8c0e3d4214427e2bc04003, 0x1e906a20953f806d826450f1818b40f341351a19fc4a92ab52c59e501c255b2c31e6079a3cf1e73279940006002000c004001),
  (0xb60a20ae, 0x4120443cc872c05a794298b1484e687f003000c004001),
  (0x11816c2bb5088d0f61b42804e0638af0b20a404003, 0x4c18f585627ea5508c1d0044b409a9f8c3ca2b427b13ec35c3253339be427ca6c2c3328469e31d1a7026410e006002000c004001),
  (0x23038f50851004003, 0x2fe95427ea19e1c783644fa14f949437e314545aa2077e3be3f18b305a050f0db02541781cb3ccb28c0c630334c32843840be3cd0d0d944ab5650187074804730d04b036820a537152427c794070956c1c45312c30450f30a6d6290c3059627307c327800a006002000c004001),
  (0x38f50851004003, 0x6e615b04e157e7fb1e81a603843a405f011ca92c9e15a13ec35c5521889e690e41351a1b2888c2abb2e332903683251b78dac27c7942c38384ab6798536b148618006002000c004001)
]
private def learned15 : Array (Nat × Nat) := #[
  (0x71ea10a2008, 0x152267e24f8bf0fd4aa154413d89ea2cc18392d052279916daad42ee1353f184bc9f612c1680b3414816d192a9b8a1e16209f1e514d85312c31e614dac5218603e02cc163004329400a006002000c004001),
  (0x1c7ad828805404802, 0xa5c3f51f8c4dc76b52009ac8d8469563a6341482db1a78a4cf322b73cd127452212c2340d0c2da4625370cd827c79407094c54dac5218603e000a006002000c004001),
  (0x38f28805404802, 0x1152b6b2059edc69811d56284f4694a8e523031c5282953ae89c8ebc46c56389b08d281a373a6343562cd097971956aca72310adc93a15923405b46dea6e1b58cd827c79407094c4b0c7986290c301f0006002000c004001),
  (0x116dc7b8568eb5cf79822fe4d4638ab0de1ac0a00f, 0x102d6bc6fb31c0868df441e0c615491f22130028018004001),
  (0x38f70ad196c9ed2882cc1e014, 0xe448540bb12e04340c03db917864a5491b584f81c2abc536884c00a006002000c004001),
  (0xe3d6cad02fe510598ab0de1ac0a00f, 0x1e42454c9923860eca937c107995434c08eab1469413d12e84bc9323042b6971956a3251b7a9b83185491b584f8f280e15361618f30a6d62903e0aa4a1747c884c00a006002000c004001),
  (0x38f508604a2002, 0x1e499312298f0924a8e05f8864df46f820f1fc426acab40d063035625b24c95242d021347ca208adaab52a914959502751018d0c61c3251b584f8f280e12c33298f34a6d6290c3000a006002000c004001),
  (0xe3da3a263e07bc638a50b609c0a00f, 0xfac2ec71d2a90974622a8e44085c80de0be14232b14da54953a84f81c24b81d2123c426492248926400a006002000c004001),
  (0x38f68eb60f79440b609c04802, 0x5509fa8590a8819e11d48f447938f08849107993d39f8c63a30d18883311f005029285a42d616865684b064aa6e09f1e514d855b3cc29b58a430c16583e1950006002000c004001),
  (0x68ab60f714402803804802, 0xb215427ea5440cf0e1847523d11e49740211109e6463a30d0960330608a6e0281494a3213e3ca03854d855b6290b2c1f016b0b406f400a006002000c004001),
  (0x38f68ea10a2002, 0x4f19fa89188021a7aa844767991f582f02ec2152a9092c92c3145458c1c4b44932491239102172037926595e7e309a8c1195cab50978c0897021805f0900a9221309632a050832553704f8f280e15360388b0c11465632994dac5218603e000a006002000c004001),
  (0x71ea10a2002, 0x75712fa1cc270abf2309fec6a27a405e0fb091071d10a9fc02ec13225c09704300be2a4884d950cac12e92642d00232a914951f231113c04d4fe2cb01928dbd4dc13e070b298f30a6d62903e000a006002000c004001),
  (0x38f5b051004803, 0x4f41f8d690abb09a8c10e3e39853a826c72a39747c070874809605f09006025491098e1c44898d3cd08a02583434088c9471aa6e09f1e50894587070a9b58a430c16583e000a006002000c004001),
  (0x148144, 0xb48180a6486106fd31d0e34a92395109a3e470e2754c684bc4505c655aa045964ca665884b1932a6e1b584f8f2844a07096194eaa6d16583e000a006002000c004001),
  (0x71eb654899230431c628c3, 0x1c385b43682134c69298a1054e1668dec25e5c655a8dacab6585298961800a006002000c004001),
  (0x2d55a251014003, 0x5ca244479c3d143f9b9c4062cd3d39e6852829328c86f475a1b41cba3f11f21d001503181363bd14c1e501c255b298b2cd8a430c16589cc1f0005003000c004001),
  (0x5aab44a2003, 0x3fa84bc63c30e066154835c39747c9e643a01cb01513d0a9c3bd65a826d4dc7942c294c5966c521860b2c4e60f8003000c004001),
  (0x51004002, 0x7991a81ffca1229127a1fd426e12f1688b3498212e09fa9b80a250f0bd1e60f2855b2c2a9b5966c521860b2c1f01630b1002000a006002000c004001),
  (0x8dca2002, 0xdc4a304880321c7867a7ff24584dc62405047c14942d61690b4124448079a4e4152442646b4c688a00a247865b8decfea4a609785b425c32506304fc136a6e09f1e60f280e12ad9614a62a6d659b1486182cb13983e000a006002000c004001),
  (0x1c7144, 0x9141e46f837e9220f4e2412a498e842647823592442c616847ca634a1e7f529289d459a344187129997016d65b0d2418c7981bc1e501c25842c294c5966c521860b2c4e6005003000c004001),
  (0x144, 0x1964ca509b2aec6f63d465c328825c34365a1e5027e07753729b5972cb36290c3059627307c161cb0a006002000c004001),
  (0x11854898218e31410803, 0x3de0f126353901ea28c00dc2f406444a81547ae3712ad83080a8967281026400acba002000c004001),
  (0x230b86522608be0c71860e819803, 0x17521f14fe0342bf05f47ae3712e725a8a3c4220de8ead1f81d001514c41860c21dd81c800acba002000c004001),
  (0x1185c329130431c04003, 0x1b895f8880a7f2eb0ba83a090148232f0a4a29f0dc82141461ea043a6419761b42ad830c00acba002000c004001),
  (0x29130431c04803, 0x12595480ca5d24828740a3037b1b8a3e539054e2a590cc72a1e204c8f7932098d1142044894585061001c00acba002000c004001),
  (0x46152260863803, 0x65e850cb0a57965f000c004001),
  (0x52260863803, 0x2e75391fc421c3852911fb86e236f28f1474a3e87c0de8f502fa3ab03b84bcbae8fc4820b341461ea0e82640bac50822206d06f6cbe65f956cb0a116061830800acba002000c004001),
  (0x38f712b5d6918227e28c3602804e06806003, 0xa592787a24b612c47ae034308a1f02fa5ce1499494a3213214f83842b21160518b383d4085002800c004001),
  (0x2302374386089f8c705009c0d003, 0x29a4998f481e637a3fd1ec869879f3f80d44f4293c258a1fd12a1880bd147001e3de373a64098c98d6608b9c1d87f15390a4c52a38508714646f67ee2910dc46de0e12ad9610b0a12f08b030c1841e21489480a3c51d28f908800acba002000c004001),
  (0x23023730431c35803, 0x1ccd2709892588f6006861343f06107e603f3d08cf86a27f009907e061e0cb2a906c835c1b41ca826410e4f266114bc65235f53904386de7f11b99488a3a51f1c28dc46c21bd0e59fb81faa750380eac7760722ad94c425e116660030c1848fc47ca41000acba002000c004001),
  (0x46046e60863803, 0x40886e44500a34c681344264332e923ecaa42e71d5892d4e41bd03295f00cc36f3f88eec87e44101517583a0cc31c29fb81fa44a29884bc22ccc0061830800acba002000c004001),
  (0x23098218e2e80a803, 0x90117506e4ff68111dd91084500a301517594ea98d0e81128a62cc0026a3f000acba002000c004001)
]
private def learned16 : Array (Nat × Nat) := #[
  (0x1c32903044fc3602804e06806003, 0x24f4f524b155f8d792c82974b48f5c96003453918450f810e0be9ef0f6a36f291173852652028e830ca4a5191691ba06e236114f83842702ea07ea9d41462cf0f5021400acba002000c004001),
  (0x23730431c14003, 0x2308de10e43d14998a6c1e851c3fc0d20f6a96943f8f5c31089500785e87bc6e74c8131931acc60760a4cff636f1dd81c8a4051d2110198a321bd1d5b3146e20fd070956cb08cc409784599800c20f1084c00acba002000c004001),
  (0x8c2b60c10c70680a40d003, 0x38725652c84b03dd9eccc2687e1910d783087f855f973463c1343d48c4c3f00cc188032d35255220b82e436c1ae0da146072a06453923e421c1d02b5072c0541381961fbd4ea09904d0dc46de55b2989fec6b0116660021ca9a54c2a595289e4cba002000c004001),
  (0x18218e30808003, 0xaa424b2e901943a00664820014004001),
  (0x46e60863803, 0x70d4aca59096061043d87a8a1ecc838a9eecf66a831910cec6bc7f855f84d0f523130660c4135255205c86c835c1b428c0e540c88f90e8072c0543bb664a9c827010e2b502641347fb1b79fb86e20872a695289e443307ea9d598ecc4660156c1c453108a04bc22ccba002000c004001),
  (0x38e5b0a89452002be2301981a, 0xe1a9643081c555060e219d8d78006001),
  (0x8c2e19aca814725c09f90b15e1b82d8530660840d003, 0x49c9ea4962abf665a5649607bb4b386c862698f27da9c827032c08729fc5c05400e58f5cff07ee1b88dbca620341e80f3879a022002000c004001),
  (0x1c32842f82b82d81f, 0xbe8f810f898f1750cb1974002),
  (0x8c2e3d428c3, 0x26ca6f55d81d8b0e541542000c004001),
  (0x230b8e5568e5132012be30c59803, 0x8db38f0f6867a98c3fa8de8a7653f2c216141fa370537a9c80e6cba002000c004001),
  (0x46170c8e4c117c2e0238370530660840d003, 0x408472aa6ce3c71519ea014654ccf2990df199c5892c400f464a1790bea63c5d65cf2811648a6c4261b89fd4a8053b53fa9d599a0140c421ed0feccc03981c92081d00f280dc05460709a04f8ab60e22c294c49b411508a0c2c22c29f188032d974006002000c004001),
  (0x8c28e4c108e0dc0d40d003, 0xa831949c554e433b0872b586de5344019620a801791929fb86e287b2e7a63c1fa3d0214141020053b3fd850d9a007303924103a01e50dca0440a202a30382150241ea051829027c44a2ad8388b0a53108a0a7c19624b2878015974006002000c004001),
  (0x11851c98211c1b80d003, 0x49c9ea4a90abf1af2590e1c31e4ac8f50f769670db0f5c068313309a1f94e413819604394fe1842858c2c6445cd1b89fecff036f3f7905ca04504280940c36839504c8269320228668872c0e48f948207400541342ad94c422c1f80660c40196cba002000c004001),
  (0x71ee256c285400608bf0c316a0e409003, 0xbc973ce2233c0f5142d00c9900ac9628a1036f19286d01f20fb43f009030853729c0f50ba07f10a101dc85213e2ad9614a6213653fa9d5974006002000c004001),
  (0x38f5b0800c10c418616c09003, 0x38a8cf02f287b403173c79e5372139628b487f11928ca43d413e07114c422898f4c801c9974006002000c004001),
  (0xc10c507204805806, 0xdc3d43e0287956c0185cd65d000c004001),
  (0x8c0e3d6c2bd400608bf17207206809003, 0x399a4e13124b11ec00d0c2687e0c233543644fb1948c2867c7f13f80dcc6de417281940436839504c8d859a8cd303923e52081d00608dec054cca536156cb0a53118707949accba002000c004001),
  (0x1181c7abd472608bf17207206809003, 0xcb152ca84203901918c7403a985e4bea5cf44887a8a6a33e1bf9fd86fc5892c406a864a98f4c80ffca020140da062004887f1968f3484a5912998dbca7ca7266b01cc0e48f94820740054ab509f156c1c45312c3136822a11408b0795974006002000c004001),
  (0x11c98211c1b80d003, 0x263ca103250da162404837f1e714d41fa7ee1c2b35c3ca1f81bdb3480e48f9482074005460709904f8ab65852988a7c19830f0658459974006002000c004001),
  (0x716aac17803, 0xa00b52822072045489ccba003000c004001),
  (0x5ae89c17803, 0xa00b4c8220720454896cba003000c004001),
  (0x1101ba36f556aa11315f16a2580d803, 0xe2aa9b1e3a524e3c33d0712014006001),
  (0x38e5568e4c10a410606c0a003, 0x9491e39c7953833d1bd16d82446901e5848c6727ca2c70ba19b637066d2404c321b90d92045200228051a64086a7f71be174d9b2acd2c4962065a1d019283a4b241fb48204f889455b2c2039022a11408b0eed974006002000c004001),
  (0x8c2e39c5ad740220c17803, 0x34804a506a5b722c83a467210e0720454b1ca7265d000c004001),
  (0x1185c59821481a81a003, 0x19629fcff656a21b8268ba69902ad8740450cba002000c004001),
  (0x71c8e4c10a410606c0a003, 0xe801ca2d29a2c658a8353f916506a05d38c86c865281148033759bc1292db8cec70a7ee1b8b3706f83ca2c40740754325074a41066c13e22503881c811508a0eed974006002000c004001),
  (0xe391c98214820c0d803, 0x41a9164daaa7f15e0cb0b6e7fb1c29fb86e25942c90cb51fc8ff66f87401d22ad4820cd81c811508b0eed974006002000c004001),
  (0x8c2e3d6719217c29017803, 0x6d943111695081d8196208d00628a2d416446de5c4539162065232555d8a0027c5870720455044006002000c004001),
  (0x11815eaaa44e890e91471842d42d808, 0x1d4c36433e47f1fd865a5a72c8839022a924003000c004001),
  (0x46071edcd6c2d757a804af9471060d417803, 0xfe05ab19f056c1c033a38c9a400ba5b541a83a48ae0e408a963d4e4cba002000c004001),
  (0x23038f6e6b616babd2be51c520961060d417803, 0xe2c33c48520187845ab07f16bcfe2142194b38cb1432501504f8b0a5310720455974006002000c004001),
  (0x8c0e3d6c2bd554a14c10c214820c0c803, 0x106a45734829c85743293f8964c65a8fe47f86c99c85b51b80dbd9c40620dda0452000ab114028d32058821c0c94ba637b07490a855a2f619b04f889455b2c2839022a1143e6a9d55081d008b2411974006002000c004001)
]
private def learned17 : Array (Nat × Nat) := #[
  (0x71eb5d009822bc30841803, 0x23fc3642bb4089a404505b54c803a506a09a19b11281c811522b95a0b1ea720e82411974006002000c004001),
  (0x1a39822bc3082d803, 0x20444501b24c823f886c32d2e9964c89455b08a8741208cba003000c004001),
  (0xe3cc115e18429041803, 0x204436422847f264065a4342c88dbd9cc3293f8b39cba62ad225156c22a1d008b2411974006002000c004001),
  (0x46171e89d069e332429017803, 0x5420cb08b480300f11359c258819284f8b76cba0030010006001),
  (0x38756aaa91395f16a2580d803, 0x3a02a5878a9240711d4c006001),
  (0x38f5b0af513a0d3c66085a8a412c20c0d803, 0x5008222d39130fec33e6750cb19cacd91bfb3a4b125880e80c9520813e072045422cce80050eed974006002000c004001),
  (0xe3d6c2bd4026085208e1060d40d803, 0xce42e21f286e036f675b3a00c41bb07402ac3a08114800c2814690417b11281c411453796394e41162878eed974006002000c004001),
  (0x1c7ad857a6085208e1060d40d803, 0x678711403115c8a001d4110a019c81b247f015c65a3c22c983f828e14555d9fc46542e76762404b145890dc874064a811028a40055a0a348204f88945872ad84542281162878eed974006002000c004001),
  (0x8dcc1003, 0x53915a065236f3f890d086c09a4c808a19daab5670174c3a01c5068a40d2049041ddb360384132409032c61e24b060a85d99412f22529b0ab658608a045822ecba002000c004001),
  (0x71ed196ca8015e0a013803, 0xd3885114e11781ea36b55e1fc400c004),
  (0x1fe37568caf54e28040c7c05788b05009c10803, 0x53a69c07b214557a7fa22f8d2cf6c7fb1a125ac5325001648d78528cef28c85781e41310978dac1c27ef3f825b0b18006002000c004001),
  (0x230bfc71ab654023840c7c05788f05009c10803, 0x29d34e03d8a007fa1a59ed85281531af04c425e2ca428a9b922c4602e1951cb8c5190a08db06d60e12c2aaf8ff6006002000c004001),
  (0xc1003, 0x9164b31e807a83521bdb3c46b6cf030a0f446f0cef3f70d1068611b4b49b9c9e43d71b886b83681bd0e600d07a03ce1e78e547563bb03902641848fc47ca4110fe9902a9285c4ea2031668c399dc1161b5956cb085852988015974006002000c004001),
  (0x71ae2dc4ad1578800f00af05009c0d003, 0x37866441b02b83e6456374187829029806181dc6bc52253c16715022a0292870004036c17b0f504260850130015974006002000c004001),
  (0x16aa5628e4648510615e0f01d803, 0x6095541a8a9c0d690c),
  (0x1c6b895b2b5568acf578aa94020015e0a013803, 0x764caca2a2f120d074e8410df19259e81bc1e391590223c1087a9b80b47cf5408b9015c2321501ba142e0664820eed9e676e1542458b669660748db06d62f6225039022a7a03f70dc47a80851490015974006002000c004001),
  (0xe2d519b004405404803, 0x113a74102038b),
  (0x441716e256cad1546a451c14721431c610af0d805407803, 0x12147440da86e99ec8fb4ba8b900603b953717594d457a1d58dac8880c30610015974006002000c004001),
  (0xe35c4ad95a2af155280470800f88af0500980d803, 0x8110de016815c2323231ba19ee98d48483544a65b30748f0520836b17b11281c81151b90dc4f9ea78540884c37a0651dd8015974006002000c004001),
  (0x1c6b895b2b455e2aa5008e1000af0500980d803, 0xdd20451f60a51148b9131aa6e02695e87560c3061285c498cf81b591284261bd0328015974006002000c004001),
  (0x5b2b454523818e06807803, 0x3b98854f020b0e8a9b91f802a2bd0eac6d65310618309974006002000c004001),
  (0x1c6b895b2b5568acf578aa9402384002bc14003, 0x2e0ec98f0c8e0c167d00a99f21bd67aa9b0a623d4002800c004001),
  (0x20018c1a80d00f, 0x2e0ec80a8c8e531013000c004001),
  (0xe356ca003c0464870c614a0a413003, 0x2f0263d07e09a22b15984882140ec81206d836b50b991c08ecba0030010004001),
  (0x1001472324183705a09a0e814803, 0x3783860570850dd264941fa1045ec5e02f10018008002),
  (0x3895ecb451c20035c51c8c90c2144183706c0b40a407803, 0x12147440da86e870c90110a0b9147099132b19283b2cfe40911280e683465d000c004001),
  (0x22db8d712b6568aaa5148e1001e018c0a407803, 0x2428e881b50dd0e1842ca384c8992920228517229b88accff21ca63d320438515203c7503a767e8f059f825803424100ee1102a7843d4f0a813e789304a65b340903a46d836b225039022a3721b8a85d974006002000c004001),
  (0x5a2a38a190a0a40a40a803, 0x39486e9212386),
  (0x22db895a2aa8528a314227c3703b05206c07003, 0x13b26441c8a04435e98f32090e0ba6626680a5f52f47781e4a4302223c1088043d4f0a813e79e2019a1c3481a40489455b1b89870776cba002000c004001),
  (0x8b6e2568acb554a2940238354648c786e0760a407003, 0x91239a06d036639504ca63c9f61e6303a3e45401d1066a9e00ee02a310b408ab65311058a1464c2e465d000c004001),
  (0x3815b2800c98fc15e1a817009, 0x1c826f0c986522b307646d67c953700b806016e0030010006001),
  (0xe056ca003264185786a07603804803, 0x190d0801c62f083603b275c33101ad06ad044c816cc13481107495986d6336225039022a7c953720cd974006002000c004001)
]
private def learned18 : Array (Nat × Nat) := #[
  (0x45b71ae25baad95aab4567acb578aa94023840031857803, 0xbf9878cc85de1e3817c3e01d967a1ba405090841ea40ceb80d80e319a05708ff0d9b414e6890404c20d921807304d115953a53c2b31f254dcd030df3400edc3082d983041d29661b60dac5ec336536039022acfb50b8f51974006002000c004001),
  (0x2cf596af1401aa18a05004003, 0x12247343d007307760540da156ca621b365d000c004001),
  (0x8b6e35c4b755b2b5568acf596af15528047080057803, 0xca24c03315487765d201507451f239568382654f00872a710cc9e4d0667da5986d65311ea0015974006002000c004001),
  (0x712b44628a10dc0e814803, 0x438407991ca9ca7812606f8006002),
  (0x1c4ad10de1a814803, 0x17483a2a782a710ccaa4a1765d000c004001),
  (0x712b445086e0740a410003, 0x1905a12002),
  (0x8b6e35c4ad95a2b3d5528a4708003503d0740a404803, 0x98f67f02688ac5665370a143b2d0b1c826c9a002532a716cd4f07cf074893037c2581b60dac1c81152a901a1974006002000c004001),
  (0x1c6b755b2800c98af0d40ec04803, 0xd05409115953a36c1b591294dc006002000c004001),
  (0x116dc6b896eab6568acf5548e1000af03605004803, 0x1a0420b1428c99a1a8126860850464d0a02d204520844a1ea0eec42600565d000c004001),
  (0xb454523832406804803, 0x1d147ca9e072a07704c80a8c42641298882c50a02265d000c004001),
  (0x5b2b454523815e06804803, 0x1930acc7c9537343c06002a1b594c4044006002000c004001),
  (0x45b71ae25baad95a2b3d552384002bc04803, 0x204044e4444e829e150257a114830d31a6e81c58e1c70cd0e11901692083bb68820446d644a1ea0dc5974006002000c004001),
  (0xb656aa5640064c8510615e0a004003, 0x3b25e232b28a90828341d3992437ccf432306f015c2a8374285cb660c307495e86d62f60720454f92a6e0428015974006002000c004001),
  (0x712b6568a3840051c8610a20c1b83603a06a0a413803, 0xdd1d11202a381721928cac1d967f094cb66a2a40883a50683a81d38dac8940e408a81cc1161be024a429974006002000c004001),
  (0x16aa5636451c8510615e0f01d803, 0xc12aa83515381ad2182a8),
  (0x712bc965919214418670af07a0ec04003, 0x25f4e860300d9a0d521006b),
  (0x116dc6b896eab656aad15968e10019315e06c04003, 0x4858a2846482337b87640ba66241a80c12fa7433a786cd1fe2b833407181b075c68ab451024d13023b4492141b550ba6407925b341b007478e0c304d04443680e92cc115953a53c2bd159821636d1b60dac66c44a2ad839022a7c95370eed974006002000c004001),
  (0x116dc6b896eab656aad1596aa91c20015e06c04003, 0xa383250ea102461c4bd3404dd0647222175806097d1e48444e88110485043c78278853c2a04f9e09105286bc37498f480882c50a326172345836a99002a06d089455b1b88eec00acba002000c004001),
  (0x2d94004281d01a, 0x1306f8c8ea1706195e839e1d901700a920836b29881cd974006002000c004001),
  (0x23045b5b2b455d281470800c78af07406804003, 0xc2217e2e702943d66e7211245837a4f21d586b818455250ba3f131224c0e88f614f003403b81c86c2621099882c5c89665370f50a7837b0150dacb0a53168c0015974006002000c004001),
  (0x23045b5b2b4565aba5028e0858af0dc06804003, 0x6130c297352283163092624e821b320b93ed31e1e630387e419a2a053c01dd5280781ec1fc00685370390d84c421331058c992cca6e1ea14f036837b1b5956c1c45852988da5974006002000c004001),
  (0x23045b6eab656aad159eb2d5e2aa47080057803, 0x35e9084c79d70dd206d02f99a0cc883622b24314dc1d93e787d03fa20b0170744c3c620310815120807368d1495a3202a68b8b292b21b4688b4207a85b31bd83a4b3636c1b58bd866c55b2c294c41c81151c1b3c9974006002000c004001),
  (0x800d91932140f40a812, 0x3d00d83ae23fc66c908039b2e800c004),
  (0x165a944006c8c69061883080d014, 0x12025dd0f8061cc3a1fc06c20f0e9e98f37b06d43661af0d80088c821d90171880054336298a641208006002000c004001),
  (0x2001482103502e, 0xd1c29e16cc7005a40ea01f907c5df0f802408aa1493e4a9b8b161e306b14943ce17807488700d060a1b583881c811508a0ca41b032b12c0ab9974006002000c004001),
  (0x71ab6568acb578aa94a2384004281d81a, 0x5de0c007c015c6e941ea420eb890368f23fda3a09a4861158acc7c953716cc3fa20b01503a4c3c620310a4106d836b17b0cd8a620e408a81cd974006002000c004001),
  (0x1c6abc4006c8680cc0b00f01d803, 0xc0188cbbc83541e91594dc2e50f802b80d636c17b1ba4550006002000c004001),
  (0x8b6e2568aaa470648528a10760a40d803, 0x81268111284162e4292800c004001),
  (0x22db8d712b6568abc5548e10010a14a0ec0d803, 0x32926f10663900d7a63c1349083259158acc75c537348410ad204be8f24222778088043d218a813e783343b21c301416cd0240e91b60dac8940e408a8dc52065251dd8015974006002000c004001),
  (0x702b64c990614208404803, 0x194937836b4198e4000c004),
  (0x712e05792d9596af1001fa3264288305705c0840a003, 0xc397750786f748087c0c4a6224be9d3ce8690a0d986d5a461d92d980b93200e92cc241013436b19b039022a7c9039815d974006002000c004001),
  (0x712e05792d9596af1001fa326428830ae10615c0a003, 0x3a7a42c4646f70d981750226434200a28bc20310ec998906ad243202640b6609a0749660acc36b19b11281c81153e4a9b9974006002000c004001)
]
private def learned19 : Array (Nat × Nat) := #[
  (0x116dc6b896eab6568acb578aa91c2002142b81d803, 0x1a3860a41a99845708ff692822d32009a1e4aa74accab222aa9b838c1490fe0c981b032b1573489a3e5b340903a4b309041b58cd88940e408a81cd974006002000c004001),
  (0x20028e464830c60b41341d003, 0x6f0c180ae1191924dd28394208024bc41be41f8bd942e5e00030010004001),
  (0xe356ca003262941d003, 0xcaca2a1d3991c3b2d2741a06f84a6a174c796cc18609a0749158af45661b60dac1c81153e4a9b9974006002000c004001),
  (0x45b712b44a39432143445089f0a406c04003, 0xc8e3a8222009cbac6264be8f2422211051c0418e88a8153c242814a1b54c801500ac90c1dd86e8c3400565d000c004001),
  (0x712b44a390a1420e80a003, 0x1a1264102ba644428d0a48201ccc94213002b2e8004001),
  (0x45b716e256cad128e428518a113e0e80d803, 0x44e8104e81110af4a8153c030c4526e84088e2c70cd294c6a425a540d512996cc1d236b225039022a9013250eed974006002000c004001),
  (0x22db8d712dd56cad1596af15523840042857003, 0xdd204414a2294c6a4244260c2685285c4987cf695a4044162851723461a50258034349920844a1b881cc00acba002000c004001),
  (0x3e030851808, 0x132005405286d037455b480800c004001),
  (0x1f00d81401d00c, 0x2e705f814a1eb),
  (0x3e031c570a307804c04003, 0xf1ef131931ad2e21106f47568fc0e880a8776d2d0c49494a622a006121f10fe00565d000c004001),
  (0x116dc4ad15546c0570a313e0a004003, 0x1d1037490747d926d2ea3ab0da98981903b90dea640bac1105351488a104440831f3d502a780da34bc18455b1b90dc45306e80f1021400acba002000c004001),
  (0xe2dc4ad15467aca38f61461b83603c0760a412818, 0x228ce8840451c00487ec1110bd86086e61104072258a5610f0f19ba4008002),
  (0x1c5b895a2a8cf59472183d85189f0dc1681d8350520940d018, 0xc5e5152e79de02ee991303b4c4122531287800c004001),
  (0x116dc4ad15547c4858a313e1b82d05006a0a410803, 0x77828aa644c5e1e60f1973d01c17e69910a47b01be01b01e0c420263158440a163c12840418a623713e7aa054f0047002000c004001),
  (0x45b712b45551b02162b85189f0b405404003, 0xf3204c2fc0a51500335a661b5045285c9e4d300da1128ab687c65d000c004001),
  (0x8b6e2568aaa36042c570a514627c0a803, 0x2274082740888a8153c08a4dd098d4088e2c70c38769a11286e24fb002000c004001),
  (0x220b895a2a8cd814719a2b85283b03403804803, 0x77848325cc7363a304fa85438622747c0088048002),
  (0x712b45551f136042c570a514227c0a003, 0xa1098f0da06bda6c0710df188404c64750b8f04a9c55b07204546e47cf540a9e0426005002000c004001),
  (0x1f014a1580a008, 0x5cd28787ac06e3e000606143f241706686d097098f2a9156c35e1ae65d000c004001),
  (0x4608b6dd56cad55a2b3d65abc5548e100003, 0x409070c4980cd68523e11f202469c34dd0fc21369a8c985c820b142a9b8a78d2c68d8dec6d644a2c28e0c00a006002000c004001),
  (0x8b6e256cad1554a8d1c19228e0ec04803, 0x3bb8da520c9733f80e6c746d3904fa8546a433f04d14ec0e26413108089a043782ce29e019a1c312da3e072a0aa374191018681240896aca4444a2c2039022a3721b88d6425e1301930b90416285032949400acba002000c004001),
  (0x45b712b6568aaa470800c906a07406804803, 0x1306f8c8ea172a7084c7169d0540a9e03a209a0151904a62371142808800acba002000c004001),
  (0x8b6e256cad1554a8d1c20032451c04803, 0x6958f09a76d3a47c8e54154644088204421e44a1b88b90416285002000c004001),
  (0x45b712cfd6cad15548e0c914728606c04003, 0x51c192875081230e25e9a026473741110bac6264be9d114f090a0d7829436a98f4c801503741b41e4a40489455b0888c985c820b1428f0877600565d000c004001),
  (0x23037568cb656aad159eb2d00003, 0x69a80d07b007829e01cc0e462169e9e1c35e2b24c79420368d3c088043cf9ca775400da464c2e41059fc0b18d391b885446f636b2ad9614fde3732ccb3c9974006002000c004001),
  (0x3895a23405189f0b40d40d018, 0x5153179de0b9e1a40bb9744c0e531374800c004001),
  (0x3e01b028018, 0xbf173ca620a50f5800c004001),
  (0x3470740a41081a, 0x1be013285c08e087281b2e8004001),
  (0xe25a3ad95a2aa8d809f06a0840d003, 0x1dc86f54d451f14c1ba1a8252b3e7aa05a80d3f43e263c79e32617225d084e0723f70dc94dc621287940c00acba002000c004001),
  (0x38955693c63803, 0x3b7065041837aa2007e947800acba),
  (0x552968c80ae0d81680d004, 0x28845462d3303a1ec27c53108a05dc2f6006002000c004001),
  (0x23037568eb65689b013e06804003, 0x314288a6383d81e32e7a039a884f9374285da861af4c796885c63251ad162501837f0832510a6a0fd6a106d53205031e786d06f64270390dac27c55b0711614a621145371885974006002000c004001)
]
private def learned20 : Array (Nat × Nat) := #[
  (0x23037568eb6568a0036006804003, 0x11fa2a30d7a40931e1be0fe009942e31a30f9918ae65a929a816c6fe1d32c49fb8b4420a105b51436a9902818cb436802a2c98bd827c55b07114c41c811508a29b9974006002000c004001),
  (0x1ba9461842784c015, 0xb442a3105a3f41c47c918d0018006001),
  (0x4606ead1d6cad140006804003, 0x1d704169083f71ba4b5290c6a387c035e37f481263cb121be0fe082804c61d30f988559ca17039830ca7857a6a3140cb6632d17586d01d25931b584f8ab60e408a8451974006002000c004001),
  (0xe25c0ad95968e1001932144186202e03605004003, 0xfe189065a59369f05752fa3521b50e0c7925b25591d0c2923784850cacb821b54c78dacb080e408a9f254dc58c4c806cc35e006002000c004001),
  (0x4606eab656aacb40051c850dd1b23406209e07606c04003, 0x1a40955153a420eb890315723f9a92835331076504601d1e3915953a38353716304167ee2d48dfcb125b31050dec1d236c1b584f8b0a0e408a8eed974006002000c004001),
  (0x5b2b552b2002143406709f1300f01d803, 0x41a81ac8aa75c32c8ab8c385b31720af86ec626045a0481d25a12d6255531a36b225160c1c40e408a9ba45462a61538235974006002000c004001),
  (0x4605a2a951c1ed32451c850bb05206c0a803, 0x4bd3404792aae3c40dc8b5237b074a40501836b2c2839022a2e41ad0eed974006002000c004001),
  (0x8c0dd56cad55a2800a390a1ba3406709f07606c0a803, 0x129c1c51bf8344b525a23f73530ef675c4840215a963c708303a8ef01c34819870b662ae15ba0486f60e947f23fd20436b19b04f88940e22c2839022a1141dd8015974006002000c004001),
  (0x8c0b6565a0028e4286c8c403605004003, 0x1d0d2fa6266a520d465a6622c98765a7c8231a90da82ba3c900e9704706ab222aa9b8b181491931fb8b5237f4860508b125b3024a42865232b1928dec1d21b54c78dac27c58507204553201b30d786b9974006002000c004001),
  (0x8c0dd5a3ad95aab4565a0028e0ec04003, 0x1a9ad4a6a7242836a9902818a2865a1b42c98f08ab611507f14ada90cba003000c004001),
  (0x11816ca003262941d003, 0xea146e647325076504628a2c986f9a7ca1700e8d4867e36a1bc030c8ac15d2e095e870636c1b5961022a7c95371631974006002000c004001),
  (0x17b8db18c0e804003, 0x7501be567285c004001),
  (0x1181a3ad1470648a38ce1840e804003, 0x9753130ee4bac1bd5352a0488251f0619d1014ad511b908d4374a372d4931825637b480992901862f1b5960cb0a0e408a8b9050a35a1058015974006002000c004001),
  (0x1181bab475b2b5568acb40051c04003, 0x4412eb35443a6a374a90f1c1a037f0830938b520fd2d11fb9aa4d5012c01a1a9e2d3485240036a9902818bad2081b41bd964c7843bb09f156c1c458507204542280fe6a40015974006002000c004001),
  (0x4606ead1d6894626e31c0d803, 0x2d1074c6b49524060dfc78e5730831f3d4f01d11bd975920836b0711614f924411dd8015974006002000c004001),
  (0x38b5ecaac07803, 0x4cc82151d9139974006),
  (0x2303755a25189b8db18c0e804003, 0xb4424e1ad288501837f6aa8e9cf9e1be1260dac1c47c9567285daa2006002000c004001),
  (0x460714dd4c90d11883084c008, 0x11fa2a30d7968931e35a192a030b1236b09f03886fe006002000c004001),
  (0x8c0dd596ad95968e4688c413006c04003, 0x1d052f81b31e48421000809199035d31e1af0e9a3f50442a31402400b445a9227355c36a0e22c3039022a1142cc9fb8b169901ddb3c9974006002000c004001),
  (0x8c10adc5af25569941e03b, 0xccc2a93f025dd2fe006),
  (0x23037568eb656aad159680004003, 0x154995d55eab21e4b564e4c1ba3e783351fa1c30d7a40520698f1720d6864cd576ac2409024d5650bb5505a69003e48c687843bb6a9b52036a9902818bac3685930728dac27c44a2ad84542280fe07fb3c9974006002000c004001),
  (0x1c5aab40036404803, 0x1c8a770c8223b0eca08104644e2afb2e800c002),
  (0x1a3ad932628404803, 0x3914ec1904c8809a40895986d644a3e4a9b9974006002000c004001),
  (0x1c4b475a2aa8628a514227c04803, 0x9731d1a854ef01c32ac203c42864750b9530f9ea8110998983a28f847c8e2cba63952ad8dc939e43604c826800acba002000c004001),
  (0x712d1d6cad155428404803, 0x13b07cf1c888a4c829906ae8c98416d5c32220448947ee002000c004001),
  (0x8c0d1d6cad155480004803, 0x3b282300e9158706a6e2c60a15abc28a1bd964c6d858508a9fb9974006002000c004001),
  (0xaad548c414625c04803, 0x2141c32638dd0a1718a110136c8101c8190450813e08a1625974006002000c004001),
  (0x8c0e396c803, 0x3a14a0988478e95218a23dc37c80f323a85ca982130e982887165d31ca827139e43604cb5804565a21ad082850858c2c48e0d01837f0abb56c20c0fd6af88c87268116ad0a285d659369f0da02c237b0a116386d836b09f1128ab60e22c2845422835219f8da87085996790015974006002000c004001),
  (0x1c7b475b231404803, 0xc551ee6500df075101e5a4323a85c6be54c0988a1442639c53715b556a38b2e9ab141683952b30dacab60e22c3045139e4362b0966413209a6790015974006002000c004001),
  (0xe3d6c9ff32225404803, 0x13e66721ce2138ca045e2b68dac00c004),
  (0x4605b231404803, 0x19446369061ce02815287d60eab58c62e31547b86f901e64750ba650c4c2132e98e210b06eb3cd89e026a36109b2af0fe2d6210584c450a8f95371178b0056d55a8e54acc36b2ad8388b0c1146b0966413209a6790015974006002000c004001),
  (0x8c0b6462803, 0xf5d2d2cef01a34bcdce1e20de93c87561ae06123f0aa4a1716809e062279b09aa9d40e4abc3f894200a850348986d1ac82e40aca9b8a8a1541bdaad4acc36b2ad9614b0cd6104d0015974006002000c004001)
]
private def learned21 : Array (Nat × Nat) := #[
  (0x8b6e3d6c9ff3225704a80f, 0x33e29289366552c00dac00c004),
  (0x71ee1da32d933e31c1a803, 0x65b1e10b68c4290732a126c190a943eb0755acc2d616a23e8c4c84f1d5975837a85948b882d4dc45e2a2960156a57a1b58388b0c11455e1fc46e60c30610015974006002000c004001),
  (0x1c3b464746c0c88a106a09c07803, 0x90a1e10b695287d63ad0940c948122250388eb23a5013000c004001),
  (0x22db3f474698d019f28e27c3706c0760a40f803, 0x407078c2f699145180e480a0120c122587b007842b988478490c18d8b6806c002),
  (0x698cf89f0b40f41981a, 0x1772e7981d0ae531310800c004001),
  (0x71ae1da333f4748e0d81aa34c67ca386e0d81681a82903e05407003, 0x12122be32c9e4438e65815c23fc7843bb6b51ba4c5e75a48ab5a4c382e41058cd86e64f753706f9974006002000c004001),
  (0x1c7b8767cb656909812805407003, 0x57468847fa1407761c701503503aa45e54a0dac66c0e2298aa55974006002000c004001),
  (0x71ee35c3b465b22503605a06a07c0a803, 0x1dda3f40542a50ea9f58634d6b6b6246037cd68323a85cdd0d671720a14f36a6e16815148bc5c155a84d44f836b29896195787f13f81641974006002000c004001),
  (0xe3dc3b465b22543703504e06c0a803, 0x6880e383512041be6b42a555283c232d07610a0a6e15d0b5005c45e2e0aad47948ff48024106d63360711618228abc3f88eed974006002000c004001),
  (0x141238354698cf89f1301681a81a, 0x5cf0bb87b8c0e91442b94c454a315310800c004001),
  (0x2bc354310570990dc0ec14818, 0x20382f61e343da6385aa1144c82460004001),
  (0x2303465b20d40a803, 0x6b5aa50facd6f6b8214437c07442b8098c42d6e3239ba142ed676b69514fe079b1b48b4027a1351b0a63cc561361930b90416285098a9b88bc5c155aaaf0fe25991b58388b0cd656b0943d9e4006002000c004001),
  (0x71ed1d6ca001882601a81a, 0xf69bc4b9e3e50bb981c5485a41afab14a6e4274c79884c56326105a9b862a5c155a8dac1c45312c303f9974006002000c004001),
  (0xe3da3ad92142601e003, 0xa531330ea50421be323a85c8a05755628d7ccae2850988aa54dc5b82e09690b420e51b58388b322a4151b3c9974006002000c004001),
  (0x71ed1d6c8c41300d40a803, 0x5a41af834d58a1c62d5a04863404947eb5cccb02b847f8f08776d72098a9b8b82ab51b58cd88940e22c3039022a0fe2ccb3c9974006002000c004001),
  (0x116da3a383602641a815, 0x1d645a84f74801ba05c811429b95d41fca6e65d000c004001),
  (0x3474707f8d80c21320d40a803, 0x4412eb1ba03a84f732d1d647842d4310a4005c820b08a03f94dc00565d000c004001),
  (0x3474706c0d70ae12a0d414003, 0x16a19551f43b21d586f4a3e0c23740b9019011407f29b853000565d000c004001),
  (0x8c0b6404003, 0x2f687b4070b503c675950b93dc10ed770ea00a879e4271dd81c9aec5a41afab15aea98e07f35d1ae21af4c78c98262a6e0da9704b00ab54c80dac1c45312c30451acad612ccb3c9974006002000c004001),
  (0x1c7b475b231004803, 0x4768204ff914158a35f2d208b0de23154c7085070c6e850b91047248101c7190450a131118a9b80b25c1408aad46d644a07116182285994c833c9974006002000c004001),
  (0x11816c803, 0x8b4de27d618aa64531c2141c31ba142e85918d9e6d578d791b084ccde413d4080e38b3864132208a45c82855372045320ab52e09179af0d656b08dac89458608a16659e4006002000c004001),
  (0xea9bab465a6961001ff28c0f404803, 0x208047644f4ff2b106c07d90a8a6c06d67d118d32e800c004),
  (0x1185a32d3470800ff9b01880f41a003, 0x774d488241ada0cc03aabe50191646383714c8a6dd3f8d7b3790e4872038e5419904c881b5148038850a3595372641974006002000c004001),
  (0x1185a32d3470800ff9b007a0d014803, 0x255252cc4231a4a0a50c91a0a254d9f6437c360313203c368ac42e9991c1385022b010d42a254b07e8dc4ad409a6be2a0c6d655b071082c50a3595371549974006002000c004001),
  (0x5286e0780d014803, 0x776054013264008e1b50240e1837c21402532e8004001),
  (0x230b465a68e1001ff3600d014803, 0x1b895f8a960c350bb5f9afaa830710c994dccba002000c004001),
  (0x1184c919121a2601a008, 0x12267a855f151c23235b18caa08ff65401b894100ae5020da26406d855b07106d5974006002000c004001),
  (0x1fe38d5b27f8f899118a26004803, 0x1a9942084e1ce99403a85d342c1ea02324602b70c646d855b55f1fedaf4006002000c004001),
  (0x38d5b27f8f899118a26004803, 0x6500ea0e74ba6a0e21bb604adc36c2adb5e9974006002000c004001),
  (0xdd56c9fe360644528a113e2601a003, 0x13ee48d4a0988478265a3280750ba64351b88e6cad409f5410d6db040cd0e1a3e072a0993208e39b008122929bc46d644a2ad8389af424f11629b9974006002000c004001),
  (0x46168cb4d1c2003fe6c01a003, 0x6414d720407141b54c681347561bd22014786e20c22bf1ba05302136bfaa0c1c42e4142a9b800acba002000c004001),
  (0x630a51460f01a003, 0xd7e374285c004001)
]
private def learned22 : Array (Nat × Nat) := #[
  (0x8c28e0d80c412e0d004803, 0x2164f5046055f0d6ce5c3882240dc4426832220021d5a8d854c70c54de22394080e387286411150db05ec1141930b9050aa6e4c80015974006002000c004001),
  (0x8c2ff1c699218e31404803, 0x2131c42650dd67a813ca3e4b0256e09c04cc72a36c3fdaaf8b360996790015974006002000c004001),
  (0x46157a8e0a18c50680a004803, 0x1dd35217b505e8314e511213f67973970dc44522394d7263472838a1c60e208d22f61098015974006002000c004001),
  (0x461716af55029f47050463803, 0x3ba81f35a007105c43d0dea414520518002b2e800c004),
  (0xaf54f2381f831c08003, 0x9c913097b07541dd0de8cd8d48905002b2e800c004),
  (0x230b6f5a6af54f2904707c46388e0ee0e808003, 0x12d84b201580d077607203306f47542610190dc539229019b03f46105ec002b2e800c004),
  (0x5b28e0c90c718a0d004803, 0x4c29c91d5023037cd7e3af9ef941e69f0eeb62c6c0abd4c99e6cf2e1d11ceb6287949944e402e1b128f713d8c5550455a2b50dc4a96433044b6206b6d871af23e4b8cad41ca8db06d63360710451af43260980a146b20c204c8269974006002000c004001),
  (0x1185c68c50dc09c07803, 0x42c1ea049aabe230204886e36c225203d974006002000c004001),
  (0xb651c1fe3602601a003, 0xd83193082c50a3595370c54006001),
  (0x46171a9d462821, 0x12265473d40db157c50465d0018008003),
  (0x716af4c793f1320e40d003, 0x127e4b11ac0e15af44b21b780d079a87d4b60450b18612002000c004001),
  (0x8c28e0c90c61320d007003, 0x4b407cc86203800c8f8103a5e80060609b201fd4e527246b6d8f18984e14fe5182b51fec6e2504281105c368395032181c13209a1dd81c861008c4c723dd2040c16c286f866ca6c2ad94c4228326172285d974006002000c004001),
  (0x8c2e2d5ea9e4704fc628810dc0e009006, 0x6467fa3da04dd2d20ce1890c20f2e9ca01c07cc3989683fd8eec01043102394100a847600c8f8032013040e97a00183362ad94c4b181820f10015974006002000c004001),
  (0xd196cabd470648c70c70780d013803, 0x67825a49643d101a34bc3c44f20da06b9b183784c817184523710390dacab65846bd0c205c83591391e5ca3c5200330015974006002000c004001),
  (0xc711c0f01a008, 0xdce4f20d706d5974001),
  (0x5b28e0d80c712e0d004803, 0x1b18d866bd29b8006001),
  (0x230aa032463c47827, 0x2458a8e35b1b628c400c004),
  (0xd196caa04706486383c06809c04003, 0x19e23d14b492c806887f1031e7c6b6d9309c29fc6f05403cb97183683713fd81cc0e4d962790dacab65846bd1478a400666ca06b9974006002000c004001),
  (0xd196ca383600d007003, 0x3233fd1ed026e9690670c486107974b612c806861243eb6483fa9c91adb63c6266070461549b2e13853f905d3205180e61500a601b40da8dc4ff63bb03981c80e0d9528f2414a400660613645b1c22c6c20d78b8c61c0980dacab653108a35e8416a6e0de8015974006002000c004001),
  (0x2945189906803c04003, 0xeac18404d374084c08e0261dd81503689904c6956c36a00565d000c004001),
  (0x1a32d94706c01a003, 0x1b1a35b3ba15a86e24354078e9413464750bb619b2ad9912788b1b082611d52049b3035e2e30c9850a2e40980dac66c44a6bd29b9974006002000c004001),
  (0x1a32d957a8e01a003, 0x3a87d941126c050031a4db8dc5406a023521a7cca03154de20810661dd4c714387241b54123614c8299000e8d8018609a3221154b84a9d2bd159864c2851720d686b21301b58a40228d7a2c63669974006002000c004001),
  (0x6c8c990c0dc1601000e, 0x3259d703821be),
  (0xb65529b11a00f407803, 0xd541d7407974c87655154e8dd4b589b1128894cb668120748dac89455b2c1839022ad7a0428015974006002000c004001),
  (0x6c8c990c1ba1b81000e, 0x6ce18fc134cba),
  (0xb65559b13260f41a003, 0x1c13ae19093629b71c83679b3a1b54c80268b6632d2b303a4b2436b0720454aae1233e49549974006002000c004001),
  (0x5b2688a39060d81341a003, 0x5ac14588b9046840072045403a5e165d000c004001),
  (0x38c716e056c9932f64186803b04203804803, 0x7800609542d620d55a406b4c79d7038264f1999a8cb666a51bb83a54069bc2550dacb060e408ab5e906652523b0e487200220100e39974006002000c004001),
  (0x38c716e056c9932f6430830d00dc03804803, 0x196b678c9ada10421658b663770748dacb060e408a86f9974006002000c004001),
  (0x16c9b13260f41a003, 0x302e999308764804da98103c06b513396b107e251129a0850688126d1076db4055a04700748b210f1b8b67c36a5964c808bc6ee99104d16ccb8610a2b303a46d836b225156cb060e408ab5e8b327c92a933c9974006002000c004001),
  (0x3465b28e01a003, 0x780d4a9fb1b8848c06069e326075d0205d622320cce4a45511e0dd93f45ac54c08b84686ea3740e3070c39510a02a5b467c91adb66c36a05a4c8241142e37704d01cc1865c32b314f0af4d9a11796cc1d236c1b5960c1c81156bd0015974006002000c004001),
  (0x5b28e8c990419c03c04003, 0xdc1920ddaa255150e9d59c2ec2cb030d0243772e195e86d836b225160c22ad7a16d29b9974006002000c004001)
]
private def learned23 : Array (Nat × Nat) := #[
  (0x38c716b64bd9020a609c07803, 0x1acc5e265352ba8a86d6d7a1d48e9c00c004),
  (0x21c36413008, 0xc9c2eb567030d974006),
  (0x5b264c830ce02a03c04003, 0xda61b8a89074eda7042076cbc48410dc0a98de85ac6d2a42142e59612996cc18637740903a4af45c329e013c6d836b225160c1c81152cca9b90682d96bd33c9974006002000c004001),
  (0xb64c98ce02a03c04003, 0x1d3ab394482eb1531648b583711bb11648aada8484094cb660c340903a4af453c0850db06d644a2c1839022aa6e16cb5e9974006002000c004001),
  (0x1185c0abf4b495d1d0ce18428809803, 0xfb00f0e4a5cf40705f0c3a2ec2cb14c422a42c255000c004001),
  (0x16c99319c0f004003, 0xbe18003ec6224a825292a8daa29220d507a06054e91545d83751bb0af8b581b81531ba40d690c0df06f5b521e350b8aa0b2c0c32d98ddc0e657a074970ca7836c1b5960c1c81155370b6411a1ae6bd0015974006002000c004001),
  (0x4614b48e91b1b2326428670a207a05407003, 0xc4495441a85f0954660409981c5641e447f0bb065c59654e91546ee1c11ba8dd8b8675c1b60dac89458329884554dc07316d2421974006002000c004001),
  (0x2bf4ac8e8d094120c2d45102e, 0x31105f05d88382cb07d822a94a4aa000c004001),
  (0x11851d23636464c850c41440f41a803, 0x3543f483a2e8060cc3e42c25536b506a20002ea6d4dec6fb4c786c43601af03036b05d832e2921438b2c1b854e91545b43381bba0440a23751bb2428b868120328db06d644a2ad960ca621153e4a9b8b180730248015974006002000c004001),
  (0xafd2c23a36451c830c40ac0600a008, 0x1aa1fa41d17404001834daa63ca621b10d7800c004001),
  (0x11852c2574746c8c990a1880f404003, 0x790eb88fe48436bcc3e32e30396588584aa1bbaa748aa5c31ba8dd86d836b2c194c422a7c953701cd974006002000c004001),
  (0x6c8c990a1ba28c1e815, 0x11e8fe3ae01cd210cba),
  (0x11851d23636464c850c41800f41a803, 0x94a0fb17f4400838006060cc489544daa23d31e1b10d7b6c506a83c02e9bf8deedb06d70cb8a1c59654e91546ee31b40881446ea3762e1a4306d836b225156cb061153e4a9b8092006002000c004001),
  (0x34051c830840d416c2882e, 0x5df0bc20f8c141d6),
  (0x38c5b2680a39182144184205b0a605407003, 0xb04dac1c932e20d504477d6d996dc3e23714859648b2c32d1bb83a51fc9042c1839022ad7a0398075974006002000c004001),
  (0x1c62d947651c851061482884205307a05407003, 0x4ab98cc5e277a2db8dc52a61d641aa0d8cc066715905f0954a98409981c5601e46da16ccb580e91b59128a620e408a9665af41c148433c9974006002000c004001),
  (0x5b264c1a803, 0x255254cc0e1d60f20f2d1fc12354e99801b23711b40cc88b245822ab6d438275c48406c03706f337a16b1b64812024b6acb2c37019c0ddcb4c90a03996cc08409a2e18550a7881107484289ca1092b30db06d644a2c194c41c81152ccb5e8f92a6e2c633c9974006002000c004001),
  (0x4616eab4d1c20036051c8510719a0d417003, 0x36054dab109545aa4a98dc48b2a830ea1968c422d410582a06d60e20720454228a6e48501cd974006002000c004001),
  (0x3081d00e, 0x285c0cc1be0de8014004001),
  (0x118569a38340648858c206a0b80a803, 0xa6335b0ecd09edb80348a90d8c8fd32aa1405782d818e2aa0b024603fdaaf86b61d40802a095062d41e18f051fe9003108db066c0e208a082d974006002000c004001),
  (0x230b8d5a6644838c712c0b807803, 0xd6c84f16c1fed4c6a621d999543a8a832bf16042ae4601b60388186cba0030010006001),
  (0x2d947051c838c306a0b807803, 0x3a865554da93c1943601dbab10762a204a214d94643712a02a086b6dba16a23e87560c21af191cb8c2851ac84c06d60e208a36d9af40730130eed974006002000c004001),
  (0x2ab28e30c5189f0b40d40d00e, 0xc0e6e90bb94a8b9e1be317a85ca62426289947837a00565d000c004001),
  (0x1185512383fc680c90d01861681a81a, 0xf6973d2284282a3aaf86b6a820bb8c54c0e0d01b60388a6211418e0a99974006002000c004001),
  (0x8c2e356ca383fc30c4f85a07a0d40d015, 0x11918c9ea0ff6abe42b90a0b9e1ed48a05dc62a547230181c9f436c2988451974006002000c004001),
  (0x230b8d3222641a80e, 0x5a41383d41fed57c917290285c37c918099a9b8b865471b6166c22e50f0de8015974006002000c004001),
  (0x230b8d57c9d4618a313208407003, 0x85143d85ed01c85703a0b55b7e1e3374285d22e1b52a3918028298e4c80db0b0a1143d4363c0441bd1dd8015974006002000c004001),
  (0x230a844e81b01e027, 0xa407fb50b84e05422d265d0010004001),
  (0x71ab65422383fc51c688c306a05407003, 0x22105a817b1fd1d6501c18227c078d0fa6e850b8f408505200802af9b800d51523704550dbe2d993eca780e9193082c5c81b41b5956c1c811508a36d9af4073039143c0401bd1dd8015974006002000c004001),
  (0xff4618970d80a409803, 0x7a087b0bda03822842803932e8004001),
  (0x716af4c793f12e0cc0d003, 0x127e4b11ac0e15af436f2590f3406887b4b60450b18610002000c004001),
  (0x230b1157aa7145a3818e1f413805, 0x103842f0f99ee85ec9684b50018008003)
]
private def learned24 : Array (Nat × Nat) := #[
  (0x230b8b57aa895023827e28c3e86c0780ec0d003, 0x3e672e40e20b40324316e29ba07b89603ba0ae07ba17b6e201a462a2d43cbaa083c62a01510bd866c0e2032949400a006002000c004001),
  (0xaf55023827e3d009805, 0xf99cb90382f6416806400c004),
  (0x230b8b57aa811c2003244fc6387d0d80c814027, 0xa8c9173cdaaf46c07be217a5810385ea0f9a5a12d44316e38a5db2c7970f58ae07ba36b17b0cd86b252021105ec3c400565d0018008003),
  (0x3465b28e0d014720e0b80a803, 0x2e13fd1ed026e96916882986107974b612c806861043d9fedb90520279285c37cdc629801c01aa2a827d0c545a8a821adb709b7a05b0ea2a0d4fe5401b8b6f0c381bd6dd87307760726dcb6dc9f64551af16cc64c35a1058b906b21302e303a5b6c50f1b58388a620e408a8451b48d7a0eb0015974006002000c004001),
  (0x37568cb555ea3828c4fc6383305009c10803, 0x2e13fd1ed026e96916882986107974b612c806861043d9fec5a8d7a3e51f406e23bb08a0d60f924c61491474a4051e0330015974006002000c004001),
  (0xdf9bab6f4b66448102e, 0x19543a8a4f54d8dac1c40ca0030010006001),
  (0x230b465aab4d5ea384006c0d019228c4fc638350660b80a803, 0x251c8587d954d8750cb43c100518852883b76e58d80762ac451028c8ae81515411f405a88fa1d586f5b940511b5956c1c41141058d645b24f20610015974006002000c004001),
  (0xe21b79ff19e0d40d803, 0x954a9b1bda51c1c45853ec800c004001),
  (0x710dd555a00360644850d119e2b83703505c09c0a803, 0x14a42661d4a085b70657154913cb72ac41b03734c4220b3fa87511fa0e51b596154dc65a039b3c9974006002000c004001),
  (0x8c2d1969abd470800d81a0324644a313f0dc0d41982e05209c0a803, 0x7b407a46d2a6cfb22a43ac92dcc0e3600bbab10b9e95129b1098c423c16e72a089f63ce0a88dac1c4531193082c6b27d016c8c69974006002000c004001),
  (0x46168cb5569abd470800d81a03245189f8350660b80a803, 0x12d84b21b898400683ce1dda1ed2002d46e78c20c8e0c1374285db98a6c08a0a145c8cba002000c004001),
  (0x8c2d196aad357a8e1001b0340648a30350660b80a803, 0x9994a48211d486f8cae64750b8aa489e5742dcab106c0dcd0ea19682a23c13e82a085a862147ea4000e4dd00728dac1c41141058d6450a2d918d33c9974006002000c004001),
  (0x230b8d5a68e0838a106a0b813003, 0x6dd0b511f43ab0610450c8e1bd002b2e8004001),
  (0xe356ca844707f86183506609c0a803, 0x5a87596e193e03c66e850b9480200abe6e00a91b82dbe27d814464c20b1720098a7836b2adb6d9af43bb0399319974006002000c004001),
  (0x3465b28e0d01070660b80a803, 0xdb81d2a408eb22a416a23f5200dd33e896fc2661576e904c86b6dd11af0de08aa5c61ad0a1426231a1b60dacb081146db35e8b32da46e4b3c9974006002000c004001),
  (0x8c2d1969a384006c0d019228c3081a83205c09c0a803, 0x1d4a949b702bd32ba09455244f2dcab106c0dcd1e085455067d10f6878d20062147ea85c2f60e51b5838822820b1ac8b64634066287b3c9974006002000c004001),
  (0x1185baad34007fca30c314609c10805, 0x50e4d82a6cfb23600f1ab1101c6e850b94eca6c42628f03f46d60e23e88c69974006002000c004001),
  (0x230aab4706486189706a09c0a805, 0x6f11f20c54c564fa281078ca780514071ba142e0fc1b5956c22842628f03f46b020b17201cd974006002000c004001),
  (0x4615b2aa91c1fe28c30c4f85a07a0d40d015, 0x31554113e86b60e208a15006e27c9039b6f9974006002000c004001),
  (0x1fe8c31460f013805, 0x428407078cdd0a1729032e8004001),
  (0x230bfc71a9d4618a313208407003, 0x1b80abe),
  (0xaf55123818c28c1e005, 0x1ee1dd05703dd0f18cd8dd0a170030010004001),
  (0x3465b28e0d010705c09c0a803, 0x14c1b900702790309bb635b6ed3765b822a46ec1164f9a3716eb816c3da1d46eb187004c3bb03937548aa4fb1af05ec6b420b1ac84c064c2e42e30144a1e7c91b5956db48d7a6ea3725974006002000c004001),
  (0x68cb651c1a020e0b80a803, 0x18852884aa1dba51c1947d954d8d8158857451015e4fa0a7a0f68b511f43ab1ad83085b2dd232386f5ba8dc96ee0d7841635914284c0b8cdb61b58388228da46bd0015974006002000c004001),
  (0xaf51c10b18427c1a803, 0x5a8a824800f041c4114310800c004001),
  (0x3755568e1000c71860d417003, 0x1d432aaa6c5a8a4f06523e87623b71d58d8037aac41b5838822894428f15d1440a320610015974006002000c004001),
  (0x8c2dd551a384006c0d090718628c5089f0b40d417003, 0x1771f212dcde475a16c8c69b780263239ba0c56ddf28101446e255b22c8eed974006002000c004001),
  (0x15eaa24704fc630a30d80f00d003, 0x12c86e296c01a0f38c2087b0bdb76c5a8d7a3cbaa086b02a00710450b18a17002000c004001),
  (0x38c5b28e0d090706a0b80a803, 0x2e13fd1ed026e96916882986107974b612c806861043d9fedb9052029806f46e20701d5b77c9e40c26f093e91f405b18a8b503a8a82541b7803983bb0393778cb635e31313ecb8c4551ad082c6b22851930b9026236b07114c422835b6db35e8b3250f6790015974006002000c004001),
  (0x1185c69fe360684c88a30780d413803, 0x9026dc374c6b014816b18bc1509150d7883074a547408968c26675a1b611281c41142cda9b85486e9045943d9e4006002000c004001),
  (0xd196ca3820e0b80a803, 0x15e1b18ff6aa80800f0d0a062147fb74c38c0d340913e8092de332d07505a8a8331782a08b2915099855ca8e4602cdb749bc4ddd1af17188aa35a1058a145c81301b60dac66c44a0710451b6cd7a6d233c9974006002000c004001),
  (0x46171ab4c8589810806c07003, 0x1b190a02bc3fdaaa02003c30e3034c8c0a831b60388782cba0030010006001)
]
private def learned25 : Array (Nat × Nat) := #[
  (0x46171ab4cc68981080ec0d803, 0x1c63bf195ccb0de52dd170d0240e51b611299e4006002000c004001),
  (0x118569a384006486103d06a0b80a803, 0x3a8a9b32d0d8153aac421616a92a63712db9df12103c15410d6dbcc2b80050c551fe0e931098986349021b58cd81c40e408a845041635947e8125974006002000c004001),
  (0x1185a32d55a6af51c2003606486103505c05407003, 0x12964aa3ecaa6c6c01512dc9f4455290c32b8f055042a418a9884dd2902072838822820b1ac8b91bcedb8679000c004001),
  (0x8c2d196aad357aa851c2003606486103505c09c0a803, 0x4a392a8fb2a9b1b02b114a42d90ea099944815132aa0846e22d400ea8a94ae900374b79074e3a90130dac1c41141d88d645c83586f4379d974006002000c004001),
  (0x8c2d196aad357a8e1001ff360648830c206a0b80a803, 0xb652a69472551f6553636056215d06e257e2bcb69d59cde935a20d1bd0a7a16a021046a1dd40884ad5069000ed9884c4c90141200b86d6290225160c1c4114097882c6b22e400ea411974006002000c004001),
  (0x36f68caad2b1ff19a0d40d803, 0x128e7d916c85452a6006),
  (0x3465b2af51c1ff1840b80a803, 0x295cd683a941a36e12187d01b8b7ac6c04aa6d3970953a57a6f50774782a821bc20901086213131ba5bce35e16a171825601d0ed882c6b22e4098204520002e1b58a408945832c20388228de46bd1664b18da448233c9974006002000c004001),
  (0x68cb655ea381840b80a803, 0xda71d3b6e0af4a2248119685481d46f60f05504084310b79c6bc2d42e304ac3b620b098204520002e1b59128b060e208a35e8b3258c6d224119e4006002000c004001),
  (0x230b8b5a66c0d719120c0b813003, 0x61991cafc1d854180b83a88fc32aa0841c4a6e41a007437a00565d000c004001),
  (0x46171ab4d1c1fe3243081e03505c09c0a803, 0xeb23a516a36e0b869004810db02282a40030010004001),
  (0xd196ca381840b80a803, 0xabe15fa9414523a916d36e011a5243ad243121410f2910f04fa2a836f7b7b8b7e5810ab970cdd235b6f3b7b4c4235e10584c05c82d46db2400b8c36c1b58388228de46d235e9974006002000c004001),
  (0x1185a32d55a68e1001ff3606486183505c09c0a803, 0xbda0391b41e31ed26c00f450e54d9f646c02d918d1ba142eac46de0545bbe95121314d86e2540028aa0c9f60261b5956c1c43261058d645c83bb039943d974006002000c004001),
  (0x3755568e10010f21a30c5189f0b40d417003, 0xf90c5617728112dc0a26e807e156dbbe0fd65d000c004001),
  (0x16ca383fc684a30c306a0b80a803, 0x29837200e04f206106f5bc282127d21ed1f431516a2a086b654741b0075bc85370ae15006e43716f92454eb44fb02d9bc8a783261058d642602e41b60dac1c41146bd07505b231a1dd81cc0e4db62878015974006002000c004001),
  (0xb651c1fe34231c6183505c05407003, 0x10f62d46e42a086b6dda16904e0a60a7f038150106c2a430e06d00b67fb1b8b79010a20b0980b90ab60e208a35e83a852028f147c9e40c203981c9b6c50f01006f400acba002000c004001),
  (0x15eaa24704fc630a30d80680a803, 0xde127d0c555040e208a000c004001),
  (0x16ca383fc6846183505c05407003, 0x2004f86ed1d685422a4374b6f86b6df52a00dc5b786e850bb7d1be653c0da13ec5c836b2adb5e864c20b1dd81cc0e4db62878081974006002000c004001),
  (0x4615789d4c90c315c28c4c86e05208407003, 0x2d53acb70c9f01e30d7840131c98f4c83769b1e53d1b6045064e35b03980900aacba0030010004001),
  (0x1185a32d55a68e1001b0340648630c315c2641e03505c05407003, 0x2f687b4070b5084c7591b892dca80df56fb86d0dd02a10f1956c2282e450b81cc05a1df2878081974006002000c004001),
  (0x68cb651c03c05c09c0a803, 0xdc843d8b5150435b6ed0b48270a7f2bf14c0ff63710381481bbe4f20618309bf005b0ea37d854861c6f88d786f02e41058d6426002629e20d8b8cdb6028943c7760730390dacab65840710451b48d7a6f83791974006002000c004001),
  (0xd196ca3805c09c0a803, 0x6f10f68f90b9e62b21314086e25405410d6db7c17718a981c9f4df16fc93ec6bc378193082c26053c2e336d80a23bb0398dacab658407114c4228da46bd37c1974006002000c004001),
  (0x1a32d94700b80a803, 0x1bdc5811adaa08afc3716ef8b511f457a410b69cc8e1bd6f837e803ade4042076c79835e1ac84ac2602852e32045b6c36c1b59128b060e208a3691af45996790015974006002000c004001),
  (0x3465b28e017003, 0x2e13fd1ed026e96916882986107974b612c806887d30936483fa1cc4e4946062aa821adb63c62613853f9500ff63711dd81c80c805720b9410a0405404c826897098f2a9011c3601af0d7084dbf661a193082c2608116db0144a1e44a2ad8388a621146d235e800acba002000c004001),
  (0x461716af51c18d1b20bc04003, 0xd681dd52ba0d0752db8035a09106a01d6d39164afca8216a240036a99002a1df07765b70da00a81d22902ad8388a620e408a8451974006002000c004001),
  (0xe21b7abd5566445083504e06c07803, 0x251c9542d93ecaa6d44824f32520486f6a222250388b0a3a7003000c004001),
  (0xe29b79b20780ec17803, 0x5489023ee8eec79602a03594c42282a865d000c004001),
  (0x1185c6346470800d91921b20d417803, 0x255253d5367900698718cc23cb3be2421bfe90230e009dbfc3605622b34c8e4400a88dc5bfa2b847f8f0435ea824c78b500a89001dda0440a202a1b58cd889455b07114c422835b1930a144163592eb0015974006002000c004001),
  (0x230b8d5a6644c688406a0bc07003, 0xefc1c632b9961bca9021dd96e8b8602a0728db0a62114013b3c9974006002000c004001),
  (0x46171ab4cff8d91a203c04003, 0x2bf514aaf85b404d52824284288211d49545b0aa173e88b906b00d63770075b4e2983ad030cb7ea6e12a85204c410f2b51164a8057e2dd055cb863aa4092ae95060e51b60cd889458707133c9974006002000c004001),
  (0x68cb651c003, 0x42c9ea02322d83fdaaf88846471d29d6449ee023252049c024602e1b8001081db1e604ac5708ff0d78b506bc98f48004c064c28502a0eed022db60289758054da46fe16cc1d25c61b60dac66c44a2ad960ca620e408a8451af45996790015974006002000c004001),
  (0x45f5567f86389f12c25407803, 0xc429441e40ee020e95253384045a67ff4029fe827c58516b95d1974006002000c004001),
  (0x1558a104405404803, 0x7149ae320a041974002)
]
private def learned26 : Array (Nat × Nat) := #[
  (0x8beb5d5599014227c13003, 0x1dc2510c42a681e099e0d0ee041d8a3e836a98d70281343a657d10997586e03ab519152c88057006183082280fc07e991c37a00565d0010004001),
  (0x1699ff32009c07803, 0x127204944644a1d3800c004001),
  (0x45f5aeaacff8990dc0ec14803, 0x25b878d31c5020da0090ec453f1b80f38a6407303923dd20455b08a03f01facba002000c004001),
  (0x22fad75567fcc80c30b40f40f803, 0x1f21c4c3d85cf29f85dc6e060729883f01fa5322130eec0e6cba002000c004001),
  (0x8bf101b79ff26620c0d803, 0x3c80839ffd29c1012c2a014ff4cba002000c004001),
  (0x117d6baab3fe6405289f1060f404003, 0x4a98f20c4caad1e59a10d202bb7050f04b6c3702d316a824631a15ba3f51fe62170486bd31e62b28106d01d233609f156c1c811507e03f5974006002000c004001),
  (0x22fb735a6aad0f9ff32028404803, 0x285074466d4a1074d0442804db8e40c88641408a0cc03a09a2251160ad2cba003000c004001),
  (0x2d744e28404803, 0x137639011d990504055c225b2e800c002),
  (0x117d6bad35567fcc80a514227c14803, 0x50a0e8928466d1cd874cba6435320827c71c7137060dc1c1a22b408b82c38a0d1151b82037ce0750b9128ab60fc07eb818a96cba002000c004001),
  (0x8beaacff19018a09c04803, 0x3a205b2504c423c8105041d2a4589080a014ffe7fa18c0c511ee1be0e9a03cba6395059a85c27c55b2c28450ac043504c9479974006002000c004001),
  (0x22faab3fc640528a314209c04803, 0x23b41027f889e8054db0c606283921c82638c82e0f116085102238650b84f88941143741479974006002000c004001),
  (0x882aac1e815, 0xc68b548fd0720454a6ccba003000c004001),
  (0x15589f0b40f41981a, 0x2ee5cf3039098a6262165d000c004001),
  (0x22faab3fc6404f8980b40d40a803, 0x253856e8ff1e40eedc241ed288a015c221070e284046288123ff9fe866c13e225161449c0d118c0a91974006002000c004001),
  (0x8beaacff0c21320d413803, 0x13320854a444f402a88474e3a96dc0b5c5a690248004f8228cba0030010004001),
  (0xd196c803, 0x52740294d85ae2d343d85ec37c80e0130f3884c3bb03938503c698e70986bc36a98f4c81408368e107071ba142e51e703011559e0820568d784243681470bbc2625a13f79fb8b16e030aa17186d613e2ad8388228d7a2ccb3c9974006002000c004001),
  (0x8bed1d6b8c3, 0x6e015b29914dd974004),
  (0x22fc406deb649b803, 0x822140074c8a05ab2d0856c6b2354096a548b3c3c8310b8584141075620550ffe5890808dac27c0e22c2839022a8053fd3855974006002000c004001),
  (0x22fad95567f81d803, 0x11da7f90403920d7a63d59e8fd3e48c68c805aa2279581c2e1c60698c606282a448138582a88121b58cd827c44a0720454228e152ccb3c9974006002000c004001),
  (0x44155608404803, 0x27f84768202278e49974006),
  (0x1105c53755560f41d803, 0x5893fb8c9464c98f0d7b8651fa5370ae3855af415e31f1f246341572d50db027c0e408a9581974006002000c004001),
  (0x714dd4c90a4, 0x5891929fdc27c3260030010006001),
  (0x1baad95a6aad000c21060f404003, 0xaf529e9462551e4cc4261c54d0ae062a20b1ae9fd42b05b22d584906348ff47e86bd31ee1b6db06d531c9902810ea836836d19b156c1c458507204542285bf70ab5e9974006002000c004001),
  (0x6eab65489fe18a2601a003, 0x95494b3108c6928294324682895347d83130dc86ba315105a9b82b81580da1fd4ba65661b68dacab60e22c29584a0656504e10d813424f70ab5e9974006002000c004001),
  (0x16caab3fc30807003, 0x35d3ec05614049ff05988ed04001d22a9bc462a35a4d81fdcf9231a4db276071c3921c80e44c80e1d32188b1022e1c0e30da1c3058e0698c5c54831448116fc6da36b19b04f88941142cc83f5b70e156bd33c9974006002000c004001),
  (0x2bd5568e0ff09f1301681a81a, 0x1f298ac1fc6f12813854a781ed0bb81442da358039b848c0e36b2ad94c4b1862118a8a91974006002000c004001),
  (0x67eaf555a383fc6c0620ae0dc0a40d018, 0x5ed0f680e16a078ceb298e70f93dc35e1b5011190531e28508a082c64ca6e4c8000c004001),
  (0x2d95567f807003, 0x54d028862a48d6c886d00a209c2813880dd02e43fa8da06b615b1aea9b86e015829e0f38a6453729da50484c3bb03981c9c3c1570aa03f8b7ea171b68db06d655b0711615c2ad7a2cc94781fa1bd6790015974006002000c004001),
  (0xb6555a383223141d803, 0x4aa4a598846349414a1923414462654d1f6041635d5370560acc5612b28270ba61b41b68dacab60e270ab5e81fa4352810269974006002000c004001),
  (0x5b2af51c1ff3620ec04803, 0x14047d9059a6c0fa231a4ec08ec7243901c8a080c8201d1b00269b0a45532217086bc5662e3204464c2e41ad0a146b213128f8dac894e156bd1664b180656790015974006002000c004001),
  (0xb65559ff3620ec1a003, 0x1c1c04556782084243681471fdd36c39032007141a222b2d0b88c6281b54c726406b609a1af170cacc5c60aa2048b7e1310428db06d633609f11281c41146bd1665b4604a6790015974006002000c004001),
  (0x1ba2d75a6aad1b1ff32464014803, 0x383808a21256782086d028e)
]
private def learned27 : Array (Nat × Nat) := #[
  (0xb6555a393fe0d014803, 0x9b618a14394466412a88a10aca1062c49fd4feee251158d782a85a12df96e02620e51b584f81c45856bd16641fa11f2c5b3c9974006002000c004001),
  (0x2d95560d007003, 0x8ec1668205011150fb294b18d12a936e0221c9143836a6414c83889536360562386862ad913220a146b2e26098a9b810ae2402506f942e5bf28f0dac1c4d7a2cc83f5c421bd6790015974006002000c004001),
  (0x38154a6c8688c213e0ec0a803, 0x78e94c15423f4c42002),
  (0x4616eadbd69aab4007fcd914614627c3603b04e0840a803, 0x40705ec3c68da4d80f68fb207a29da54484ce282872a6cfba0e22df83f45b231a3741494a3ccba003000c004001),
  (0x230b7568eb5d69abd5568e1001ff28c28c4f83b06a09c0a803, 0x154995c7848fd31094dc2b65c22dc8d81c5215502403946d60fe18d0480dd050f28f33c9974006002000c004001),
  (0x8c2d1d6bad35568e1001ff3240d407003, 0x4a31e4c57a2b84a7a3fc9543bb54db8486c035d3179ba42b61582d9144ca545ab09238a835e98f0df0d6ca06a170aba0440a261c0aa94786da36c1b58cd889455b071039022a5bf1058c985c83590de8015974006002000c004001),
  (0x2d955630807003, 0x15b1b816acb4c31a47e86bd31eacf1b4387038a2a30689685c5635e098940cb8c15448136d80a28111b59128ab60e20720454228e156bd1665b70e21713b3c9974006002000c004001),
  (0x5b2aac07003, 0x3848c5e6e94db94a9c521af4c794384163261722a6cfea3601b4056c6bc370098940ca6453729d8eedb6c051408943dc42e2c71386f8b66a172e305501d251e1b59128ab60e22c2839022ae156bd16641fa1bd6790015974006002000c004001),
  (0x5b2aac61803, 0x8fa0da8b5131aa9a0268329c0a2131d59fd54404412a603086d06470ad87606e00311ae94c85141585370550b2653729d8edc04c53c1e70db46d60e22c28454228e156bd1665c5a0fd4a20eec0e60726790015974006002000c004001),
  (0x230b755568e407803, 0x14ac0df1d48998c8e8211421150af25893fa9fdc27c5852df83f5974006002000c004001),
  (0x22f2d955631804003, 0x133037d042a5622a1f6528e4aa54d893d4442d951b99286c035b14284c5b6c3a70130ea559cd5116a240036a99002a0bac2ae8120da164dc5e5bf1b61128ab60e208a84506d0e156bd1665c5ce2d07eb3c9974006002000c004001),
  (0x8bce296ca5a470648630c418403c04803, 0x7dd127a6c531cd8512996cc72081140903a4c823601b591281c811508a0c985c828509884bd974006002000c004001),
  (0x22f2d955631813803, 0x1c31c904280a96d19f254dce3171788bcb6643607496fc74e80f4088dac8940e408a8da1c2ad7a2ccb8b9c5ae3050bb3c9974006002000c004001),
  (0x45e5b2aac63003, 0x69e4fd075d0205d62231c9071838610a368c15212354e9f254dc2853fb962450822f323a045c64e302d983a4b7e36b09f11281c81151b435e8b32a176790015974006002000c004001),
  (0x8bcb6555803, 0x128e2d92552514c426261058edc194a9a3ec0b512001b5702a63450a35d5370134fea1582eb084caf43ab2bca880aea4412a6030c184e331b68dac1c458508a0da1c2ad7a2ccb8b9c5a0fd6790015974006002000c004001),
  (0x8bed1d6b8c7, 0x2b63702ba95c1974004),
  (0x117d55a3832431807803, 0x266410a94c8a03a90ad991c2aae151b58a146b235865d0018008002),
  (0x8bed1d6b947, 0x2b63702d596981c8115002000c004001),
  (0xb6555803, 0x41089988a0a520ae20154422d7169a401b0a98e51190d874e3a9407991c1040ad1470bbd57224e2d0b8d9c6a35e12b84c40d07c94822049c6ee2e716b8d02a85c61b584f88945870710451c2ad7a2ccb3c9974006002000c004001),
  (0xb64c8003, 0x1ba070c2e40da8850f92a174c8240131c5ab29b95d4ac22d418a8570fdc3720720454228e3870ab5e9974006002000c004001),
  (0x16c803, 0x75915213dd1fa1af40888b0de20392029f44c565c32fe263cdd035e1060d6c35a3261721f28fa07c918d1380b565372ba95842b87ee0a58dc81fc5c671cb8e1c2ad7a0aa0db06d644a0720455974006002000c004001),
  (0x22fb6944e884eb1d423236c680ce1841b81d803, 0x3ea03c380173d01c17c30e9ba43c642b1e294c5332926003000c004001),
  (0x45f6d2884d918d1ba3085203d0720d40d008, 0x85692337b06c11fc1e42e8181c30653130f800c004001),
  (0x8beda55d22736464cc690c2144186e8db1841b807003, 0x6220be20d50266600f20acd1fc1b037b9bd924692c1e2b8f10226420e09d703f42a871da680a1a90c29191282427c96cf36e037a005003000c004001),
  (0x117dc7b8d6d2884a390c0980f407803, 0xf080c0ce880f2e99930aa043a23f2a113321da2d706d44a664a1288124b68812074a6406e836c225156cb060e408a826932208571d0015974006002000c004001),
  (0x117e22b6944e51c860c20980800a803, 0x784b5c38301819a845c57f2eb27e532e378542163088a38c1c496c03b41d838006d00a212232088ec6e855b2c196101c8115090826809005632638e800acba003000c004001),
  (0x8beda4eb8db18c08407803, 0xdc1ba10200473229114a46002),
  (0x45f88ae3dc6b4732663461003, 0x1c0447a38641006e0b5c6e93240a99434e4071f8851c7c82340938f542e01d06196d051432d1758484a7a45654b95ec1d25931b7959c6e836c225160c1c811571b966cf92a6e71d33c9974006002000c004001),
  (0x45168e6c8d01932181b804803, 0x12895610242146cf0e2c7229d14ec08b865a8112c9912822a7c9003000c004001),
  (0x1a39a028e09c07803, 0x128a04946e44a1d4000c004001),
  (0x38d68e8e061003, 0x4c018cc79217c41b181d0266670f20704eb890818e0a98a56db8721a3f83606f337a242836ada77212acc5dc3301b796b4b345a71c10df9c82a174c8030c1345b41450cb4a7a4562bd959c288109074964cf92a6e1ba0db06d644a2c194c41c81151c00e0466e35871d33c9974006002000c004001),
  (0xe19c22ce55689ce91ce3263746d8c207a05407003, 0x31105f10c481336b879038277f1751bf924804e15ea4b0f022b62251f252408fe003000c004001)
]
private def learned28 : Array (Nat × Nat) := #[
  (0xb3955a273a8748e718d1ba3100a008, 0x10cc5fd0ff860cc3274d4921bec36a98f4ce26403601af0d88018004001),
  (0x386708b3955a273a8748e719331a3746d8d01840ec04003, 0x7d4c008670be2490c3606049486e057a2ac3748235c8ae4604d204813c44a07d2680634cba003000c004001),
  (0x230b8f70cd1d6719331a3081d803, 0x28107246a9334877c0608620361dfc38228932119110228604d024b1c8e56b2a09168b3aa8708c8dc865a2eb18c8dbc2b88122c9a409c6e52b2d591281c811508a0580f92006002000c004001),
  (0x1185c7aab44e784eb1d439c2f004803, 0xa041c91aa4cd21df30221a042838638008ed42e82006280781f686065d0018004001),
  (0x68e8e061003, 0x374a4803701b1724a670f022660351921c905bb07424b14340f62b595048b457f0892a1c6e415c0a396286a636f0ad97102c014a1c1b9105d614408496acb2658d3e4a9b8b1836b071039022a38019b8d61c74006002000c004001),
  (0x38f68caad1399331a30804003, 0x3706e93240125c8e59d2dd84641d02d807b06d41508054c8286934058902a15048b457f286044865a2eb1a986d0b54a872c88de828637b0a20dacab658407116141c811508a16f029a1513e4962d974006002000c004001),
  (0x716af0d890f, 0x15f870610a2bd8db000c004),
  (0x44e51c6103c07409c04003, 0x1b837499205d6a1a2c88e9822adb8003000c004001),
  (0x22fb8d44e64cc690c1841b807003, 0xe3d2da0cb45d653d22b2a5c1d25911b6039022a59b53733c9974006002000c004001),
  (0x22fb8f71689cc998d1840f004003, 0x4930aa0a8212854216dc5d414a1c19ba5c9c529409393542eda7061b930a1628a0da03a4b2210a1b61128ab60e408a8484b1a7c95371631974006002000c004001),
  (0x8c317dc7b8659ca911398d28e340610a20dc0f404003, 0x6d715b2188c4417c40987911fc1b00e09674dec77908ca48d2589994090cb45d63192a09168a1804909406d0b220d054201686d844a2ad84542281214820ba8370006002000c004001),
  (0x38f68c89d1219331a30804003, 0x83cc42a841e315052466f772804a0b76aaa2db8528706e4e4090125322552727942d58c37172596702302d648006d53200540da03a46f410a1b61128ab658407204542287f10a68484b1a7c95371631974006002000c004001),
  (0x1c7acd3a66c8a39061ba3085c8a4, 0xfd0354ba083a0c1987ca624a8215000c004001),
  (0x38f71ab34d918d28e418670c218005004003, 0xbfa9250fba0e001818331224b5ca420119796b8de683541e02a40ba6f644826743601b10daa63d32050c02a06d0b2a37419b156cb060e408a86bdc74006002000c004001),
  (0x1145c6a203a45fc850db1a02b85103d05c05409803, 0x4c00c70c6692d31105f07922ee409981ced0374225160ca6290871d000c004001),
  (0x45171a899101ed3a45fc851061ba340670a20b205409803, 0x5ae15f8a9811ae5441b20d4cce6600938bad2543741b5960c1c811548681b9c74006002000c004001),
  (0x1145c6a264407b4e917f2144186e8d019c2905103502a04c04003, 0x5da5ae32409450241c172a96546e844a2c1839022a1b871d000c004001),
  (0x45171ee354a2263da748a390e2144186e8c214805404003, 0xbb8ca667a51f28fc750da704220d03b8db82f12431082e564850168b6a1b80749654566a1704787906e836c2c1839022a59b1b7830d1fc90471d33c9974006002000c004001),
  (0xe3d6b9931a230804003, 0xca62ee33d28f83706f450da8fc74c3a86d382112141dc41a06d4bc4db850b966d320841486030c70605422b94f8af85c40da16542123741b60dacab658308a9f254dc58c71d33c9974006002000c004001),
  (0x1c69a21a00e81a808, 0x32406e05da6e92d7039022a049128800c004001),
  (0x1c6a9444064c8510820c368680840d405407003, 0x1601970d221ca41aa281b660db15983681b290d0f88704eb890815316b85da1272ca8dd06d65830720454b362eb18d38e99e4006002000c004001),
  (0x228b8f5a0898d019318405404003, 0x854e572e88ad03448fe196a42dcb41b837a242832275c2cc264024e81240a242070637b02a16d44a22a627397111fe1b4074b9608ae53e2be043021210a1b60dac66c44a2ad9614a620e408a8dbcf92a6e2c62411974006002000c004001),
  (0x8a2e3dc6acd57ca51131ed3ac51c8710a20c36c610a414405404003, 0x3ee70101e2038b9e17c30e92a0854e570f223f865e90a2ca81686e858329884552081b871d000c004001),
  (0xe3d66abe476758e98db19c30851013, 0x3c0fb9c0501c5cf0be1874950531215000c004001),
  (0x8a2e3d5f2263da758c98c214405404003, 0x3ee60049285f0c4492a496b9740c02bf0f1823506a90841e81aceb8e5c0dc396cb38e59485033436aa172cc26405da5b40618dec1345951bb83a5cb045729f15f0b8810c2b404242143741b60dacb0658507204546de7c953738e9974006002000c004001),
  (0x47030804003, 0x23ceb8908374b9785688fe2918cbc7045ae2d6b96c0cae59729b96008490a1c1849c22445727394f8b885b50860dbdca259c08c05105ac9000daa640222054084842c2145950da03a4fe23733e4a9b8b183801ba0db46d836b2ad960c1c811508a39286b033771d0015974006002000c004001),
  (0x117dc7b8d34264cc68c20b00ec04803, 0xce21e14f000c06de92d41a848478a06b4cc8e3c04475c10a1205b3c1c101016d01b28330888dccb2a8122d703a44b845654b959c216e4a1ba0db46d844a2c1839022a59b3e4a9b8b1652571d33c9974006002000c004001),
  (0x38f5aeaf8ce8fc04204004803, 0x6710f0981133a9e01ba160c71e39171d000c004001),
  (0xe3d669d633208007803, 0x101e43a33a19a86e858371d000c004001),
  (0x1c6a3819c30814803, 0x181133a43a2e980c03c2e6232639846de268090a085c7c83f0df094dcc05505420768c5864210a0a3065e38250b96b8b5a837419807418664411708bcb6845654b95ecace59540883a54dc0071c00dd06d844a2ad960c1c81151ac0cdc5b238672fb8e9974006002000c004001),
  (0x45171ee35c49472183406784c05203c04803, 0x6740f080c101e5d321d154021836f090b8f870464c2c5aa5c2143910ec2684de45ae2d6a764c942511290851024a171ba0db089455b2c1839022a0bb1c338e800a006002000c004001),
  (0x6c8c990c1b21b81000e, 0x196b678c9a006)
]
private def learned29 : Array (Nat × Nat) := #[
  (0x38d47030814803, 0x64f19819bd3be1c14c7a7815a436f4d0a68071e481732b9901081dc2f0a101cc699110a285d32083306182686f61112da1158af65672e1842cb2a0e93e4a9b86e63861ba0db46d85832c2839022a59b1ac3929cbe38071d33c9974006002000c004001),
  (0x71a8e061003, 0x1e101819a8c989f92eb390088aa841198e30e0223d1c116b8b5a22e0101ba8dd02137330e0504023500e830c0b445654b95ecace5954089f254dc3741b61128b060e408a8d61cbe90471d0015974006002000c004001),
  (0x1185c7b8644e51ca090c07408004803, 0x3924f023712db84a04a69994ce08504cc38650b81a8e000c549615fcad654122d2a10b7628911103a4c8236c2ad839022a12107d8269974006002000c004001),
  (0x230b8f54687ca390d, 0x2a1cad6371072045413c56a002000c004001),
  (0x230b8f70c89ca390c18408004803, 0x334877c0608620361dfc38281273424b0ad654122d18fd5085bb1968a2444459132088ec89455b08a82680accba003000c004001),
  (0x8c2b396428539c7108c0cc18416007003, 0xef80c0d528620360dc4b6e77f3bc87041d20e408ab6e1974006002000c004001),
  (0x8e061003, 0x3c0b9246e25b74ce04a04cc253410a049cd699910a0e18e0064200f218125a5bb2bf91687880e85420c28476289060a85c45c05c322281087e9a01c9204071e0227352045cbe32d09096441f636f2e239a42943833f8b99dc941090851634f92a6e2c603a46b03741b60dac894a6c2c183881c81151c038e9974006002000c004001),
  (0x11c003, 0x150e3712a095012583831b794f4a7c071039b9b021210a3e4a9b8b183581b60dac1c81151c038e9974006002000c004001),
  (0x230b8b44e72c4b09503403c04003, 0x1ac45b07fb1d8299543e64602d86d53205010da29985ec55b1db0099974006002000c004001),
  (0x8c2e2d139471860e810803, 0x142e51d0df06f5cdc1d30542a08a2435b0daab0d3200220151500b1636c07114c422853448f14047760737368015974006002000c004001),
  (0x1185c7b8b5088610a13f07403804003, 0x53c6e507ba5a496487201a36510fe50f1030b48f521382792afcff61ae29024f4aa4a170df06f400acba002000c004001),
  (0x46171ee2d421471860e810803, 0x16c1ae0ff6a645310ecccf02d647d191d0e03ab6cc80983a624e1738a20652e7053a29c8a9058223097106dee6f01103544a61282dbaaec1d202a1b6161c1c453107204542283bb03939b5974006002000c004001),
  (0x8c2e3d6ba0d18e31404803, 0x1c107102134d49608ade005),
  (0x8c2e3d3a8c718a28404803, 0x2131c4952932c36f7391ea557ead4002b2e8008003),
  (0x8c2e3dc5a8428e30c1d003, 0x4c1be323a85dce66410ec00b83a48f91ca82a445e0510da39c42505b701503a4b1636c2ad94c41c81151ddb9b5974006002000c004001),
  (0x46171eb5d419ff2160b804803, 0x14226a84378e74cda1d353a0388ade4612e239b4006001),
  (0x46171ee2d419ff28230c04803, 0x3a66a1543284c6b65411cd0e81586076058a468a680fb1b7b9d405458b1b60388a623bb039b9b5974006002000c004001),
  (0x46171ee2d4214719a30c04803, 0x56f1b799b523439d1d028394247fb18c8755cec6410ec0c5c05c05547ba3e472a0a911784a0b6e81155d80a81d258b1b61128b0e5310720454228e741ddb9b5974006002000c004001),
  (0x11855d2a250489cc91471860ec1081a, 0x36ae772890de06e262f105040c1fa5cf2c414ec2ee98f401850cc0e0d718c8a9466616d038a6401a0ac31b604f8b08585298839022a11453f9404a5253421283ed974006002000c004001),
  (0x8c2ff5c7ad705203804003, 0x56b0401cdacba),
  (0x8c2e3d6ba845043106186e05203804003, 0x21c80ea87b0bda0390ee1e33d4a63862631916c04e157e7fb08a1185320e79002000c004001),
  (0x1185c7a181461b814027, 0x2afcf5293d2900a84dd0085002b2e8006002),
  (0x1185c7aba544a11411471860ec04003, 0x1899ea4270abf3fda4e5cf2e7a73d8b9d4e454829f0dbdcf0abb0da0098b165872ad81cc0ca5251ddb9b400acba002000c004001),
  (0x46171e83462821, 0x12725481b79405974004),
  (0x230b8f5aeb3141a3941a30c3705a06a09c0d015, 0x9373bb1ba15aa2e749ea1dd4e8a720a10388b0a54823094f8a7007365d000c004001),
  (0x1185c7acc5068e5069471860ec0d008, 0xbb973cc0e62f3749448a524251b7b9f835e1b54c7a641cfa20f1750cb03685a52ad8388a62a84032949400acba002000c004001),
  (0x1185c7acc28e33461803, 0x1ba1cf252055f8dbcf520fb73f8ba8b4a1194090195cf8e7473b95006e2a8722503881c8115542aa100e63bb736b3c800acba002000c004001),
  (0x222b8d5ae640810c718625807803, 0x5ac6783fca9ad4d23b94ba074c0547f02988b54776cba002000c004001),
  (0x1c7b8d5ae51c5d0a112e0680a803, 0x3bc6702f6a0bd0626412238154e149ad31088e8f3e20c3f827493a23881c58e5472822a0da82a91f40a84c6962c5ec114026b9b5974006002000c004001),
  (0xe3dc6ad728e50c688c718605407803, 0x1900fe1d91fc1d022d57410d9c3b0a7353a00b805453e47e162c1c453106181cc7563bb736b8e99e4cba002000c004001),
  (0xe3d6ba3931e4fc3b81a, 0x15a4fc9620340190a4000c004),
  (0x1c7b6e5aeaf13998e27e24c36021, 0xc520790fe01901a10c09629383d90b482282ca3cf800c004001)
]
private def learned30 : Array (Nat × Nat) := #[
  (0x1c7ad75788e50e21927e25c36013, 0x4169c283e881c0bda1ec03203417b04508604b10030010004001),
  (0x71edb96babc4e68e50e13f12e254498350420680980c, 0xbd493e15c8f742f661049fba143e893b7430cd80b650f0030010004001),
  (0x8c0e3dc6ad728e30c14003, 0x81b0bd006512a430258a4e0f6434c1651e7d43c9904c6b65036ae873fd0b544103682979fc0fde29503806d084452028f9464c380200deba0cdd00d5068011415a2a80e98a8c42236717716d14e8a7307480a8a7c58b1b60384ab60e2298839022a1141dd81cc0e41e21098215cdae3a6790015974006002000c004001),
  (0xe35c3b7257889ceb9cb28e0b814003, 0xe2436a99747d02a05aa6550eaa63552c04d52603247563b51d806f4a3aa1f0611ba05ca58b1b603882282137368015974006002000c004001),
  (0x1181c7acc28e30c14003, 0xa3a1bd3740ed45c60c92c40410fec7f37448a7123c53307d8dbdd103691b080a827c584298aa155083bb6790015974006002000c004001),
  (0x11399014a2580c012, 0x4c785dc97a5cf01b956ca621ec65d000c004001),
  (0xe355ea2726e30c09003, 0x13205030da86d073e0a12882679d163250821620fe65a33fb04f8ab65840711fc123453321283ed974006002000c004001),
  (0x88adbd6b9ff1f825404803, 0x50b0e8d2e466d),
  (0x22d4456deced94ad713025404803, 0x1d1a5c416e8064010c5dd1a39c18a04f8b0c006002000c004001),
  (0x1b7b475ae878a38ae13025c4a803, 0x10043170841c4c7ce3e50bd98ad3205030da3a3816a0b44ec02a808a5ab43d82a04223672c5956cb0c0e408a84501fc0ff539b9b5c74cf265d000c004001),
  (0x71ee355ea8428e30c14803, 0x131e17725f973c06e1ec06bba3c660360539a9c9c6e53e1b7ba30c0e3141530340a5619800b991c3b01d32d700c542e28a2d1850479e54c2c9909c05413e2ad8388b0a53107204542287f02c60eec0e607271d33c9974006002000c004001),
  (0x89ca38a513e06009008, 0x18bcb9e5120bb86d531e99028086d0ab653165d000c004001),
  (0x71ee1d5e14718625814803, 0x1429a054b191045a39f408ba44c0e6e929486f804c64750b95292344251b794f850c20c1728c9d4e858b2250388a623bb0398b55cdacba002000c004001),
  (0x1c6b8757889ca38cf1860a404803, 0x62c6500680754aaca9610a27d414239a50b8e7c05436c07114c42280b14d015292340aa1dd8e19974006002000c004001),
  (0x71eb5d5e1031320f41d003, 0x135843c13120b87541be19b0230aa4e6d0030010004001),
  (0x38f4ea8e50d20931231c14807, 0x13e44213d48dccce09a92a632e8008003),
  (0x38f71ae1d5e1471860a404803, 0xdea0b920a43c28bba55b0ae9433599ec3bce8447b8c594e855929f0dbdd260893cf889c3201d202aa3e472a0aa1728c9ca7a48205400a8b1636c2ad8388a621147490eec0e60727368015974006002000c004001),
  (0x1c7abc4724fc6388c1020a405806, 0x24ec8601f400c80e103a36f01b0cd8a943f32f432e800c004),
  (0x1c7abc472868c794727e31c4c8810dc0a40d006, 0x93f258984912c18274b8dbd35a54a05d8015974004),
  (0x8c0e3d5e23930651c9f90b18e0a40d008, 0xf623244d4033c61279f74c07f8ff49ac18b0da031c51753a29cc82e0642a914f83681cd30d0264fde1ae1b7956c1c4531106162c10e54d2a613c8a94cba002000c004001),
  (0x71eb5d0c94727e3444086e, 0x8960c1207403233621812c400c004),
  (0x38f5aeaf11ca1a31e51c9f8990dc0f40d006, 0x7d007093b1f017a001818230924fdd341fe303834131c9ac298845135a08c65d000c004001),
  (0x222b8f5aeaf0c794727e25c4186e0780a40d003, 0x17b1ee984057293f49f3a18a5e07006a8aa0a1e5b46bf18706b620c1938ea81d258b1b60cd81c81150f1b9b5974006002000c004001),
  (0x38f5aeaf0c794727e42c4b86e0520840d003, 0x1d364174c73a70a2e064034a3dc1543161af86f8150a7453900981c411429f052008ee6d65d000c004001),
  (0x1c7acc28e33461803, 0x36a99028914046dee9d0543a486120c150bba64368e967483a286d236174029b0ab6114542aa1077607303939b59e4cba002000c004001),
  (0x2bc50889ce99cb28e30817003, 0x84c71254a6ccb61532e5566dc24001500d04810b5462c65a0eaaa5952e3611e28f015866211ad88305ca3272d4162c6d80e207204542280fa7368015974006002000c004001),
  (0xe2d5eaba44e72cc814718e3084a803, 0x712d994cba4001502d83628f00c4220f0569fecafc2f11b49fcc2080c9532895c76a3b60340a8c2662130dea868a525562c20450b180fa07d95280cc0c305da41000acba002000c004001),
  (0x11394718426413803, 0x1d32869b700d04810450004001),
  (0x716af55d21b41a754e28a113025404803, 0x3508c64ff6a125098e806d27f30820284c825841cd0e7c71ecba002000c004001),
  (0x716af55d22738a51c610a113025c4a803, 0x99002a06d4368ea2058a680154900054156c2280fb65d000c004001),
  (0x1185c5abd57487d069d33183106109812a0f404003, 0x3193629ff55541051e30f00c0e1e747f86bd31e0d7199aae866c5872c214c4b18006002000c004001),
  (0x16622728e33461003, 0x310882878a5880821fd8fe63697520151022051115ba8c1a22a3750991dd401d35433a7c6e21d8543969c05c58b09f1128ab6584071039022aa8554224b123e91c25603e81f6904736b3c9974006002000c004001)
]
private def learned31 : Array (Nat × Nat) := #[
  (0x8b5115969fa10820c0d803, 0x7929780840add00c80209f1618574006002000c004001),
  (0x1842940a008, 0x2a06d131e55b0d7800c004001),
  (0xd1d6ba1e28e3084c003, 0x5d30e990d9d1c64105a82d07220aa4ec1911022ea747fba98d083c20e29885024045041035c1a224e1088d9c51a3302d58d814e858b5398cd889455b071039022ae3707f03fd4e4e6d71d33c9974006002000c004001),
  (0x1185c7ab94285d46281d, 0x7aa55f90dd0f0cba),
  (0x461598878ff9d21302540d803, 0x1c71904e26a0e1158e7502266d73c8208ade7fb042a0494e83661468dbc6322a5128162c8940e253983e8d94e6d71d33c800acba002000c004001),
  (0x21e3fe08404803, 0x8ad022a7438991281c438e736800c004001),
  (0xe3d6bacc28e3084c003, 0x15e1fed1fee790d7baad31e641754974c3a6eaa36421c46400d2230988438a36918b81141040d74090214fe07f11088a346600d118b0938546ea8539a9d021c58b0728cd889455b071043150ae6d71d33c800a006002000c004001),
  (0x7f8e3d6baba5088784c8960d808c07803, 0xb48f5213843caafcff64611b49fc08826471d29d885ac2d53fc82094e8367146962c1c4a73736b8e99e4cba002000c004001),
  (0x38f5aeae94221e28e2644b06c07408c07803, 0x75264752802081a028d221162c228a73756b9b5c74cf265d000c004001),
  (0x88ae3d6994726e2540d803, 0x1e4a5ec21080640116ac1fe5860720454fe2cba002000c004001),
  (0xe3d6bacc28e3081a803, 0x16c1ae0ff6a645310ecccf08702c111846d27f007f191c7843a53439d885aceaf310874c08a0822eb0b54422367146bab85a6a74539b6e120010e481162c27c0e208a043150aa84756143dcdae3a6790015974006002000c004001),
  (0x46171e9d50a20d18e28404803, 0x8794081905ce6002),
  (0x8c2ff1c7ad74ea294518a11320d007803, 0x10f098e407b614c8eeb13d4845157e4616cc800c004001),
  (0x71a878a38d118c0d007803, 0x2623b29fc074a558323b6141040ad06b8ea851a2ee198162c66ca73736b8e99e4006002000c004001),
  (0x38f5aeaf10d94121a40804803, 0x207c3bc67b2ac80701122131c5a74852043c736801400c004),
  (0xaf10e10218e21004803, 0xe2042670a21988e8bd83940ef0bd8cf6e6d002b2e800c004),
  (0xe3d6babc31e634a090218e31404803, 0x5ed0ef19c105e831223bad535a9ac75a0269cdacba),
  (0x1115c7ad75789d4a08c718a03c04803, 0x9f221099acce01de3d497b13529ac21e20b886637310983f87100c83850ec8a5eeb613108e87540620c80bd866c55b3cf8e541864767368015974006002000c004001),
  (0x1115c7ad75789d4a08c714203c04803, 0x1c2888e388419084d02023a04399040c42f675b8e55cda00565d0018008002),
  (0xff1c7ad75749d50f1471320d007803, 0x1c5884d3a254c3f83ae1d663690553ac8c88d9904102b41ae0d01b38a345dc3302c584514e6e6d71d33c800acba002000c004001),
  (0x9d0a186a0740d002803, 0x4cb4d400f8c3088013e1ec8fe07fa1b48da06cc7fb53a29cc27010e54029fc48454f2a48fccfde36f1b9084c01244222090fc880099234923c186d99013975932098d50b89404ae2312c583841c41140e908a849a27908c81a00b4e6d71d33c800acba002000c004001),
  (0x38f59851c66803, 0x4e79fc0716369109baddce654d323990475239252827f1d72eba00382a0104d991158d9c51a0a9118a9d14e622f02d0439d6010c12b8355b70068129a4081a012775616d46deea54823a781d258b1b583881c811508a2a15cdae3a6790015974006002000c004001),
  (0x1b994719a28035003, 0x4041b8802c21c8a025680a94e602e1468dbc3b00822d3962ca620e408ab9b5c74cf2002000c004001),
  (0x1c7a2728e33404803, 0x1d8316191134028a2e782850225912150e7c22458b22514c422a92c48e3aec00ee6d003000c004001),
  (0xe3d0f94719a0f404803, 0xeee3690e11fc11f01de19499b8ce07f14eca7813b08121c89928c8264475e208104890441980746f699104d01cc8ae5c42b414f90223701b78a4089458575eb9b5974006002000c004001),
  (0x3fc71ee316ba1e18a26004803, 0x73a9a1c3a65d343c1ea462631909c149462eabf3fd918449c7f91b484cd4e836709e162cab60e2539b9b5c74cf2002000c004001),
  (0x71ee356ba1e28e26014803, 0x98f0bb92fcb9e0370f63a3c3a66070150f3c84e3bb0390d81d50e373f80c585460d753a0cc0b1655b07114c54e6a72736b8e99e4cba002000c004001),
  (0x38f5ae878a38a11300a404803, 0x19b43a639d2e9a83886eebf320baac62eabb2b78da54e813c2c3956c1c4a7376039b5c74cf265d000c004001),
  (0x1c794719a31804803, 0xa5075c8ea449a1be47b8341d8213c539baf8c8eebc10a0e18dd023102d23e472a0a9117849cb6a3701b7baf50220e92c58dac8940e408a845142ee6d71d33c9974006002000c004001),
  (0xff5c7ad757451c630a11320a404003, 0xb54fe0dc31b4a408a565280f1b9e437c98e4c80ea4a08a500da0340ab6114323a85dcdacba002000c004001),
  (0x46071ed196baba28e42c6188e0dc0a410803, 0x3a746122d553a1fc01c436929f0eec0e4e6d65d0010006001),
  (0x3fc71eb5d66aba28e2644706e0760a404003, 0x6267a909c01d957e7fb2a0bb10a5690c09986d12040d02c5956c228e6d002000c004001)
]
private def learned32 : Array (Nat × Nat) := #[
  (0x38f59a878a38c614226404003, 0x5ac9003b10eedd723a5013093437c7f9762bb0cdd00ad0608d9c5dc13c1b7962d4d811453983e8c8ea17736b8e99e4cba002000c004001),
  (0x71eb350f14718c28404003, 0x15921af310a63c0ece7d3d48c4c270abf3fdb9e555254155d8da5d801c5409034449cec6374011415a0d709986d14e82111770cc027836f2c59128b0e55b07129cc1f4a17736b8e99e4cba002000c004001),
  (0x1c6b2d5aeae91021f28e4281e82e03605407003, 0x12f22ba1e4babd5663671b01da0ece2b3156874c70ae37305168d5747f018a079c38a2b927d23fd2087692c58cd827c5870710450776908736b8e9974006002000c004001),
  (0x71ee356c2d7574648c19471842580a008, 0x1422d78ca4e2c58f451939d01033d2cd07b1d50e3719a0cc0b467f006b8c9d31e98e02a06d0ab60e22c2839022a1140d906bc35c162002000c004001),
  (0x1921482103502e, 0x305079c1ac2ad),
  (0x1c6b2d5aeae91021f31851c8509805c05407003, 0x1d906210228844ed09081518accb4698f02a0ae5d941b447fa410b163362ad83880e6020736b8e9974006002000c004001),
  (0x1c6b2d5aeae91021f28e4284c06e05c05407003, 0xb94dd25a34840344ed2ecb486162c1c41be736800c004001),
  (0x71eb5d5d21f28e2604b06e05c09c04003, 0x778b4667b12728fd0248341d43b31524ec92daa0901d201d1b481ccb1629022503881c811522b9710a7ce6d71d33c9974006002000c004001),
  (0x38f712b5d5d90619c3085089804e03c04003, 0x9e7090dca4045ce5a40d7093c09267940928fc8940e209e19110683a871d000c004001),
  (0x38f59a8ecc90d019a3081e02c, 0x9ce36f45012b02dc00a30f05fcb9e03a287816885492d5398a7c5dc5ac50b87bc15a0ac1188bd8a620e408a82ec6349041531ba400a006002000c004001),
  (0x46e880c910a07a0b80a80e, 0x1d949030e123fd20876819b01cd210cba0030010004001),
  (0xe3d6ba1f28e334508980dc09c04003, 0x2404bba1ef0c31874c403c94be9d08e9cab31bca0f0b5e1fb06b1c64e2c98f0d906bdda0ecf48606f9d9c83e0700cf827859b766a4292001b52cc16d532037b07481cc1348a02c58dd066c5832c216141c811508a1710a7c568273915dd76e6d71d33c9974006002000c004001),
  (0x1c7ad743e51c668a10dc09c04003, 0x5ac6783f8874d47ea3750ca0d07503a66dc24081a0ed148006d532007304d228022853e2b4139c8aee6d65d0010004001),
  (0x1921ae3080d018, 0xc5980cc42002),
  (0x1181139d432451c620a503004808008, 0x3c396a533837f1b49814b125a30c5882841862f1083a2cb9e591054068c2ee13e07114c41c811508a268131e006002000c004001),
  (0x8c0e3db1acd44e51c6203d03406004003, 0x40646317ecea68b82fa85e4b523d919f173c6fe37e3fb18b8b125880fd86a864e32576a143065a5120da1744c0e5a72c886d4b1613e2ad94c41c81154c839b5974006002000c004001),
  (0x1c794719a31850803, 0x45c17e880c8c92fc1740c6417f1ec973c6fc03a2c407bc3500ac1718af4dd208d76a94a437c02603c95048543c54960bad3405a72c88dbdda499004d0279d8e50c0da3b0822458b17b04f8ab65310720455d7664750bb9b5974006002000c004001),
  (0x38f43e30c26803, 0xc45143cd2c88dbca7c11503981c9974006002000c004001),
  (0x38f28e33450003, 0x139c6de8a025600b9208ed75398a343b00822c5b9b5c74cf2002000c004001),
  (0xda5139471a233407803, 0x48f8ed4192a1a),
  (0x1c7ad759a878a38c20740d407803, 0x2afd4c47a91d98314cf057f2c10da4fe00fe1e11a1c5aceaf0e93b58c4c1d32eb3ab8c4224e16a8b4c08a082099a9d12002111b38a3427858b09f0388228a73482143dcdae3a6790015974006002000c004001),
  (0x38f28e33461003, 0x1b49fc1ce6eb74e799047168101099108a9aeb975d001c154d993223b6815a24e1b38bb8278a7453995f06deed912b81a037a065033030c1840bb76b0448b160e276c3aed208e6d71d33c800acba002000c004001),
  (0xe3d6baba28e33404803, 0xef19acbd89f24d61084a2e78448286f837aeb73d4bae91ee3163f80dcc18a54c2199541d1036973b990432005547c8e546ce0aa53a29ccc8853e06104cd02207376b162c89455b0710451db615976c3aec00ee6d71d33c800acba002000c004001),
  (0x38f5aeae8a38c718603c04003, 0x2d83fd9ae14c4a641d999e05ac87055d9184b04369741a3e9b320ad1098bb80da0470e9bb614e624e1d506d14e80711d580a8a7c0652c58cd8b0e55b07114c41c811508a03081763bb039923dcdae3a6790015974006002000c004001),
  (0x1185fe38f716ae95120c28e30c04003, 0x7381495dba31376b1184a900713d484e051236f072045557e7fb53f83ec0e4cba002000c004001),
  (0x38f43c51c66803, 0x74cba20fe036976f148818a5231b41fbca4051f0debb75db81590618eec0e607209e0dbddac11276da9cc1f4ed875db9b5c74cf2002b2e8008003),
  (0x71e51c66803, 0xed41921bd0629475dac91e07d8dbca7c07376dbb7c224ed875d8015974004),
  (0x38d6e4da55e8c212803804003, 0x15ba3fd2503c50d78714c4298f02a03444143250da168cb1090219b04f8ab60e208a1fd9b70006002000c004001),
  (0xe35c3b726d289d10a0f19803804003, 0x198438e7924908af51842b9494901d1fe3c500596c435e621313187101698f1060d7064eee102a16d036807107481f8b1636c19b156c1c811508a39b5974006002000c004001),
  (0x23037257489d10a0f19803804003, 0x32c071c5728ff0d78f0131e02a19383503aa7f354baa58208ee24810d840a8db809986d00e207e2c58db066c55b2c20388a620e408a84506d20fa07db9b5974006002000c004001),
  (0x8c30a1c3a0d26620c0d803, 0x1051e31ff5250584401800c004001),
  (0x1186142cc41a51c8509810806c07003, 0x361916506a6d515e3b9038a0d10e9aa18b6e07e1ad8dc5dc0ac315baa1c1d23782c58db027c584071039022a11408139b5974006002000c004001)
]
private def learned33 : Array (Nat × Nat) := #[
  (0x8c30a1c7a8443e834a383d03605407003, 0x10c46d8313083c5788034940714f0092022d1505dca5bb0740d6c6142b7060ab0c2840d047f8198b1636c19b04f94d80e22c28450b808fd1e00eec37aee07368015974006002000c004001),
  (0xe3d5d22728e03804003, 0x2d2875441e02a310bb9835e98f374835c15a333178ab0ddc652902a36e02661b42d4169c24407103f162c6d855b07114c41c811508a04841f40fb77039b5974006002000c004001),
  (0x8c0e3d66abb44e648a38d01840680a808, 0x9242ff1d510281b9374a4048541ef2d4bb4cc3a37f1080bacb125910c5882827c44a0720454c42006002000c004001),
  (0x8c0e3d1394702a03804003, 0x2490ea85fe2d4a05037237f374a404b121ef0c58828c3661c4948af52423c47741e28384903156a3f8a522101968bac37c5af2c881c542e122542962c27c44a0720455dc051d09086f5dcee6d6790015974006002000c004001),
  (0xe3d1394702a03804003, 0x4341ba4efe6050f7883c31661b30e24a457a9210a196c82483712db9de924c5bb22d1505dd278a0e1240c1d02ad18523f8a521421080cb45d61be2d783a4b22071060a85c244a852c5a9b01c45850720455dc051d09086f5dcee6d6790015974006002000c004001),
  (0x1c7a2728e03804003, 0x5a93a98dfc67cce94920f10c4861930f96243f63254c786c835eeea2cdaa15dce0e818505080a832d2d786d0b220710608488b1613e536156c1c45850720455dc051d09083ec37ae6d6790015974006002000c004001),
  (0x1921ba3381a00e, 0x6b23e038a028321876066c05c3220018008002),
  (0x1921ba3101000e, 0x280ec18fcc82002),
  (0x38f44e51c07003, 0x3c396a438436949490a86fe9032b59804c065890fd968d50c18b1050830c481d33131754ba64347768e3d340eec408bbac42032d0df01c4b2207e50b962c27c44a2ad83881c811508a1475dc01bd7368015974006002000c004001),
  (0xe3d6b94718a26013803, 0x86eebf2e986d0fe01d313e0151d50a7403881f8ad055b071039022a1147700269cdacba002000c004001),
  (0x1c79471400d007003, 0x190d0801c52f083588ae990481a9cddde028146a409b701d804101c46de58b19b039022a1147773b8037ae6d71d33c800a006002000c004001),
  (0x23038f28e03804803, 0x77a1b48708fe09030ef0ca4ce066e4f001ad04883541980748aeeab13e9fc43ac9d84ed268472247e3221905de022f7563bbc24e9026dc16d42b281103883a40fc36f1ba0dac52044a2c1839022a1147773b8037ae6d71d0015974006002000c004001),
  (0x119214418680cc0b00ec0a803, 0xbbc17f0f782b0dd2908311a0d4b162f6035a0f5cda006002000c004001),
  (0x1181c7a1f28e16007003, 0x12f080615d1a407928352d59884c4c7f0022aacc6d22b90e288446ce13c3b49da1de42b747f86bd31e90c02a14f88ae5b56dc03a436836f038835cb1633609f156c1c8115778bbb9dc01c2736b8e9974006002000c004001),
  (0x71e8dd1010a20c3084185b07a05407003, 0xd202ba3f8a0d4b26ed047f8cb4b1633608aa3f9cda006002000c004001),
  (0x23038f43e51c07003, 0x1ef48080e8bba83741e1c641c033e00616b830c1d6312b39112021b0d93bd12001b5778871466014104587ec1ac0d71938ab5206ef34c8026808453e2b4139c8ae5b50748dc06de0712c58cd8b0a0e408a8451ddcee0736b8e9974006002000c004001),
  (0x46071e51c07003, 0x1d507f01b489f0278a74539bbd5204db81b781c40fc0e20720454228eee77039b5c74cf2002000c004001),
  (0x71e51c07003, 0xac90d7baad55298f320bab1dde1c501503443a6288194a9d14e45c41b7bbb84faabb77b2409b7007103f161c1c45310720454228ee00deb9b400acba002000c004001),
  (0x230b8f43c25007803, 0x1d5a900287bac823227f3fd9108c8e3a51dd9d880545d613e874c49c08205684cd024abb53a2b3c51a2ee09e0dbcb1644a2c38388a621140b029cc1f4e6d71d33c800acba002000c004001),
  (0x71e878a3803, 0x3a8323a8dc8827f02eb0da43a627c3253be0104a7440901f851a13c2c591281c411477bbb814e6e6d71d33c800acba002000c004001),
  (0x1181c794718c28417803, 0x20903bc7f01b49d2037205d1c33614dd08fb17399e4cf6a39129885024e99141aa0d003aa3f2da95a08ae3711b79fc5448a1a51b81b4c9406a0748ea90243a71d30ea06d629019b11281c811577bbb81df264750bb9b5974006002000c004001),
  (0x23038f28e28417803, 0x6de57c21f830ddf4ef92eb0015974004),
  (0x2bb55489ce906c0a412411008, 0x12485fe1081644ea85d808a86e436a005003000c004001),
  (0x46071e51c50803, 0x4cb190471281077e263409a42a301a3ec3de6221080bacb2236f2be1110186213323954074ea1b51287580e25a91bf8da4b1214153d168d50c18b10508303a662677d99280d437b40901f8b1637409f1128b060e22c2839022a11477bbb81df2e6d71d0015974006002000c004001),
  (0x38f5ae51c26803, 0xdd9830158231374a0fcbc098f324a0e44ae84112981a0bc4127482285cb6a07304d030c1d281200494f8ad04572be162c6d62f6225039022aef777cb9b5974006002000c004001),
  (0x8c0e3ca3803, 0x70daa04c0926e9118989cc9099c50d13109a81125428da4c529903181fd86fc28a17590d087e5a72c88dbddfc5d32eb00b8b101d81420a19dfa26647e01a902458b09f1128ab60e408abbdddc0e6d6790015974006002000c004001),
  (0x8c2e3d5ea0d1b23401d003, 0x10c877f12b9168b76068144aa141d08fc0a198c451e30a55d00240d41422d907601040c12c3a9b01c45850720455deeee02c617004a464a05d8c699e4005003000c004001),
  (0xe3ca3803, 0x87e6472eb02083a628f5432a1474c57f50d3c006b6ac314516a0b220fb1b7a0480fc5c477bbb81df2eff2c58db08940e20720454228e6d6790015974006002000c004001),
  (0x5ac51c63803, 0x3a6a9a49592a87882d3310a4012a61b548f0d74c4c98d7028ed101420a14213f04261bd5199758aee1022c40378a9451d0a610fc1f63851bc162c6da13e2c2038822837c1b7bc04184e6d71d0015974006002000c004001),
  (0x51c63803, 0xed321612a92927200c9a404bfca9a0f7862c3a662231301f92889452ec06d5c0a3b74c693f03b002e47e0eac37a51e10988405d654b2c917586ba371221a93818815f1bd15f81f257d08729ccb343701b30e146f05a62c596101c40e408a8451e02f020618309cdae3a6790015974006002000c004001),
  (0xa8ca38a106a03c04003, 0x1b94808ba8d6483452b91646e27173fda429448a265280f0077664a1d38ea404ca73409191c6cc3851bc1128b08f03780b8e99e4cba002000c004001),
  (0x1c0ad559a8dd18a202143406707b05c03804003, 0x1b27681c5854e955255188cc3c385780962c5ec07316cb9b5c74cba0030010006001)
]
private def learned34 : Array (Nat × Nat) := #[
  (0x648c60db18415c0d006, 0xc401862eea4043de33630e8018008002),
  (0x1c0ad54623386102e02802003003, 0x1862ee98952021ef3112554954f0638b1c6c3f60d64c7815070a1902cbbc04b163362ad84545b21b20d7b9b5c74006002000c004001),
  (0x716b5ca382e01c02003003, 0x177920617f15687bc15883d0459ba4550ed0783bc152141b548601cd32010f2a0116420450509484a021c0f92db86f94e61902d303a542e3782c58cec6cc3851b6156cb080e408abc0de02e6d71d33c9974006002000c004001),
  (0x15594718428817003, 0x4aa4a99874c44a99179a010b122eb0f782b45cc2e32d51648b1638509f039022af01736b8e99e4006002000c004001),
  (0x5aaaad2b20f32450417006, 0x102261a0c8862d3205fe28108402dc1902c9241089455b08aa5252a2cba003000c004001),
  (0x230b814ae35c61003, 0x3b4cb1642c25539b4006001),
  (0x155a2628e3081701501c02003003, 0x2a6841a0d1310869479083f3b42ab48b05b61bd2a71e16f0a390064d2026e97849d98384903156a3f842032d539a3fc1d259248114a86cc3851bc162c66c584071039022a1141b836e1e02e6d71d33c9974006002000c004001),
  (0x22e3806e28dcc18ce, 0x71754e0bcc1c811554c800c004001),
  (0x155a5846e898c90ce1880c809010, 0x6054da1db034698f0fd98b842032d2c9062c22a62f003000c004001),
  (0x155a584848dd131921a0338620ae1460880d018, 0xbea8db0d51c7931e1790bb8cf0baee3a0ad0cb5e1c16d2d51648ba2607298839022a36f16c9ba400a006002000c004001),
  (0x8c2aad1ba3144c340670c418608810803, 0x237057a5f80469740c0e6320bc85fce3c5d746d80e807a1ef0d402b1e1e50e7868f387b498c2130bac2be37a2c903e4a7e58b17b1610a6211553996686e09901dd81cc0e4e6d6790015974006002000c004001),
  (0x16b94704403804003, 0x15324aa19aa52500861f2ff96243f61aa194035c64a71e4c786c835ef0c7880cb4a545132d516486e2f082ec06d532050507ca9cc37c1b42d30cec6cc3851bc285cb1613e2ad96101c8115780bc0cbace6d71d33c800a006002000c004001),
  (0x2d728e08804003, 0x6724c80b855a1d8045bc100921b54c81415024f1107c84394e61b42d30d986f0a172c59128ab65840720455e02f032eb39b5c74cf2002800c004001),
  (0x32431017020, 0x63a01702603b0a6c320800c004001),
  (0xdc555a5944c5fca38d005c03004803, 0xed321612a929e6014a0862cc4c94324682895382103b31db0b243661c2962c1c8115780b9b5c74cba003000c004001),
  (0x5ae51c11003, 0x128662424687ec1448f854c870866af142ea94a837c80f323876065a02e21a96491f215f1bd0dc472a5692b5027013209a789a041e2410307c84386e0a732cd16986cc3851bc285cb1655b2c2039022af017819759cdae3a6790015974006002000c004001),
  (0x2a344c51c62803, 0x4a19234c481fb05123e15321c219abc50baa80f325191c3b002e2aba3e442848802406d0a045d321a9ba03de03d1f50cb45d617a04e057c6f459225f03f4ad23715399668ad43661c2a85cb1655b2c204546e0f017818264134e6d71d33c9974006002000c004001),
  (0x381556898a38ce1481b017003, 0x236ce3c5f50bc8f68b9e60703d10b095495331218b811632d0fd86a855a59219d8e14b1653108abc05cdae3a003000c004001),
  (0x8c2e0555a584ae8dd130ce1881681e803, 0xf0e2e785dcba26072c594c48584aa736800c004001),
  (0x381556898a38d01880f417003, 0xe401934a4a404bfc1ef0c5986cc3894f40a1db035e1c2408a048c8864a0ec00b92069044a8bc6131ef174db94384202eb78996486cc3852c5912822a990780b9b5c74cba003000c004001),
  (0x702aad2d22628e31017003, 0x1740c645f80bfa370b9e03a1ed01e885894f30da048c901ef0d402b04622bd3748235e329b72870bade265921c2962c5ec44a2988455448990780b9b5c74006002000c004001),
  (0x716b5ca391906a0b80a803, 0xb20f5e101be782076005c90403995008b210e539a04542e3661c2962c894f03780b9b5c74cf265d000c004001),
  (0x1c5ad728e0f017003, 0x462d8502cbc6c55a08b4c80aa1e2c12808716dc428a732d303a542e3661c2962c6d80e408abc0de02e6d71d33c9974006002000c004001),
  (0x1c5ad728e0d417003, 0x41e1c64364814784116425210e2dba0494e681107481246763661c291281c811578e3c05c74cf265d000c004001),
  (0x3815ae51c17003, 0x23e06581c23511fececca0340927f13728204198e48c946440daa645e3af1c0ec00b920807300e9500ad44591b8bc6888c50e78abc4d320f1608729ccb4c3661c28de0b1644a2c2039022af01736b8e99e4cba002000c004001),
  (0xaaca386c06808407003, 0x6b240c0501c502a8760c8605c32226dc72058b19b06d5cda006002000c004001),
  (0x880d58c90a4, 0x162464a80419a84f86500d70030010006001),
  (0xdd1b9b5643e5f85280e, 0x3994fd20615f0e10cd5974002),
  (0x1c037355651c3605a05c08407003, 0x1a541f8344546a9a10698851fe07329f8f212987685569160b6c37a54e1d981a052a79086f835ea730749fd4560a174088d98b1633622516101c45850720454228a990832a602460fd781bc7de02e6d71d33c9974006002000c004001),
  (0x5ae51c17003, 0x289074e64a323876005c06724ca049e4498f79016a86e210f54cbc79e2699078b04386e0a732d3285c6cc58b225039022af03780b9b5c74cf2002000c004001),
  (0x1921b631813021, 0x4737408c4c8a002),
  (0xaaca394318808407803, 0x1c36a8130249ba4462648313a6d098aa9a31489383b028706819294483a77923c0c5142eb409164870a58b225038822a1144c83c05cdae3a003000c004001)
]
private def learned35 : Array (Nat × Nat) := #[
  (0x28e464861060b40f41d003, 0x3b05e0325162d07e991736800c004001),
  (0xc90d00dc0f01d038, 0x37660c32482b04622f63748018008002),
  (0x2a344c51c2d02f04608407803, 0x3c1070cd853740ba8d647fb52ba9407526470ec1789082f2710a3c9906883912984a0b6e4591b8bc944cc06a450100c016057004a85c8860f91e029cc55a81201503a46cc3851bc162c6d844a2c214c41c81151b83c05e2ce6d71d33c9974006002000c004001),
  (0x230aa34b451c6883d, 0x56a1b8a645448004),
  (0x1185c5abb5465fc1e811, 0x20fcef45b7074839022a45965d000c004001),
  (0x546898a38a505e08c07803, 0x3138a293685921b8bca8bc043b54d1db049c218409a638090d853740a3c4621d80410a1c00e0523208144368f2822183e42baa732cd204893a5d3015263c6cc3851bc162c8940e12ad96101c453108a8451e2cf01736b8e99e4006002000c004001),
  (0xaad1317f28e1b02d03d05e08407003, 0xbfc18b4a49c8032681448087bcc3661c4a792a953837a2db1da00d63cb0d7a045e3e3bb1080bacecc76c01503a4b243661c2962c894584298839022a1231b83c04aae027736b8e9974006002000c004001),
  (0x8c2e2d6ba372fe0ec17803, 0x359da02528352db91641d210e07204554e6cf265d000c004001),
  (0x5ae51c52803, 0x61b0f7a53c954a9a1730a8cdd2f2c17596486e2f2d3209db03b01c20142431204027795a63d320f1648184387803bb53996980545d61b30e14b160e2298839022a114791bc05cdae3a6790015974006002000c004001),
  (0x2ab44c51c5206c04206c07003, 0x2524c3271e0d92044c869b721d92a953233540207151fc589196974c3f60d6194035c55a3252d51649e4633b1c2962c66c13e225156c1c81151b7bc04776e6d71d33c9974006002000c004001),
  (0x118a202281b00a008, 0x2e9c643641b5),
  (0xe2d1014828e450830c21481b010803, 0x27f0ff632c3510760bc2840501990d0663924088715e6081247f01a01ac2ad12b8cec70a58b19b112865af0148239b5c74006002000c004001),
  (0xb5ca3803, 0x17843b06a2420280d0666431c92045e608ff15e0cb0ff65947989b5506a1292db91646e2f2f3202641e2c1c540901a07760d612b80a8956f2e79184394e65a60748cec6cc3852c58cd88945310720455e02e6d71d33c9974006002000c004001),
  (0x51c04803, 0x12386261cf174d39c4343208e3d3406441050a10b1014c4088dbc6f837809f1128ab65847993c05974006002000c004001),
  (0xa3803, 0x9462552a68f260d10e2a4a056e2bd494a3fc7883bb7091ba4a5262f293187037cf0416982a0a261af1ae86d531e80a2d926404142841718c94b6012454383f01fa5012c404882981b450b8dbc6f834d1c28de1e66f027993c04b1636d19b04f8ab6584071039022a114736b8e9974006002000c004001),
  (0x15ea210780ec0d803, 0x1e22a1924c2a315424082400e208a0eede68cba003000c004001),
  (0x1185c7acc52287c4c89606a0bc07803, 0x3bb0b6074c143792115087e2eb41101446de11a140162cab658508a9710bacf347368015974006002000c004001),
  (0x461598a451389912c09c07803, 0x999042a5122a200c286a1816c0b4ceec13e2c28e98752006002000c004001),
  (0x230acc57aaad138a10740d40d803, 0x42f1b285b04490a1a8ccaf26470e9bcdde6c2a34802b286f02d92c2161422810207e83e81f60496dc0eede68cba003000c004001),
  (0x46159aa45138c706a0b80d803, 0x251c9547d854d0d743a680a49595dc6f837816995fd2000c516c962c6da13e2c203882280fb2bc95c07883bb79a39b5974006002000c004001),
  (0x461758b5966abd506968eb1371320b807803, 0x86135c29608b41d31be2865430e6d),
  (0x222bac5aa89c07803, 0x1330379042a5422903ed974006),
  (0x1185d63885acb355ea5a44e7581e03505c06c07803, 0x251c9547d854d0d75014f3b3e98a8de742d8169850d20092216c8db427c0e22c2845078858c1ddbcd1974006002000c004001),
  (0x118566abd55689d1083c06a0b80d803, 0x4cc82106f91514acf3c5138e9c74c3a97923ce45d60516dc094c2341202ad8454b180fd79a8eede68cba003000c004001),
  (0x230abd55689d108a10780d40d803, 0x128e4aa3ec2a686ba2a340528608a437c1bc0e988b4f2422a007889643f4111759e7adb879c3cd45a62eb028a4002342d91400db427c55b2c2038822a1142c603f41f63bb79a0015974006002000c004001),
  (0x8c2b5966abd55689d1003c06a06c07803, 0x4018b614a2f3a1330e9c752a18410a089e482a3169807818aaca175814520045a2bf97002342d914004f8ab611508a0d34b180fb1ddbcd1974006002000c004001),
  (0x230abd55689c5083c06a06c07803, 0xa281330e9d04264722595c1e7ef384091129e7ccba003000c004001),
  (0x1111c53554ac8dcc91191840f01d808, 0x4a69c082fa82515ea4a4c383c444922282c844b26da404c427de4050b9841a35d3ee2a186b62a33e58c682ae902091878c6da36c07104506e294c14f9495974006002000c004001),
  (0x230b8a55689c5083c06a06c04003, 0x3c85560d755344aa7a08aacb7a34d1b31700fa69224938f1023ea861520a8d2041be50b819837af4079f0d6c55015716c8480b160e51b603882280fb1ddbcd1cdae3a6790015974006002000c004001),
  (0x38a55689c5083c06a06c04003, 0x6f099947a8211d406f8c8ea172bb1144fa492249310a8fa8a852de0da470af42154055c5b21201b603ec014f3471d33c9974006002000c004001),
  (0x1c5aab1840e804003, 0x4cca3b4108ea1e481be17586d142e11a2c5956c22a5732273cd1cdacba003000c004001),
  (0x46046a89ce903c07606c04003, 0x12ec7021e49f7d5602aa49388dc6d09012df0b946b87da2d18d846d21333ea168924c2a51518aa12045bc090162c1ca0e208a0e14776f34736b8e99e4cba003000c004001)
]
private def learned36 : Array (Nat × Nat) := #[
  (0x55689c5083c06a06c04003, 0xd85508a961e20f15e8a11f1528c5c28a9022d03d10b783852dfbd0c5a690009f03882283bb736b8e9974006002000c004001),
  (0xaf51221f3a65f80d803, 0x3c45428cccfe610407d9f2c6605841e2bcd1c74cf265d000c004001),
  (0x1662bd44e60cbf0a4, 0x5be4041fd8b1e5881948c946683330a104f8b0aa8508103ed974006002000c004001),
  (0x1ba2bd57489cbf0a4, 0xcd101058f2df0ca4fec1452c49620b783250ae84f8666cba0030010006001),
  (0x16b2bb550891069d22be0d40d803, 0x4bf075ce8e3c94110cf86feab12289700fa49224918b645001203ea0df46f859b79a33c800c003),
  (0x38a6aeb5d1895f22a0d40d803, 0x1c652909562550e142b27db54cb8e99e4003),
  (0xaad138a106a06c04003, 0x6541472c716f900e15f19abd2c3ae5bf4110cec70a44b2de96f1e94f470d93d24b3458a2c49620660325194035c64e98f0d7a3f5e8c0540da0a006341202c584f8ab60fa07d8eede68e6d71d33c9974006002000c004001),
  (0x16ba273243746d8d119e0d40d008, 0x10b12987dc54d0a8c5508fd0d7a63c3f620d30fbb4cc4290229906f8b7e0261c2bc91c742100da05b542e11a090156c1c453108a8450ab85bc2b8052ca24cba003000c004001),
  (0x885069d23643441d815, 0x4930aa11fa076),
  (0xb59669d332435c6101a, 0x2153b4c6f858810504f8c42006002000c004001),
  (0x38a5acb35121d3, 0x15046fe5891a98df0006001),
  (0xe3d5da0d3a630c370350520840c003, 0x28a0de87b28b60bda0383c69983e91430a7007916c8c68b08112542943de68cf2003000c004001),
  (0x8c2e21aca5744a2b83603c0760a40c003, 0xf691b407a3ec2a68546526169a1ec2f680e16c84f81c41140f19495e68006002000c004001),
  (0xb595daab44e1681d8350420680a803, 0x13604c53ec2a683d851118a2639c24f521aea028a7253b1bc0e15ea262b3740d584142e32c43d4079a535212a5440e4f4f7a70840a3a11a18d0480b1636d09f16101c411508a1f5150a0fd07d8194a4a50f280bcd1cdae3a6790015974006002000c004001),
  (0x1559cb14206807803, 0x768a333238099974002),
  (0x89c1d00e, 0x50b947437c1bd002b2e8004001),
  (0x2d6576aad138a106a06807803, 0x5761be1f48b109221053d3cc4221048f191c2342d92c584f822aa8507dbd5004cf34736b3c9974006002000c004001),
  (0x110a0d3a46c8c90dd1a20ec0d008, 0x6d2f532e01f40b467d31be0a8d244f4d47e86d45d61af3e5a6402342d94c78844b1005479a38e99e41fb02288284181b40b6a408c3e62109f156c1c453108a84500ec006002000c004001),
  (0xaed55a271420d404003, 0x1ea61af4c78c94b10f5029abd3deaef557ab1f51e9a5011080cb45d605108d0b646341202c584f8ab6115542bd301f6f34736b3c9974006002000c004001),
  (0x461710d6555aa94ae8945709f0b40ec1a8290420680c003, 0x4d81314fb0a9a74594446286074c73d48c5650109f8c9463413e07114c4228588287bcd1974006002000c004001),
  (0x2ab5526406209f0b40f41a81a, 0x14443d8e1218a263827c1140030010004001),
  (0x230ad6556895068c313e1681d8350520840d003, 0x43d8b4c2f65264070a8c3c6f5a5650de0a7280a1aebd646ac9511ad9094a0215729d8f345b258b1b68db027c58408a0dbcb7e0fd2c401c8a4a50f79a39b5974006002000c004001),
  (0x1185c7b865986405706c0780ec14818, 0x9668b34b81dd85b087b0bda0382282a30f19494004001),
  (0xb595d2ab44e74c618a106a0840d003, 0x86485b4b71cf9d1617718c981c9f4f5c5433d406f8f5b315883c28653b3741475eaa1bd7aa06bd31e0ad06b8bc46663691ad84cd0221571e6962c6d844a0711614a6211407e83eca6a91e21281c8a1e5017368015974006002000c004001),
  (0xaad139d31420d404003, 0x6fe5732bcbc9004cf554810a8d50cf4f47e86bd31e5890a187ec41420f106187cc42f5d1083d34a0232d17584cc36811a16c8c68b1613e2ad8388b0a11508a03f5e98f5879a39b5974006002000c004001),
  (0x38757aae84c03c, 0x1b49694b460e21528a8c006001),
  (0x155a271420d404003, 0x6fe5732bcbc9004cf554813d7d1fa1af4c787ecc3e5890a1882841e20c31081d9e98f5e099bd60a0232d17586d023431a2c584f8ab658508a84501fa0fb79a39b5974006002000c004001),
  (0x55689804003, 0x9994a48211d486f92042a347e94d489c15a0d7bc9142e98f2b9957c2b20d717586d06cc367198046863458b2ad84542287cc3e58dbde68e6d71d33c9974006002000c004001),
  (0x5560d404003, 0x1e2a4882247d2542914851e37c1be9fd889644c015208805c9040390f340625880ec0a1010428607dbd81ec228a08d0b6450058b09f14c422af34736b3c9974006002000c004001),
  (0x1185c6a2713e0f01d803, 0x6571550f00c425342dd170d5860e51b603e99e4cba0030010006002),
  (0x4606d28d51383c07606c04003, 0x1e8a3c5),
  (0x44371aa1141a3544e28c4f86c0780ec04003, 0x7b207945b2488fae53a0bda02d01c5332129885ec8a961b0bd8cdd051d16c8db01c40fb0f18194a4a1b579a0015974006002000c004001)
]
private def learned37 : Array (Nat × Nat) := #[
  (0x36968e89c5189f0740840d003, 0x1da832418af24175a47804c11a2c584541f66217aabcd1cdacba003000c004001),
  (0x886dc5138c7, 0x2bc202c6d80fb2b8b2e800c004),
  (0x22fbac6e289c07803, 0x1330379042a5522983ed974006),
  (0x110db8a270740d404003, 0x4cc82151d1131016f681d40ea5e48f677aa8bac0a211a2c58db0ab611579a39b5974006002000c004001),
  (0x1c3b7050633c1a819, 0x830fe66211b4909cf9c7d62c5bd89e68e6d67905b49529221bd2a58b4a4832c20388a627d765d000c004001),
  (0x38d6e0a1141a2718c0e81a803, 0x82113311354a2ac31b0bda802e3a97920bac0a21980df04685b258b1b6156c22aa1779a39b5974006002000c004001),
  (0x980780d404003, 0x14f667b52a58fac36156195c9ed6f697b2847c4182e51ae0d6c0a27cc3e81f345b258b1b6156c1c42a41528a8ca1ef6279a39b5974006002000c004001),
  (0x3876e087cd819106a0b80d803, 0x7b500283aa65a16c8f01e68006),
  (0x42871adc1422273ae43c8109606a0b807803, 0x32a875552ca4c064927123c6217b68d845aa20c2bdab0cfe637a2c58db0b080e207d39b5974006002000c004001),
  (0x1185c3a2726e31c4a803, 0x3c6310a47876c1051051ff525658853286f427c5844019feca3a57207d8015974006002000c004001),
  (0xe315522718e25804003, 0x48f39b8c423c03628b6041ef6f0e9aa086b62d32bf06f4bac58b09f03886d27cd3e70dc4a3a43f07d030de68e6d6790015974006002000c004001),
  (0x22718e0d404003, 0x3c57b324ac3a67d01050b8c6b85884058df82085780a6bdb9ee03b0169a3e87561bd03294740a25d60629f34b1636c09f156c22843f2b9287cae20fb0618309ec4f347368015974006002000c004001),
  (0x88ad1d0f19018e2580d803, 0x1e4a5ec2108024030b58d0e3c20e98b4cbac13e2c31104aea0fe07f8015974006002000c004001),
  (0x222b8f5aeae8c80c71320d40d803, 0x2d83fd9ae14c4a641d999e1df087023096086d22d63f81fc5ee42d50de95f120006608a030c77600565d0010004001),
  (0x71ee196ba8412c25407803, 0x1ae10e0a641d999e05acabb2309608b0e2d81b0800c004001),
  (0x44571ab5cc80c718625807803, 0x3b274083201fc7f00618b55974004),
  (0x88ae3d6baba508640638c312a0d407803, 0x33c0ecc5aca6255d9608ff63697ba3dd51f43ab2c38450184cba002000c004001),
  (0x1185c7b8b5aea109f8a305003804003, 0x93d3d48a84a4aabf73814808c2548374021437a00565d000c004001),
  (0x6389906a05404003, 0x7439fe84102d51b41fc0fde52028f90886d2f772978a540e051930e06f5eec1d301501c8c42f7302282b44223661b38bb8f987cb1b7bdc43681e23e69f386e258b070956ca624f20613d89e68e6d71d33c800acba002000c004001),
  (0x71eb5d5e2394384fc4b88e1061b00d013, 0xf742f661015ca4fd27ce8619b0c2400c004),
  (0xd1c618970d80a409803, 0x2f687b407045079e42703932e8004001),
  (0x4085d80e, 0x6e87200e0006),
  (0x5aeaa93a8c613225c3601502603804003, 0x15524f83bb1dc5cf4e7d3d4a4dd57e5482a00da4fe0f797bd370c0d252f7bd9870dd00450568eec0e60721088d986ce2ee060a400f961be028962d4d855b08a052cf9a7ce1b8a85c36af34736b8e99e4cba002000c004001),
  (0xaa93a8c613225c3601502603804003, 0x1fd85e258817282b45c66e840705ed0f63cd21294cc6def7c0392400b1613e08a1f3836af34736b3c9974006002000c004001),
  (0xb595eaba448640630c30d80f01d803, 0x12d8ee25403740b61efa371056a00dec42f11b486d4fec02029a14cc1f40260f18a8442836f2c60a8c776073032949400acba002000c004001),
  (0x1185c7ad743c2644b02902a03804003, 0x4f85549dd926e76216c0b58ff67f91b3b9e4a90a7371d33c8008003),
  (0x5543184c86c07803804003, 0x7ec10851a200900c2d63b113dc30487d1e794dc1fc0ff3f80da406cf7f37414f815a3661b38bb8f9614b7bf149806e1ec16a8b4defa5280f181cc0e49020df0a84b1613e2ad96182287ce50b86b9e68e6d71d33c9974006002000c004001),
  (0x116a22b735ec8004c896, 0x146a2d640328d05a636009f056c00c004),
  (0x45b758d1c07803, 0x4cc8215299141974006),
  (0x1d62f65aeaf55510e13225807803, 0x2e21d886d22d63f81fc5f04f811b30d9cf947cb1b8052cf9cf3471d33c8008001),
  (0x1185d62d657aa0d2d1d626e26407803, 0x1e7482200f03ec8b437c1400dbceeca1879a32e800c004),
  (0x461758b592d1d613225807803, 0x266410a94489a80316c3e114302d316a84f86dea19736b2e800c004)
]
private def learned38 : Array (Nat × Nat) := #[
  (0x780d404003, 0x104226651d1130fec3697c28dbdf062d550ca8605a69001dd8ea47503a71d3009874af807923de1ed82eb0da1f3823458b09f156c22a1140d7143dec4f34736b3c9974006002000c004001),
  (0x1b9ad857aae9139831a22d41e808, 0xb34f49198035d31e1af47e94ccaba58c65d000c004001),
  (0xe355ea2712a0d404003, 0xe8b30390947768fd0d7a63c64a5102c41fd9f0e3144c7140436806218d0bd827c55b2988450b367d002dbd89f0cf3471d33c9974006002000c004001),
  (0x1c6abd44e0d404003, 0x3a2cc0e4251dda3f435e98f1929440b107f622620883a6f8818a2638a021b41400c6827c55b2988450fa0f627c33cd1974006002000c004001),
  (0x1c6b8744e0d404003, 0x14e8fae998286aa583dc80b2999bc4b9e3e30bb981ca7a4251dd81cd1fa1af315a63c62c20c1ae0c9df1298e28086d063458b1b6156c1c453108a03e81f6f8679a39b5974006002000c004001),
  (0xe3d6ba1927e2644086e, 0x81d0c121f403203419b04508604b10030010004001),
  (0x5788e50d2183fa3144b87b0d80a41081a, 0x181823039548c243177c30f8127e93a0b680e05941b5298852127047665d000c004001),
  (0x2302d75788d8c80b507a0d410803, 0x14e79f1712878f6230a7c607d127605b7c587f8ff49ac1b4145ca5e1cd3f78191ef661c1dd81c8a0650404c925920498e0460114b1653108a0b544f814818b08446cc367024954810a50f736b8e800acba002000c004001),
  (0x8c00d404003, 0xf9c2109d7401201862e7130f6173ca7c5372138f942ee6071dd81cd1fa1af18a18ad31e98e28183f81fe7f07c6986808a21106b8d9c6607cc3e58dbdf143611b486d0f9a7ce18d162c27c55b29896182283857b13e19e68e6d71d33c9974006002000c004001),
  (0x4615b0b5d5518328c2604b835, 0x12743172a42aec6cca7308715000e69002c384506e2cba002000c004001),
  (0x461718b61551903065185289812e0d410812, 0xf8ce725403158c6441e177401a63ca6850107d0dbc0e65107c7a40062813e08a1f346e2cba0030010004001),
  (0x8c2b614218328c31437021, 0xe7d3d48c4d57e1381b31fecf96504280b2e8008003),
  (0x44c0d404003, 0x43bab54f5211955fb9e9cf201f3038eed1fa1af4c7a6388c254855d835df221b41b30cc0aa40853e68c68b165872ad94c42287cc3e58dbdf0cf8e7b13cd1cdae3a6790015974006002000c004001),
  (0x14a0d404003, 0x3e41d166073e80d6d58653421292811fa1af4c7a638a02f927c306d063458b1b6156ca621147c73d89e68e6d71d33c9974006002000c004001),
  (0xd404003, 0x199aae81ae3273e73e4df1cf622c5961de68e6d679000c004001),
  (0x118404003, 0x738366449c5252a43e448c2159056835c2663661770cc02780723e61f2c6de054280a6403681b52c5956df28f34736b8e99e4cba002000c004001),
  (0x2bc4728690c1fd18a2644086e0520840d012, 0x1f401c24ec7c000c2f40608c2493f16524e082ecba),
  (0x4606dcaf11ca1a430314528a313216c1081a, 0x33cf3e32450f1ec4614f962a906b89701cd297bdec6ce1fe30e1f2d358d9979a33c956a3841b7be5031c2130b114c4b0c20c0a4162ca0241723b13ec00acba002000c004001),
  (0x4606dcaf11ca1a4302945189906809c0d008, 0x14a9ec927034c1651e7d43cd9427936149f418d7cb9464a5e3673e58dbdef650120b86d0c3899079a38e99e40e12ad845041858b6cc86d42c6cba002000c004001),
  (0x11c1bc1a008, 0xc726b09e47840f1062903681e0bd21fc03289501a10c0962f980de8820ff45176cc9fc06d00641270b9c6523693f89fbc7760550391f30f947cb1b7a9dca0650402a1404a1041704c86d132098d1bd8e15e68e6d71d33c8ab658508a149542e1b57ca858c00acba002000c004001),
  (0x4003, 0x7f9f169ac04635f9f321e250f1e7c31481b40f00650fe17a44a90c0a5e034258be61ef661c0deb664a2e0641dd815441020c18b1fe8fe03681738ca46ce3693f89fbc0e47cc3e51f2c6dea7728194100a8501284026532098d0da8dec70af957ca06d0b1655b2c28451e68e6d71d33c800acba002000c004001),
  (0x38f57863cc68c718a2641e803, 0x1d6e24d0df0d9d1ee7cb1b78e5422854a04c954810af9a79a38e99e400565d0010004001),
  (0x71eaf13a8c51320f407803, 0x74a7652b40dbc86880f323be6c4c43aa143162c66c79f04d39b5974006002000c004001),
  (0x11815ea3618a0a407803, 0x323a03ca984363f802086d258c14684f1c74cba002000c004001),
  (0x11813a8c51320f407803, 0x760c8e02e407974ca944343e5be75f388f91ca962cab638504c8215f34f34736b8e99e400565d000c004001),
  (0x46018a26437003, 0x1fc06d2eb73e70d7cf9436f0a89fc532c9cf1c48e2c428d857cf095c4621be12681a07268f747c8bac6f63954088468b1644a2c2845422838504cbe69e68e6d71d33c9974006002000c004001),
  (0x230a7518e3140a803, 0x73982086cc28d3e5a658b163897cd3cd1cdae3a67932e8006001),
  (0x4614ea31c62803, 0x13527a92b7aafc6cc7cb1b79534a942137d03cd1c74cf2002b2e8008003),
  (0xc60d407007803, 0x203cc8e1d8017174cb1655b736800c004001),
  (0x18a26437003, 0x3ac81043661469f2c6de43721a3e89f422570df09340d0f9f47b88c47268f91758e5502211a2c5912822a11404cbe69e68e6d71d33c9974006002000c004001),
  (0x38e18c31437003, 0x4a592a8c4220a3ec2a683a691a48d8d7473c1be2c415950149ce7d1174c6f81032b1853086855c07da3e46283783e58e5463458b1b684f8ab65840710d9870a0997d1be69e68e6d71d33c9974006002000c004001),
  (0x1185c7aab44e3144c003, 0x6ca42e188523439e0e9883c632a86542050c6b656b21f1594ba6ac304f162c6d855b071161539c0fd21a15781f409a7cd39b5974006002000c004001)
]
private def learned39 : Array (Nat × Nat) := #[
  (0x230b8f44e3144c003, 0x1b147806211078c6500691a48dba88ad43717d2874c3b0a86542aa1005c35b2b5a3e46285d3561827872a58b1b604f8ab60e205890d0abc0fa07d8264134f9a736b3c9974006002000c004001),
  (0x46171e3144c003, 0xcda39d0e9974d41c43775faae862c56f2e21f306defa618baaecb0e55b7cd3cd1cdacba002000c004001),
  (0x46044c3144c003, 0x10d8ba61d37470d802b60b505a1584fe036918b0d9c27855b3e61f28f963701b78265f34f34736b8e99e4cba002000c004001),
  (0x1c6b7257a86d069d51422604a803, 0x246c73e0a10820c50fe613e2c21fd9f34006002000c004001),
  (0x2d45763141d803, 0x14239f08902792323785398c68b087d209e2a14134f9a79a38e99e4cba003000c004001),
  (0x71ae1db220d3aa3f04c02e, 0x32827d462c1d53f9aa5820836c2c20388142006002000c004001),
  (0x71adc90fa1b41a754d80c21422604a803, 0x78062132d083062cfa9537000c004001),
  (0x31862803, 0xea9f5cac880b1ae1f4c3a6fac48d246473efab2b38d846d21337d5076037c02e1cd3e88ba609e2b102c486855d07d03edf50fa77d223e5f4639518d162c6d855b50b8264134f9a79a39b5974006002000c004001),
  (0x89c62803, 0x1c4884ca949967d6be6800acba),
  (0x31437003, 0x31908c9fedf423693f81534a9808518b0a8df46fad09e1f30f96fae79a39b5c74cf2002b2e8008001),
  (0x46144c3104c003, 0xe2638e18b98f8b8822b55d89386cc81118d1128b0e7cc3e58dbdf34f34736b8e99e4006002000c004001),
  (0x1185c7a273a82fc4c097, 0x3194019cf933c45a18a007827c0fb226b2e800c004),
  (0x230b8f3203104c003, 0x86035428108b473e18ca00d3fa1d311da089040fb14cf0e4871e22b18a18f902228018d04f8894fb01273e69e68006002000c004001),
  (0x8c2b51139d43222f837003, 0x13faac31ad9f4d3302141c31ba087e39240808c5e2605941108ed3208111400c68b1636c2252081f5cf9a79a39b5974006002000c004001),
  (0x230b8f44e648c88bf, 0x150c35b22d2b0c03c44d1b603881f6cba0030010006001),
  (0x46171e26037003, 0x3ecc71ef134113ed1f645c007d8a00b16fb07d7be69e68e6d65d0018006001),
  (0x1185c722726e2f837003, 0x2808fb035d40528001669b0115885133c3861be1ba137643f1c90e4071e81005908c5e2614c058816504437811da64102228018d162c6da44a2c22081f5ef9a79a39b5974006002000c004001),
  (0x8c226037003, 0xfb09b0115b61533c43f1c80e3d0206411420c946ba5884050df08964542293ed820637807dbed5f6023102c8c5132081118d162c6da13e2251611f5ef9a79a39b5974006002000c004001),
  (0xe1db92d441c834d81923224305f834, 0x8a67d740588b46b836c3789f4c00c004),
  (0x44e750860bf1301b811803, 0x2678fec22b18b3ee08ac3611b484ccfa4451226266042838637408c40b23141c2a64102231a2c58db027c44a21f83ec03afb77d7be69e68e6d71d33c9974006002000c004001),
  (0xbf1301b810803, 0x8a08063f80c5d3ae36938988ac62c36709e115cf987cb1b7bee403a38e18a0e1502213e2253edc72238f4083e69e68e6d71d33c9974006002000c004001),
  (0x2303aa5e8960ea19028226017003, 0x56c6c0e8e4ff82d41683673e51f2c6de9db3fb1fc06d27ce4ee0dfd33c9b61158c5102213e225074c62cf9a79a38e99e4006002000c004001),
  (0x1301b810803, 0xa013eba02c6c235c0999f4cfa49de0592660428386058a76cdd022d21fa67cf98fbb11da0810443921c88e4071efba118816470a9904088a0063458b1b61129f6e81023b3e69e68e6d71d33c9974006002000c004001),
  (0x26037003, 0x26647cc7d46c28a3c2245bc21f968d50c7cc12b9758c5008214309384a663f7899904c7c3857de3edc462059196a64000e81108d0a006341202c591281c41157d7be69e68e6d71d33c800acba003000c004001),
  (0x31011003, 0xf132eb162d020f9a7368014006001),
  (0x37003, 0x1fc04743693853ac888e0821b30a34f9636f3e720c888443f2201105b0a3880100ab442822a045a639f7c9907debebc462393175a04472811a2c58bd889411508a3e69e68e6d71d33c9974006002000c004001),
  (0x1a3803, 0x38b4e7bef84264412a6285df7ef9a002b2e8004001),
  (0x11003, 0x335a7c83bc7a92f626a535851721090cd20a2130de8081d6e3673e58dbdf5c7843f80da4f9c1511c28dedf42eba47c8e543200994083ef8184373292a85c00e811225156cb0afc07dfbe69e68e6d71d33c800acba002000c004001),
  (0x62803, 0x1de33597b13e47a94d4a6b0a2e42148286f4866eb73c2084c71070a11d1fc06d2fa175d23e472a0072238d986ce7cb1b79f3818419041910fc880373292a85d02239417b1128ab647604cbf05f80fbf7cd3cd1cdae3a6790015974006002000c004001),
  (0x3, 0x111ce1423a3f80da5d643880410a8c6cc28d3e61f2c6de83222110fc4542314088e50726020157884c1167cd3e7021c5d6990220154942e11a2c5bf09f82fc07dfbe69e68e6d71d33c85ec44a08a8015974006002000c004001),
  (0x1c7b465767c4c918328e43c6883404405405809, 0x118c5f4203175cbf262c11d867c2e205c322265d17a4711fe832451437a50d164429a36f2be29cc27a58408a8448b38a85002bf0d974006002000c004001),
  (0x46068caecc90c70d80d00a809, 0xb99b4d11c8a0021101001c17b4eca26c902021322089c50a57a3f70e146d4fc422227408e83fb53504441907ce1b90dc42201810a884189a616e1bda9dd5000581b596146e60c305d88a00b2229002bf0d974006002000c004001)
]
private def learned40 : Array (Nat × Nat) := #[
  (0x1181a32bd18e1b014009, 0xb9c90ca720c995f0fe25c91c29358fdc29f0518b506dea7753d0fcc99e4d32411825f8a1511bd8388b0a1141b49fc0b180c3109821400acba002000c004001),
  (0xe3db936759a89cc90d919c0d01100b, 0x5f920322f518c3fd2fa0df8bae58831608ec50819f0b884f80b8644002bf0d974006002000c004001),
  (0x38f5a0aecc91831b231c1a02f04405405809, 0x3fc519a2f0f9c2804cb9f48aecfc7238832418a57107d8dbcaf8a7308904f550a0c365d0018008003),
  (0x71aaf51393718e25c0f805, 0x41a11384107ca99e0c895ecfe60fe3fb182532036c2c21fc0ae24cf07d830c7c0008002bf0d974006002000c004001),
  (0x23038f57a31c62009, 0x24084213ae8024030d9c4faa7338995f06defc91138f94c5417b0ba2ad510807f13d88acaf65a31b4bf2088227a2ce220c4502291fc85b8c121814820a28aea4d107f03fc9445937e3084c2da36c14804f81c45312c3045422858c043830c184990002bf0d974006002000c004001),
  (0x1a3ad95a2aa8f899221e0d00a809, 0x4e899108e82855351fb95027cf1b90010006002),
  (0x46057a31c62009, 0x136c4801159904b422841ad162501837f2b98419f96a781c28da9f9427a44188a47f216e30486052084d12510dedf8c2130b68dac27c0e22c294c422858c043830c184990002bf0d974006002000c004001),
  (0x11815599005205404807, 0x51089e86fe88d51d85b857a904151a21894287a20005b427c53126d045101a4652333f0d974006002000c004001),
  (0x1c0aa926e3104b809, 0x190490028409f26d8b12006002000c004001),
  (0x2302d95568e4c90c40dc0d014809, 0x4f61230d9c23b4ee12042108004048cc81ae9030b605a4c7c88d4450c689bc5a91bfbf3849c3144c70851f9a0ff11584182a233f0b716649425a11bdaad40b005911406442da13e0711614a6258607204542280fd4c83f0d974006002000c004001),
  (0x118215af45569941e83a, 0x7e012a1be53a89dc4060dac00c004),
  (0x23042b556994ba90c07a0e810809, 0xaaf12a1bb95644817e80dac00c004),
  (0x11816cabd5563101a009, 0x15ea8ed10c46610a3f44d5813d1b4968c2e627b447223511431a0b49378b5247b481a030c823261ad0a15f9e6e80b716641ca4a150b88c40b005911405b46d60e2298839022a1147e616301f80fd4c83f0d974006002000c004001),
  (0x8c0e3d5eaab47260c5186e0780a404807, 0x147a7d2460901950a0de1b48dbc2ae15951d8af42dc8861402410800a24250a0348ca4660b68db0a626e910a3f0d974006002000c004001),
  (0x2302ab28e3101a009, 0x9b72401910c822842c484186fe37b2d484f8b0a0e408a83f5974006002000c004001),
  (0x23038f714e051c99228c374620c207a0d010809, 0x44513844a67d24cca6608fc1693ea2a1520636907d8c942ae36f2c488a06d813e0ac8dfc6341204c83f0d974006002000c004001),
  (0x11815eaab1880ec1a009, 0x9da36b12055627d219f230933059b20311f86fa7d47a4bd20b780fb3e59668b105fb1980c943540d748185ac2d288a26f3f54c7cfd337405b820c23102c0cb445e4a11bd81644501911ac0e1423431a09005b427c5852988455f9858c07ea640a4afd27ea3f0d974006002000c004001),
  (0x2302bd5563101a009, 0xbf24dc2030df918c5882fa08ec50819f02b19047cc4c420d2664fa85bc1b48448f985a3543093931cfd33140d6070a2531400481fa4fd67ea1ba02dc28a118816094259250b81644501910b684f81c453108a8451f9858c4c83f0d974006002000c004001),
  (0x2302ab1883041a814, 0x4c78c9431a5892e50dfc27c4da2001379974006002000c004001),
  (0x1181559921880f41a809, 0x78a46016bc80c3852d084881a276910da6cc4c026644626d02d22182fe18f520698f0d60a1064a35a2c48da501837f0aba6c550e5a90918b6510efd824004189420511bda1e931c16d1b60dac66c13e2ad8388b0a53126d039022a11407ebf0d974006002000c004001),
  (0x68e6486d8c61800f01a809, 0xa372331ba4dd02141188b6542e8884438018004001),
  (0x46057aaac62009, 0x9c20fb1c29f4cf985a12418a8c5b2a2126b9194dd26e817186086b458900920306fe40026f3f68428fd91699208c12fd70a88bac6f659250b8dac27c0e22c28454228fcc2c60015974006002000c004001),
  (0x46057aaa8a30c61820f01a809, 0x7c08d9cf967ca26e1fd94304662320a6092a4e007f1398fe0f243f70da45d62d41699f3804005108d120854629f10a0db027c55b08a8450fa07c950b8109974006002000c004001),
  (0x71aaf4a390918c0f010809, 0x5e48010568420dd0424233066146e4961533c905465ae175966c0405a30a0964c1fe29f10a0388b0a58607204542287f02c6285d974006002000c004001),
  (0x46059a648a390e21236c630c40500940b006, 0x172cc9260250d24a49a84a91bf169c6de4e753984485dc3853f716a46fe2bd0ca9624b1029f0468b903500ad0560b8c2da2f609f14c49b40e408aa85cdd46e80428015f86006002000c004001),
  (0x46068ecfd66abf4b0648a390918c3101e02504205804806, 0x12a46fc9292d398086de1122e5939c70a2bd324a9d0b4208d0ca96205469b817206a01582e30680a98dd2a372333f7892af241758080b262140b68bd827c0e229893681c811508a285df86006002000c004001),
  (0x46059a648a19091a00f00b006, 0x49492a4c0437e175969cb2236f089139c70a5cb53a1684c922a30ca96201a02e40d402b05c616d17b04f81c453126d039022a1143748c69f86006002000c004001),
  (0x71eaecf898328e42468825, 0x2e32c41ba06fc55026a286899e5a71b7939d4e613d09f039022a1122ce2a15974006002000c004001),
  (0x11815e8c41820f01a809, 0x14707442330650dd04861721fb870a36a7f0bf8057a08d485129c6e6fdf2401728220404087aa155003697eebf7054029f10a01446f614150b8dc42da55b2c294c49b4fcc2c63f6c084609002bf0d974006002000c004001),
  (0x38f5a6aa8c90c41822581a814, 0x80619e1628fdc3251931c4531e0f90c786349c214c2e511f00a214227010041fc13e2ad96149b47f10b13f0d974006002000c004001),
  (0x8c0e2d5e8c10dc1681a814, 0x1b4aa00fe040420097281964da0210634430cba002000c004001),
  (0x2302bd1883041a809, 0x121cea633e2ff863c65a7f62e516449b83ff1b7939d4e43297f18e14b107ee19286a864c98f7f221e9fc448250b8dc427c4da08a8451f9858c7ed8109974006002000c004001)
]
private def learned41 : Array (Nat × Nat) := #[
  (0x71eb495eaaa18830452034, 0x9a023f190cc7e19c1969f38b965917a490180d0f4802c0dbcb3404306b095c1ae059114139c262a6f5390cd89b41152c626400843290b1bf0d974006002000c004001),
  (0x89cea19228e50c1a010, 0x3030a2833e59132204553389a0003000c004001),
  (0xe3d5daaa3243106086e0b40d014809, 0xdf89885883148a102e264120d3f9c51459126e0dbcf0e5cc2738860428a7340684f42244042ce1f3950aa8011488a032213e26d04546e29900213f0d974006002000c004001),
  (0x2302d257a31060809, 0x133c41a3fb04109b80fb1b7939ce2647c3200670b9624e0688c5c62898e10a203445640107f1fccb467f01b4bfa0dd02314c7a85c0b21917f30cd827c5840711368228fcc1c23f94b189900213f6d974006002000c004001),
  (0x1181c7abd18830452809, 0x9029d708420190043673201fb833a3152e5968c49e0d318a0da531c13d10a29cd01a0f937408b09c214c1189670b48a1727010041fe14202c88a445019119b04f81c45852c31368228fcc3f8bfa5fca58c4c83f6d974006002000c004001),
  (0x2302bd18830452809, 0x1111b992049729d90bb9de001c7884c8808443221423e18f4c88641406844050a4040879fb8f9ea811c28da9fd46e81188ded42e05911486446e25857e63f94b18990021263dfb6cba002000c004001),
  (0x46057a31060809, 0x4e753985146603852c49fb8450325193035dfd2fe57f584f8b189900213f6d974006002000c004001),
  (0xe3d5eaaa44e31052034, 0x26808fc7ce7a43d24c8616a445bf98c7e59a1968cc0b2225706b85082a82281b58cd8b0a1152c60530b789900b1bf0d974006002000c004001),
  (0x6308b9061041b02c850, 0x106e5da30586702d4fc3),
  (0xe3dc4ad85aead50f95d28e420678cc0d816410809, 0x6d14ec8f9d5663792d79a342f658407204541c08a3010800c004001),
  (0x2302bd1882901a009, 0x6f25af5599a347ce33d4ec38dcfe033e7f785ed1460210b5990cc8088c7f708bd14012722b939cb6a7cb1b7bfb4b34a731980e1512416e3f708c40b037b074835864c25706b816445036b19b1610b0a0e408abfb1fb658c4c83f0d974006002000c004001),
  (0x22238f68eb61131832fe1b814807, 0x5988cc68c10a228146e9910b71d992085af2b4139c9443793e5a9cc2da584298839022a2fc1b38dbdf86cba002000c004001),
  (0x45071ed1d6c2d73065fc860971281b814807, 0x27d389a009566ff12c304201fe5bc65d000c004001),
  (0x45071edc5a3ad832060cbf8cf1883004b86e05203c04807, 0x2bd51d22188cc2144c7093911437e18d26793403e608984101f636f7f90f94c5417403f89e911a17b0b722440b005914804f82280fe4c8221df86cba0030010004001),
  (0x1181c6abd2103101a009, 0x9f500c7061b3a8fcf9636f51d1fd94a6a1815e9191138886233119c42898e12722286349d84eb8f9dfe662a1c285d0fdc17b03f89ec4f489111705a511a6e812e08acb5c9030b708c4b367f32d1850542e02c02c01644501910b68a4027c5840711614a620e408a8451fb67f07e61630084ff04c83f0d974006002000c004001),
  (0x8eceb19223245c8410619c28c2d034, 0x20dc2ee62d45105d0dd208150d8a40c8822e7e18018008002),
  (0x6d28ecc90d019e3101d005, 0x7662d788606f20485599ba131e36f1f388c5fe05a74ec81480a237e1bd8e148fc4c4262aa6950c62a4dc29cc49c5880ba0a3828224b24e83413425ad2d60a101020821438a1942e16d14804f81c255b2c20388b0a5310720454228252128992817631a0040015f86006002000c004001),
  (0x1145c7b695ae8ed1b9d632451c8c9081883003705a0680a407809, 0x5c911c0611441c24e107f151fa8dd13846610a2645fec17b451bfd445e12722b95a0b6a23153983a40b22281b5839022a89e4c83f0d974006002000c004001),
  (0x2374404602d009, 0x15421e824e2181b59368ed0006002000c004001),
  (0xe3d9fad7576648a39081883003705a0680a407809, 0x46610a28dcab0ff61b98445fee17b451bfd513cff81ba915c45e59a539849caa011209e96d4462a852ce03a40b22281148dacb060e408aa641974006002000c004001),
  (0x46071caed551922103106006e0b40d01480f, 0x1198428a372ac094513c77c1b99bc955c1115590f9d3b217b36985cd14647b010a28111c64432084402dc2611ad0a1421e0674460dec1d27ee3e7aa044524991b58cd8b0a0e408a8e146d41321b90dc53202ad0b1bf0d974006002000c004001),
  (0x1b4a3b44e648a39081a033c6200f, 0x1bf1310b1062914205c45146412d3964483419109f039022a5124d02641f86006002000c004001),
  (0x2302bd2103101a009, 0xc4e8134ce17d09888c61bf1018b105f931488ec50819f0b88170c88ffb3c388610f46e91452868b4e5911b7bfe4aa03752cd04f422459c7fd044021e7ce542aa006d2ff40b49ba1206231016285c0b2228114a63c6e216d09f1128b0653126d039022a58c0213f31320ff07edbf0d974006002000c004001),
  (0x460716dc95e983212364600a0, 0x6d2a803fb1010b105f9142067c27c58c0030010006001),
  (0x2302bd44e60ca390919e31004807, 0x3693f9aa1420847e20d1905ffa28a2d396446e25840720455fb6fec4d003ed974006002000c004001),
  (0x8c0e356babd55460cbf94719e2503703405208404807, 0x1f384213ae80240309f46ce713539939c70a17b3f722444f622b23e09e8b465ab07f03fd32013e07116181c811508a1fc1fd8ffc01091d9974006002000c004001),
  (0x11815e8d01882841a009, 0x139c70a7653f7067035a5cb2fe1010a9ea801b4bffd11888d0b481bcdd016e1b7a40c2e423102c3ff80583721b8a2380b22280c8a85c2da3362989368228fdb7f616306349903251910c82ff07fe3f31f86006002000c004001),
  (0x2302bd1a03101a009, 0x54010106d25f93fb0a28b4e5911b7939d4e628d1c29620fdc2840cf820850b0001b888a027c0e408abf6dfd858c18d2641ff8006002000c004001),
  (0x11815eaaa306424600a0, 0x1b49fd950040320217e45145911b7939d4e628d1c29620fdc2840cf820850a13e08a96306e2006002000c004001),
  (0x2302bd44e3101a009, 0x7f650c100c8c800e10a05ed31c8911b489384567ce3e83ff84f488a44680842d26e80b71910c82903118816200402c50b81644501910b684f8a621147edbf31fd858c07d2641fe0ffc800bf0d974006002000c004001),
  (0x2302bd28c3101a009, 0x275c90210840120184fa3673b11014fdc49512700384f627a07f03fd11417b4468084fe04e70b4a2442dc6473208da46d490311581620047cb3e71f3c0587d002c88a045236f0b684f8a6258608a3f6df98fec4c83fc1ff9003800bf0d974006002000c004001),
  (0x46057a3101a009, 0x1ad3f717f070a4047f0aa006d2fff037c01004a172322191cc8288e481c0086deff07fe400e00288d37405b84620580160dc542e05911408a432216d2988451fb6fcc7f61631320fc3002000c004001)
]
private def learned42 : Array (Nat × Nat) := #[
  (0x11815eabb30642462009, 0x17ec35432d4c7964431a36f43d139cdd2a737f084f070a7ee03e86b42e65ca2fe24100be88e20200b0f9d0021b8982511216d17b14c49b41157edc015fd858c5400015f86006002000c004001),
  (0x6486e8c41800d40b014, 0x18d4c797283544da2fd800c004001),
  (0xe3dc5ad857a6c8c19162123106005b, 0x3333fb2a008064042fd8cb4b2236f273a9ccb103300d50c9427c1152c61bd531e006002000c004001),
  (0x1169c7b475b0878c197f2182144106e05207c03805, 0x20082103e74eaa0184c036713184f8b0c0ff5399c41974006002000c004001),
  (0x2302bd30642462009, 0x20d04113360fb3fb0dbc80610e80489811181690bb8634096218804121512040410d8e1600e0d13f721e931c32d23e0b51fb41252d5964c1fc2352da1fccb467f037424046d205f8034008b2c2d901080b1112141074a85d10e0512410dc42da36c17b0cd827c55b2c20388b0a53126d039022a1147e64015fd858c7edbf0d974006002000c004001),
  (0x46071eaf55122443e4246005904205c0a007, 0x407461aa58dc26cd0b5a234be488b0b70cb520833e2c886a80583611bf1fd86de98f7ed85b41c453108a8450b18a7f20184380964760b13f0d974006002000c004001),
  (0x46057a42462009, 0x1a2c2d633c445a01865a5ab2c99690fe2329539402cb1458812b8c9470a98f2020654fdc21800a21e81562d4065862053e0a308bc02911a16e4820b6405888950ba21c0a248244a0dc42da2f609f156c1c453126d039022a1147e64015fd858c7eda641f86006002000c004001),
  (0x1c7aaa400608a38c418025837009, 0xd1616b19e222d00c32d2d5964d11a5a43f896282dc32912b8c9520898f55a962c05821843d0b502da13e07114c4b0c4da07204542280cb14f845df86006002000c004001),
  (0x23038f57a8e11b0c0, 0xb3813d1b4968c4f688d03e85b82e690444700b050a16d07114c422858c7e1800c004001),
  (0x1181c7abd43c31004807, 0x80485dd12021b3b2a1e892a88c7ed16ac1fc16911a9fc12066e8243191c6d26f506b82b410413c1980bb851aab580729ce01a5960a0849c0725b516c80841d289d50ba21c0a24820160dbc2da36b19b156cb0a5312c313681c811508a4031f990057f63f6cb180fa5393f0d974006002000c004001),
  (0x46071caf462009, 0x14722a823321e8c7a9d62409abd55c89f3a41e1c6d21690b9968c4b62364819ba090c88e2d98b5025e3261720a146f60e944e9fb80a24820160dc86e216d1b5956c1c458529893681c811508a403070a36a7e64015fd8fdb2c63f0d974006002000c004001),
  (0x22d44571eb5d0f91610a20810809, 0x13aa8061319c60b6a260074920427c0e408aaacd974006002000c004001),
  (0x2302bd46c3102d009, 0x133641a3fb0410b4e0fb1b7c04601e21b0c683450f498e7ed16acfe65a33f80da427823524302b4b2a3671770dd156b00e13022302d22d9481a2740a28870160ab42da33609f156cb0658407114c4b0c4da0720454228fcc8064015fd90102c63f0d974006002000c004001),
  (0x38d6e4af5069331300840a007, 0x5a3068886d33641a0821fccb080e23fb000c004001),
  (0x2302bd1881681e809, 0xea88c62fa05f50266270cf85c4c7a99c3c390188fca851b4c04d1242314440a285d65a72c883ec6de5b53b4098113c88c2e5032c2d218d10c0b6520687a074a63809205144380b055a16d19b04f889455b29893681c811508a403200afec7edc040b190122a93f0d974006002000c004001),
  (0x4648306e0ac14c04807, 0x176d07260c),
  (0x71eb5d1b99222c410630c00b40f01a809, 0x70814422382e40613f8a8fd46e4663749ba04630150ca82ac8ae2a838d049cb6aa7344483a512629f10a0b646d62f6072045455aa17443bf0d974006002000c004001),
  (0x46057a3102d009, 0x14344643749ba046288817596446df01644e085202901216ca27510ea1708abfb202058c8064015f98006002000c004001),
  (0x23038f57aaa913a2428e3002c855, 0x3615422a5880c407366a30d11a6e10b585b867c88b2f917ed2087f61bf0cb40585a72c885b41c45310720454228fc3003000c004001),
  (0x38f71ab5d5eabb5547e8a38c418025837009, 0x67458f194a01867871902805ad11658a12b8c9513a98f55ac03202e5b5196a1e85a8aba07496acb26e3714f88a022e13e2c396189b40e408a9fc0b1859b4c83f0d974006002000c004001),
  (0x38f3f43002c80f, 0x7f1131964d11832d19b0455116006002000c004001),
  (0x8c0af462009, 0x1019167166867ae373f80cf81c071902805ae0347182da8dbc66021b80c2ad4b1087a0d5095c1ac32606b8c945b208b4c7a27490488780bc01542efcc8063fb1fb701007484f8b0c4da072045422858c4c83f0d974006002000c004001),
  (0x22f38f71aaf06100e, 0x32f16b466e37445017049cc3823e4a9b8b163270b7240c6d836b2c1839022a9040b505a5f86006002000c004001),
  (0x45171a680bd9472104186006e09a0940a809, 0x18d947828241d0fd91401820b722912082a601621e857a16d298936910cfc3003000c004001),
  (0x45e71ee34c998328e31060009, 0x9dd31a0f9d07017b45188b913a0a937aab4a03a6293182acc1083671980a34b34171141197d14036f0b716b4b2aa172d3a410b6837406185540580e92b397048ac4e62bd842470416d1b60dacb0653107204554dc58b4c83f0d974006002000c004001),
  (0x1c7b87440648c69472102945089807a07c0a00f, 0x1bc04ce89f3c8aaf0b56ac51af96901a621c10e9bbcb823583b39da513c64a4c88dac1c40e408a80e4c7a006002000c004001),
  (0x1c7b6f68c4244a017, 0xa9313e90141c47f11b98010006001),
  (0x8bce3dc6b875ae644c6947188300528a103e05007809, 0xd32d208706be6ef56291f0b560fe81017f035a3581b029d14e44e6273a23603e98e0b708512085b550b80b01d301e04385b46d836b07114c41c811508a045cc82213002bf0d974006002000c004001),
  (0x45e71ee356b99232251c848c01460840a809, 0x30488b09a25a43740d7cde246656291f146e5ab07f408111a5fc0b71ba435a3581b001610f4a74084a9c932036b07113681c811508a139c90c476002bf0d974006002000c004001),
  (0xe3dc6b475ae648c894721828c0a809, 0x1af969158a22c1ac1bc54e8a7230495ecaf84d10619ba08cca37374a1e8b5636c1b583889b40e408a8015974006002000c004001),
  (0x1c7b465b27c4860cc1462840a809, 0xdd08b22319824eb46443749bc8b824ee43d0a04f3636b26d2af000a006002000c004001),
  (0x11822f38f28e31060009, 0x3741198186a3f2be1c294e8358812408d138039450408a04236f03e969c2e60211b0a02d11c6410998d705ca3271434078b3611713e098911a88c0b7407120823a01622242da36c17b0cd81c4531072045422838380dbf0d974006002000c004001)
]
private def learned43 : Array (Nat × Nat) := #[
  (0x22f38f70ed18c89461280d010809, 0x2a4c8f86f12e08d606c07cc3e505346f422d13e8dacb080e23eb1fc4f92006002000c004001),
  (0xe3da3ad9324644860c01460e81a009, 0xa5315e919d10c2143770950b706e850b95d558a35f2d208b0de25c109883946d60e22cc845d974006002000c004001),
  (0xdcd138c005205404807, 0xa3a15e919910c006),
  (0x23045e71e31060009, 0x13a64815581f7c4aa99a10a40a06a041a374285c2086752b883ec6d07cc2d10d6204e47c07f40982e41911b0a02d11c64144384cc6b82e514322285b27c918d407204a59b072845c4f888d0b7241005837a0b68db0b080e2298845070701b4c83f0d974006002000c004001),
  (0x117dc3a39322518600980b40f40f80f, 0x3ed2664988a96128094d1140e22df1f3063412065d0018006001),
  (0x1c6b8744e644a390c1420d010807, 0x45a6f154b2a5c8349a01b60388c88006002000c004001),
  (0x23045f68eb60c910c1883000a009, 0x2300f245b1133267080e50d54b035043a6f620e401e0561220908dbdc6f02a131223062c36101085a431a98e2da0cb426663d320a40d31e21401603a4b261321430c9d42e16d1b60cd81c4531072045422838380d8d6010e213002bf0d974006002000c004001),
  (0x341574884e91b23266346e8c007a0d40a009, 0x10b9bd4eb825c24ba22c2d404c4449bd85ec923024bf0c00c004),
  (0x22fb6968e6c8a3917210418620c010416c2c03d, 0x118c4072f9972d06e26612998b13389994d0189c98888f3148a2865a1210b8964c6de199036936822a0a971ba63df86006002000c004001),
  (0x8beda5a39b232645c841061883000a00f, 0xb898a4c944c424ba664eb8217817222caac12110a0a2865a36f50ba230b26e370438cd822a7c91098015f86006002000c004001),
  (0x4608bed1d6c10c1883000a009, 0x134250d3219978c7e16a0b4c0bc45f02d0908dbd1404a9092b8dc8ac4e654b8cdcf92a6e2c5c0b0b3611718b26382dc21448216d065aa170160dd01d25931c1821c2da36c19b160ca620e408a8452036213002bf0d974006002000c004001),
  (0x8c117da399228e31060009, 0x106952c9a011699103226f130495ec9a20c337411914346e913e21e911b0300b70d848f890409999049402e51ad84c850c1541b785b46d836b07114c49b411480d83f9c6e990002bf0d974006002000c004001),
  (0x8bf10dc3b6950689ceb8cd1460bc0a809, 0x8bc3eb95e07fa18137403ec9a80c92320015974002),
  (0x8bf10dc3b6947289d0599119a28c1a02f04205404807, 0x2954fae8c1203a0348ce6e8062c0c845a99f28683ed974002),
  (0x1181c7b4732431060009, 0x22d378aa5952f03306f0af510c7cc8180d6204e191443a2285b228018d40c44f888d0b485b88f890302c19040583612430a182da36c07114c42280fe1ad84cc6b81321728c9e036990814bf0d974006002000c004001),
  (0x45f71ada51da2728e4646c8ce18c1b01a015, 0x1190407318a03543470126a08f4c605ae0b8839022a12102e08b8c881917e1800c004001),
  (0x8beda5a0a2736464c8c8d90f81481a809, 0x464101cc625ca0b886480be6f7491a8689524d40b694c49b41213e4982400afc3003000c004001),
  (0x23038f68e31060009, 0x9041a375268206a19181b0aa10f50301b78495c6e0c31ba159caf65c154b9f254dd03444416d05142eb44483a4b2636c1b58bd8b064da072045470701b4c840a5974006002000c004001),
  (0x1b4a2728e33c62007, 0x37e2621620c522840b8990483428a2d3964427c0e408aa681f86006002000c004001),
  (0x117dc6b695788ed139472323101a015, 0x80e8c840698c4e02a1a26a18c018657b53708f4b5c2860b8817045c64414540e0b221911b6039022a1214c83f0d974006002000c004001),
  (0x11822fb695548ed138c41800d00a809, 0x20666411b08d646b82e51431f34f9228081c89f111a16e15416d00b00de43d03a42aa0590c88af46d836b26d039022a1141c1c06cb7c9904433f0d974006002000c004001),
  (0x4608bedd15e2aa28c3106003d, 0xfac25081ba2282c8169480a40c05898e0ae8d845ca3270b694c42283833e69f24634fc3003000c004001),
  (0x23045f6d2aa91da271883001a009, 0x2f9899918c99c203989cb9688f0cc885ceb825341ba6648ac4c4445a9b8c5262c0b50a182e264332240e015212181d8554428a17043884e07422f2da0a2865a0e92c886446d836b19b13681c81151c1c06cb7c990002bf0d974006002000c004001),
  (0x22fb695b0ae9109b23263746c8d01801481a809, 0x21743d1bd4eb82a812e232111640731885a8b9417102606480be6f637ba48c95288919b85b45ec53126d162df86006002000c004001),
  (0x1181c7b6944e31060009, 0x1e4443a6f64ce0988c7a88c43d05a46c26e948184cc5ca327143248e07aa1a09094345b24d4028a21cc1303c2cd845c4f888d0b722212081512da0a2865a2eb1ba12a405837b07496442a816d1b60dac66c55b2c19614a624da072045422838380dc0dcb79029002bf0d974006002000c004001),
  (0x23038f6e6880c91471883001e809, 0xa9538a08741a8a94202a2b0bf84ee0d68d614e84e780f898c4c488c1b085a4042316099a40cc8202c43d26382643271431fc46e636f0b68dac66c0e2298936822901b81b8485f86006002000c004001),
  (0x117db4a3b36464c840cc1882843e009, 0x6444d0a274a1a6f7320997c0be002),
  (0x6c8c99081882941e804, 0x8a20bb9d7131e002),
  (0x45f71ada51d99319c330620c009a0f41a014, 0x203a31cb965f303509a133a627447866442f04141b931111622f31618a42d45b411e8a3065e64307496548ac4e62d70db066c4da07204554dc05c1173f0d974006002000c004001),
  (0x45171ab60ea17f1a033c660b20b613407805, 0x13ba6341469da113c5b52730e014dc58b06ba63c7ce3e03040a084a29a11ba03a46de36c2ad960c1c81154d00a01974006002000c004001),
  (0x228b8d6d2b615d0d019e330620b20b616026805, 0x5ae1460944c52608262410e0520422e19398700595537162c6e82571b6156cb060e408aa63c4b81690043f0d974006002000c004001),
  (0x8beda51d98d19e33062083, 0x2684a1a64019b197800c004)
]
private def learned44 : Array (Nat × Nat) := #[
  (0x45f71ada56c2ba32651c620c009a0f41a014, 0x4ec8f9c4a462944f0a30eb85ae10bab4a08860b0b5411507017b451c1081528a011785b8b2a5b44c881606e837b074970c8ac5672730cdc0b236c2c196141c8115089a9b8b169902a93f0d974006002000c004001),
  (0x8c0e3db49471883001e809, 0x22006d9c644d20da31ba0ecbb823738d16b865e88b12e0cc0dea2173ae22782d418e0261bd913a0498230cdc2e25958200dd11405c122b13994dc58b2cd85ba07e1174821660b685b518b00b111237b43d03a531c3701b78e0c2da36c1b58bd8b0658529893681c811508a40fa05301b44a3f0d974006002000c004001),
  (0x45171ab615d22034064ca38cc1800f01a809, 0xe12a3f1468fda03a23744e0608c1821450b830d14836f0b89158af64e61c00db02422a632fa9b8b16609002bf0d974006002000c004001),
  (0x22fb8f71ada56c2bc44c680a38ce1983001e009, 0x46651f9ba0e140c344e139caf863d53a0a18158358824166c22e23a2da8b551120e92410bd81c40e408a845022636f1170235974006002000c004001),
  (0x1c7ad7472644c594719e0f004807, 0x51f9c288cc89c10a285cdd40c327395f14e80e265d000c004001),
  (0x22fb8f71ada5a32bc44c680a38cc1801b01e009, 0xe1228d31b28f147e83a233227030421450b9ba81868a40b89158af64e632fa9b86b104a11b81643228878248354b362a808b88e8b6827c44483a40fcabc1b60bd81c811508a0dbc54c282140bf0d974006002000c004001),
  (0x38f5b27fc8289702a03c03805, 0x70b52521488bc36b20a807c00c004),
  (0x3101e014, 0x21d42e2141098014004001),
  (0x8bee3dc6b876d2d195e22636051c870c00d80f00b809, 0x2a554a1d6480a27c450223609616e3ad2410dd202c17285b41c453108a0dcd4dcfc3002000c004001),
  (0x1c7ad93fe644600970d805407807, 0x4130dd817b2c022446d61140030010004001),
  (0x8c0e3db4ad928e31060009, 0x4054500a04de447c54a08b609e6440c898251646e8231c138f3627d13e09e111a5fc1b084d4c8216e0d684cc2642e514324114dc02001617049dcab555e1fc46e638382685b46d60e2298961822903780dc0a532104781f0015f86006002000c004001),
  (0x22fb8d6e6b60c8909, 0xd614dca740848dac1c44e80030010006001),
  (0x8beda51d99d19c2d405007, 0x8ca20397289b405c2fb000c004001),
  (0x8bee3dc6b695ae8ecd099d326420660c40f81481e009, 0xe0280d203a31c47b05201ea28c2f817b006a0e4324631374a86c9a86300b8c1003422a850b8a30b6823506196b81d259522b15ec6d80e408aa9b8500990826bf0d974006002000c004001),
  (0x1181c7b6928e31060009, 0x1ba01864642be286d4e86e91ac02b60a62374440bb457e5ae825a2820a25954430dd209b050823966c22e27c44685b920802c4448dc06de3830b68bd8b060e2298839022a11481bc0fa05301b4c83f0d974006002000c004001),
  (0x23038f6d231060009, 0x104d4c741302f625037622c511422d0b493b8b007d60c8a40c6b03614438c9cf987cd16c9f2463505481f09f44f888d0b724102a202c1bd9fc42da36b2c294c422903780da641f86006002000c004001),
  (0x23038f1883000a009, 0x103f2da8dc06de0fa20c9bbc43a26218d223111418d0b483504a098f481990552c3271430d854dca8401603a552e1121c1a6382da36c19b0388a620e408a84520ab01b826bf0d974006002000c004001),
  (0x71ed196ca8232231c6006c02a03c04807, 0x209817b37622c445a6094591e6c4fa27844684d42dc13648204c14dc02c277160156a57a0b68daca6258608a1fc55780c3002bf0d974006002000c004001),
  (0x38f68ca08d819118e3003602102a03c04807, 0xc124cf1168dbcde257c20ca9d06b105707129b818600565d0010006001),
  (0x46071e31060009, 0x22c8f364ee55e8d606b2a742be0dbc99e4d230486460b06e82319d6454a64154b09e05ca2861b084d54dca8443d008152e1123f8c15a0ab03781489f111a16e48200b02da36c1b58388a624da08a0e0e036990002bf0d974006002000c004001),
  (0x712b45000c00d805404806, 0x6e8233134d470a783a202943286e924302b832c88943d221cc122f626d064400a006002000c004001),
  (0x1c4ad1578648660c61800e80a809, 0x28e0da64660b99ba0c9488e1728a19f86002),
  (0x71ae2568abc4003186005606a05404807, 0x202a23222b1bdd4dd05b44ea2791404040b72a052082a015416d00581572e521e81d22d90b68db0a624da072045542e8870103f0d974006002000c004001),
  (0xe35c4ad95a2af1000c61801b00a809, 0x6ed14322382e66d34501f3d47689c20228e145480d2331194dd06e911901660b905a44985b95022ae4820a8011602c0aba1e857a16d1b60daca624da50ba219f86006002000c004001),
  (0x1c6b895b2b455e2001883000a809, 0x1112408dcd3b2fcb3221b4cc12110450134c80810f3e7a9e150207d0b997f0c8288e0d68a194dc57b2b9830e0ba5a113e22342dc904016055c2da36c07114c4228990002bf0d974006002000c004001),
  (0x8c10ad689f13d25d4a30c007a08407809, 0x6ac7e891ed114a813e78c6800c003),
  (0x46032431060009, 0x13ac6af240aab913e77b44f1928f103724c896a60be47b2022a040fa5fc31ec1342d20e510c85cc35a35a82f240d2082ce4c7990511c1482c700b06f60e90ab84c864e2861c205b46d8585298839022a3851b50e0e0370594c83f0d974006002000c004001),
  (0x578800d91932104186006c07605007809, 0x2ed067512423202ca0dd13a6f630588704c425806c2230eb833644f0018008002),
  (0xe2565a384006c8c990818830007009, 0x8c91102eb45085c40be6f744e990d3b248155905246566dc36922802dc9044c780b1112598320012c2da36b17b0cd8a621153e4a9b804016c0b505a5f86006002000c004001),
  (0x8c031060009, 0x3e74ec98b4c5417541bc1044b00831292ac86ec5ad117894409206832541860c44564c8c1360bc58e2b393982ba38519f8da87087c9537162e0b306048216d005837b0748e0c2da36c1b58a40b06585298839022a99080dbf0d974006002000c004001),
  (0x38f5b27c460817, 0x10ac79b22f2af06d640165d0018008003),
  (0xe3dc3a383e2648c89461821b00f807, 0x5628d7c9c05a43eb08b045a8b10bd8038b950642770dac1c44da0980d61974006002000c004001)
]
private def learned45 : Array (Nat × Nat) := #[
  (0x44371ee1cf89b03225186086c07a0840f807, 0x2660a1a7d754b138c45a80b2e51bc49b83ff07d9064f98a748328db01c44da3e48c69974006002000c004001),
  (0x38f71ae1d5e0c41820f40b009, 0x31b37926448f8abc2702b146be5a454a08b045a8b12770d614e8a722738dbc99106632205ec19a5ca007086431a0214c799046b832714329b862c4e643d26386d836b07113682289900211549974006002000c004001),
  (0x71ee35c3abc1883041e809, 0x14e810e1ac0dbc8090641ffc19c19a2194c78c9d4dc316273055d0f498e1b603889b41140211549974006002000c004001),
  (0x8c03101e809, 0x4814ec84446e64b93bc1e20c881774c8972801c11023d901020c7cf540a9e06d506806688646c218d01084cd31e63d32084c864e28653713789cc1571bda1e87060421b616149b501b8319549974006002000c004001),
  (0x712cfd6cad15547c4d8147146284360340660580a809, 0x3f2c6e63fb0c083209a66ea3742035136a785370644c88005002000c004001),
  (0x716e256cad15547c4d81471a228c5086c0660580a809, 0x1d112144a71b9a8dd470466374134c3285ca304c1a82201060b694c49b4a8153c121800afc3002000c004001),
  (0x3e01b029016, 0xca17289b40a5114800c004001),
  (0x1c5b895b2b45551b01a228c5086c03e0580a809, 0x1f3e0d706c0bd803890c002),
  (0x1f00d81481e009, 0x19405297247e660926b285c4522a0002b2e8004001),
  (0x71eb5d1ca1c3161ec0a807, 0x38520988208d7),
  (0x4605787c4c78c10d805c0a809, 0x10411b282c2f397bc47506f01d85ec01a3f330c28789b0191020030890488337406805aa27c231a9d0eca35883205b80b04861728da8572a6e54091a09cc4042018dc46e036f1b60cd81c41141c181088003ff002bf0d974006002000c004001),
  (0x71eb5d5e23931e634848c70fa0cc17807, 0x8d9208179d0583f32f7986143c4d8020220c4f8a7407104509ce0c265d000c004001),
  (0x110dc3a2718e3041a033, 0x116aa591080c91fb8ff50161810628db01c411445e937099e0fb0610015974006002000c004001),
  (0x71eb5d5e23931e634848c70660bc0a807, 0x20de23a838936008003b4418b544f8a7407104509ce0c265d000c004001),
  (0x1c7b875b2800a190019e3041a033, 0x226cfac4e05628d7cb4822d11622106d60e208a0101974006002000c004001),
  (0x38f70eb650010f2022581a00b, 0x7f6ac50640d7d5285a41b5838845a22c0030010006001),
  (0x71ee1d5e19231e634878c71822f01a03305e05405807, 0xaf95788551fca2120eb07422f0d614e50732be0dbe0e46441b584506b82860210af5974006002000c004001),
  (0x46071ce2d551b01a228c5086c03e0580a809, 0x8368decb0a36a1c2800c004001),
  (0x38f70eb655e1f1360634620c10680bc0b015, 0xabc3cd934516418183b11a42f60c30610038dd00213cfa0349dc64111506446d62e514329b9320163002bf0d974006002000c004001),
  (0x38f5b27c463825, 0x9a2abc3cda2c89dc36b65d0018008003),
  (0x1c7b875b2af0d80c41820f00b009, 0x2da4852af0fac4e0253ab146bea942d20a945487593ad118cdd02d583c9208c130780b741b80b02b80981ba490c46855a8b942da36b19b0388a6258608a29b932104d002bf0d974006002000c004001),
  (0x71ee1d5e2393603043603c0520580a809, 0x4e33eb8a949062d9405a8689b80fb1b7939ceb2a7416a9ba490435c17286446d80e208a29b808480d232118d974006002000c004001),
  (0xe3d5e23921231c1a809, 0x29d09ce2d51b7920899e0e208a182400acba002000c004001),
  (0x118062009, 0x8b552c8840648fdc7fa80b0c0831517a57126783ec6df0730c8c1f01846e883d8d620f50771b084cc2f600e83805ba0dc0580109ba490c6411ae04c85ca28615ca9b89bc468273055e09a0421650e0e0d306380d82606d83365360388228990002bf0d974006002000c004001),
  (0x718b315e10f, 0x1b895f950e10a3e4a9b86d80e408a8e0c6b6006002000c004001),
  (0x46171eb31558c712e2500f805, 0x85f2249cf84fe1432bc96154660fd65d000c004001),
  (0x1c7a2718e3101a009, 0x11fd33c1054019ff44fe7392bf0dc60fe17b4421064042641115820950c58c83f09e851e88354285b87ee57f02c2b0c3020c50c8816445036c09f16101c41142b9133c1f40fb061830a0fa990002bf0d974006002000c004001),
  (0x230b8f4ea85060817, 0x10ea7a955f9009974003),
  (0xff4638b9, 0x7f4181269030800acba),
  (0x1185c7a7542c850638b9, 0x87406206051b07a955fc20800a003),
  (0x38f18e3101a009, 0x13f9cf8ff6aa908011f4e2627d441c20c456a7443b0d60c82a6e14404254e44f023097106df0800b70160b8cabb11506440b236b2c3838822907d4c83f0d974006002000c004001),
  (0x71e31c62009, 0x8d83d484645b04f055f9fec6de4d22679208c1308408a41f400acba002000c004001)
]
private def learned46 : Array (Nat × Nat) := #[
  (0x10f1ff3200a40a809, 0x151a1e8ec44da231800c004001),
  (0x38f70cb5d3aa0d3fe3101a809, 0x1cf08b48633a585dc4ca890446086e1020d143b172931c18d826c2183d8a740b496ec6b06e8481a63c1d0a6e1738ca4614051241234c212a722e32aec18216d1b58cd8b0ea6c2ad8388a624da08a13c08c25c483ec215f86006002000c004001),
  (0x1b22f00a012, 0x6270b898f5f86002),
  (0xe3d672851460d40b809, 0xe988be2032a10006001),
  (0x1c7b8644e648620c010a0d40a009, 0xa871b893a8b6e8be3a31d2c4ca88c20e05a431a9034c78cb21130072dd88c41d08881850cb45d61212502aec1820e92c88b642da3362c3a9b01c4531072045610a88783ebf0d974006002000c004001),
  (0x46171ee1913a0d1883041a814, 0x98f19606355085ca27513687fe04365d000c004001),
  (0x71ee186205206a05004806, 0x37b22742504e92db8dc467074d2e19bf94dc58c845010d17c36f2dd93a8b880e853faa114dea721850cb0652abb06083a531e36c2c3a9b01c40e408ac2160fa1920c68639974006002000c004001),
  (0x8c2e3dc22ce50a89c6003b06a05004807, 0x74a12f885cefe8bf44585a8cd08c301885c40be3382c608c51110895618a2865a2eb45f2224b945a82c893a85b236c17b13681c8115542221df86006002000c004001),
  (0x46171ee31672cd4fe4585183b06a05007807, 0x74d37f0dc4b6e1283ae035533836f2e20424f92a6e1ad9e0043674b31e8cb05125a545f03521125ca074925917e36c1b583889b40e408a8450ad64ea0b13f0d974006002000c004001),
  (0x1c7b8c70ce1113a0d1880d40a009, 0x1df06b621b3ae1d182505b71b8aa1e11c497132a2302d29031960baa11a41c84604845b2888443c22cb760e81850bac9400c10a103a4b220490b68db066ca6c0711614a620e408a970210b04d83ebf0d974006002000c004001),
  (0x8c2e3dc63865a8b3141a2718c0d40a809, 0x150c35b1519f24eeca1a2321ba4dd087a17503889b4a84003000c004001),
  (0x3fc71ea0d3a9ff1880d412809, 0x8c601e88ec2f85f6006a190c621920b89ba4c948c950d0af45b2886444221d17e04315606848b457f27500810f5090847ab0c5142eb0a796446df0872dd83a06147a9060a85d57636c2c3a9b01c44da08aaafcff659d842c1f5f86006002000c004001),
  (0xb610f191, 0x14e835853704246d60e20030010006001),
  (0x46171ee316a1df3246441a02f, 0x5f4431a318c5823b0cf85c40b86444d00a011827d314516446de5c48491168ad64ea2e32a186d60e208a8d6df86006002000c004001),
  (0x230ace44e750e81181981341e83a, 0x2314efe28910ba00d11e5888440a2865a28443d2670b5059102199102c626609f13681c811507da6805000490353f0d974006002000c004001),
  (0x1c7b8659a89d069471880d012809, 0x1339088133223cbe62170cc9dfd17f09443d1ba42f803d463218d19023044598b0c625bb25605a84762890b883a02dc28a1968bacc8605c3220c280b059150d26800860c10a1016466ca6c07116149b411522d15fcad64ea267970024299083ebf0d974006002000c004001),
  (0xff1c7a7518825812809, 0x134047f32219055542891b8aa1150f0950851f254dd093561853c6de16e2e2016212423002c88ae1225bb0740c28b8c2d70a11ea45b00c11b60dad4d80e22c2839022a7fa55f9fec2c10854c841f5f86006002000c004001),
  (0x1c7b8644e834c98cf1880d012809, 0x47f320aaa8512371542268150f0950850db01c81153e4a9ba0fa006002000c004001),
  (0x230b8659889ca390c12e0bc10809, 0xa871b8aaa88fe7394d009fc15007e07204542284ac002000c004001),
  (0xe19412271880bc14807, 0x20347ff04d446a63822827f18cb2e8004001),
  (0x38f70cb311399018825c14809, 0x8c904d3bb263849c88a47b0dc555441218d1ce613085a20c91fce7d0990b705a520819148199049404821960a242da53108a2a101f507d4c83f0d974006002000c004001),
  (0x7f8e3d13a0d18825c12809, 0x73152c21948cf04d4c70939114169481835c6667d24608a0063404384a91689d509a849ab0e13214f1181ba0b7616e11883a12090970c8816445030a25003049040a80a105b46d8a6c0711614a621143fd933cb8107d4c83f0d974006002000c004001),
  (0x230b8f4ea8790a02f05205404807, 0x840a2344fa762151c248b8cabb43d0dacb0e4da08a20348c6006002000c004001),
  (0x1fe38f4ea31012809, 0x2aa4e7c47d3898c6462e98e826c2710ec6e83208b9c510a722e211846df09b0b7016032205924142582847a92c2845157e7fb842c1f5320fc3002000c004001),
  (0x8c2e3c63024, 0x36f2c89710514a723180a202e2647012aaec2da5872988455f86006002000c004001),
  (0x1c7a7543c850ff8c410a03c04807, 0x40244617284c622b3881c4c8fa6418490a202005c62d242746d6336071136a13d08553941f5974006002000c004001),
  (0x38f5ae3100a009, 0x4c671023ea2302004023fd972827022a189c27c2d204b10d86341a26414c7c24862e28819484d8b8cabb4c729c8aa436b19b161c9b41142e211860fa990826bf0d974006002000c004001),
  (0x71e648620c010a0d40a009, 0x44605a44c09034cd8c948fe588082a00cffb08a2d403ec94005116c8dbc2da33609f156cb0853107204560fa8878503f0d974006002000c004001),
  (0x41f718b511399230633c620c007a0ec10809, 0x11824ea3e92a146660d748185a42dc88a02c0a006344a01bc016534016d2c214c510f07d4c811fdf86cba003000c004001),
  (0xe3dc638644e640620c00760d014809, 0x35c6669033e905a518288a0b70a0063405884b928212a4ea2e008a00b20a80b694c422909e84d03ee0fa9901159529f86cba003000c004001),
  (0x1c79901883000a009, 0x16a063480344516202d428432019061441053fec28c150228115c284b80aba2c6086c1f631606889386de98e19b04f8b0e584072045422907d4c8428209a213002bf0d974006002000c004001),
  (0x1185c7a271883041a814, 0x8032c40cb064aa844c793a831a0432e504f89b40fb26e8ffd974006002000c004001)
]
private def learned47 : Array (Nat × Nat) := #[
  (0x38f3203100a009, 0x20a47f3fea67900709a115c294c8019c275172c0864dd1ffc2901f624e0688c506de98e19b04f8b084da08a41f614104d1098015974006002000c004001),
  (0x8c2e3d6722732231060814, 0x425cc8908f14484e029458d1adaa195084ea021ab0c6d80e284f42141f64dd0b13f0d974006002000c004001),
  (0xe3dc62273223101a009, 0x2893222a1212f0950a51634f9309311816ec1d016e185016018214202ca9b01c45852e0427a10a0fb83ea641f86cba003000c004001),
  (0x1185c6a272ea3106003d, 0x954ddc47d080427449a88a0b200942d23784809904c8e90318d05305ca28619396a0b7ea6e0162b0c2ae5c355d05b46d85872c214c41c81152dd1528aa4085002bf0d974006002000c004001),
  (0x38f3243100a009, 0x4e211e1432d90490efe37145f96dc2d477c06b01304370a14cc84849d447e16caa1910e0490288d6e1510a9444c29cb760e818503941f6abb06083a422e36f17b161d4d855b07116141c8115853428210b07d826bf0d974006002000c004001),
  (0x71e3100a009, 0x59d08cc23c6330a807d8528b8636f2c6a9ba14d0a085526386d811483ec135974006002000c004001),
  (0x38f71864c62009, 0x11902a809416dc6e28e501e88ec2f85f6006a19081063154c17282e22340c91928dd288850d232517e04322d15fc9d509015e8234a250a815609fc4f807e2e004849580fb1b7971021216e4820a285d65bb25196501d109d1850684542abb060a1e81d202050b852a13c16d1b60dacb0ea6c07114c49b40e408a84521570852c69f254dc58c83ebf0d974006002000c004001),
  (0xff4c90c61800d40a809, 0xa502339ba4dd02314440bad0f459416c936822a887003000c004001),
  (0xb616920c3fe3180a809, 0x1d885464638491ba10f40f917393681f6a6f65d000c004001),
  (0x4617fae3dc619218c0d40a809, 0x4dd4018dbc5b05c43bb2860ec42a354311908c66e80568bc550a4ea021c2b85ad0ad14f8b4cb8cabb43d12086d613e2c383889b41141ada85d974006002000c004001),
  (0x71ee3062009, 0x86522d1cc4eec27f401a9446de5c450c1d884562a3849970215ca5813e89e857a88d443100901a464231919cdd023111806440b30af84e85b80ce499156c2b213c5bb074022c6142a12e32aec04087a060a85c6d613e2c3a9b01c44da08a42ae10a99083ebf0d974006002000c004001),
  (0xe3c62009, 0xa5115ea2189ba36f2e21d948c64673740d605ca2b953711a15865c355d42ae1610852e30db06d63362c3c1f5974006002000c004001),
  (0x46171a9d460817, 0x10ac7a82302af86d840265d0018008003),
  (0x1c69923203100a809, 0x6051648553d40afd57c4698410308dd080d859220d11a16e02c06444544862410b944f82d523013bd57436c2c3845132107d002bf0d974006002000c004001),
  (0xaac638b9, 0x7f0181268030800acba),
  (0xb64c80c718825c4a016, 0x8f6164389a404c8227e056820900a4e81778a386d07f7021131d1225990bd86206e000e44295c0c550b425095d0ae60fc07e85504f40140ba1fb8b1616d1b58a4027c53126d045132007f13dbf0d974006002000c004001),
  (0x8c2b655e99018e3104b82f0440580a807, 0x104504c8f439708e4bdea313cb9364fdc37185a00ec2f600e1148100c505ca44181f89b411485a8309320cba002000c004001),
  (0x8c2b655e99018e3104b88405e0580a807, 0x2f388e40248f430c00ed4628f50bd9364f2e2b800701008227ee1b8985910682c22042d616c09811497294d84da08a0309320cba002000c004001),
  (0x2bd44c640c190918e3104b82f02c05404807, 0x11cd35ea4e1b88de89d24e808703e4f96a731b342dc8d00a819b16102283701b7c1f6162006002000c004001),
  (0x15e99018e3106083405e0580a809, 0x99e23f09e8c828831420fdcb101811be040899e4db07dc2e06f02280c884f8b0811406142c53200421158015974006002000c004001),
  (0x2bd32031c620c10a40580a809, 0x29cc21c366274828cfdc3711b7864c5a84d0267972890460985c85b80b04da08a41f61629900210015f86cba002000c004001),
  (0x71caa90f1900d814804806, 0xa30c9a9cc6cc7ee16a1208228191002000c004001),
  (0x38e554878c80c712c0f004807, 0x26b172453ea731b30fccfdc60916a08ac00acba002000c004001),
  (0xaf54d23831a1ec05007, 0x2f3a3d44728f4),
  (0x57a640638c41821480a809, 0x2f7a0b047272e413104617a03b0bd80347e66185189e5c57027b3f70d994e622824142f08910bb41841b88063701b88ffc8010ba0b711a034008502c0cd82284f283ec2c5320042002bf0d974006002000c004001),
  (0x8c2e395e98321c30442017, 0x1fb85703663ba29cc9d24031b80dc40843ff20032e8008003),
  (0x7f8af4c80c418228c0a809, 0x5aea233fd0d786d07ca3e5a890fee3712749dc45b04db1be28614422d316a120832280d85f91908c646514f9ba142f0be3748a8c8d087a19b04f89b41143fdc1f61629900211219974006002000c004001),
  (0xff0c91901883040a809, 0x4d73e5983053ea1717793406e27f526d98249d24e41be01654fea752c408c45d42e40568b8e18035b859834054687a09f16149b41143fdc1f61629900210015974006002000c004001),
  (0x1feb8e5568dcc18c11320d40a809, 0x1ba08c82e350c16206f84db3e5935c304012169a85c1a048226904f82284003048015974006002000c004001),
  (0x648c80c41820d00a809, 0x42e44f88838411ba02dc80d02c08c432205920104513210c17e1b2e8004001),
  (0x1185feb8e5568e4c90c11320d40a809, 0x16ba0154422d33b113a08ca4941b81ba0c8e4db05682082a82ef1470da06cd0c214f9fd49f448250b93906d613e2c284509be4d007e03f40846090100015974006002000c004001),
  (0xc91901883040a809, 0x53984386de3662748530fdc3718620b5053ea172691208c130c38608a8c6f087a2c2136822907d858810800acba002000c004001)
]
private def learned48 : Array (Nat × Nat) := #[
  (0x1185c5ad55468dcc90d11800d40a809, 0xa24e587fb447295d4a0172233ab44dd016e1188a7d20860c513285c05814c44e22909aa0c30248b642da5312df93a421e57e445221cc12020002bf0d974006002000c004001),
  (0x1185c72aa46e648c80c00d80d40a809, 0xa24ff688e26905c942e07b125a9cc21ca7f8630dbc1a0902482053054602c1bc21e82da58429893682283713048015f86cba002000c004001),
  (0x230b8e46e648c80c00d80d40a809, 0x1189ba1110465175a890b244d0863834054687a16c936822a114443982400acba003000c004001),
  (0x8c2e391b9832862644b89405205c0a809, 0x1cac4fea573fd8dc5138a50512100cf963705140df143046413d034027c114539919c8ca006002000c004001),
  (0x4615aaaa90f90f, 0x21c36f2bf05306e2004),
  (0x5568dd1318319e31c0a809, 0x4d791cd49c37a2be96101f27cb1b829cc186cba002000c004001),
  (0x11b9923203100a809, 0x19048fc2844cf16206f81022b803ee1970ca0619ba219200e0bda24415023153988ac0b222886418a82e807f13d22342dc2a315ea4106f087a44300b02da29009f1610a624da08a43160fb0b14c83f0d974006002000c004001),
  (0x16ba2728628c0a809, 0x145046537415c1974002),
  (0xe2969aab4728d8a18991280a40a809, 0x9f900aa235108da0feaa5683e89e94a447609f16141be4672328121974006002000c004001),
  (0x1923203100a809, 0x20e10120da6d8ffe7fa40289f8e2647b3208208afa28e1b408ac3227f530495e4ae84d00619ba219c35e0988dc219a2314440bacb7e59207e03f4fdc27b13d22342dc2bd482055110c02c1b343161982a343d05b46d613e2c294c49b411508a42c532107d002bf0d974006002000c004001),
  (0xe38c9990, 0x2dc90445001cc0fc53c2728e004f836b08a1f254dc58b2c63f0d974006002000c004001),
  (0xdcd55a363203104a809, 0x20146304c738988acb9418d4c791ec9d0acf3200da033817b3fa972c01c4e4200137c08462844685b81a231518a093920898e25081fa09a16d19b04f8b0a53126d04501f80fd867c34216299083ebf0d974006002000c004001),
  (0x5568d90f1901883040f809, 0x20144fc4c738988acb9418d4c791ed59e6401b40670fea5cb0688c5462824e868a6382f64e41b8413401c33609f16149b411407e03f41f50cf86842c532040026fc1f5974006002000c004001),
  (0x8c2aad1ca3643c310600a510a0ec0f814, 0x2aac8369b33fd20144c871023d990410428e1b41fd4b641242d50c684c088a44605a52064a10c685b466c13e2c294c41c811507e03f4b1698f0b13f0d974006002000c004001),
  (0x7148d8c90a4, 0x2b3c6d07f72c48c9427c3260030010006001),
  (0xaad1b21e3203100f809, 0x21a70d210d834462a24e4c741361a85bf08a433e1a10b183eb2e8004001),
  (0x3746e6aad1b21f324310428770b40ec07807, 0x132201536671841b98b536e41b22c2ab4b5431a13005dd11488c44816d8c8204207482089d029019b04f81c81151470da1974006002000c004001),
  (0x1b9aab46c64062009, 0xc6911412427216c8feb0d60ba01fe1ab0d1304086c2d20d118a893831a9034c7263c94304d86a16fc2da55b2c294c41c811508a03f619f0d0858c1f5f86cba003000c004001),
  (0x8c2aad1ba2632031052814, 0x1000b94890115c2201509b44dc931553837a2db0488ed0498304048c2d221b3e5a40c5140d1127032ced84a1074964931c5521bc063443016d19b156cb0853126d039022a1141b8413616298f0b13f0d974006002000c004001),
  (0xaad1ba261061b01a033, 0x1324c867cb19b08a000c004),
  (0xe39ba2ab5508e51ba263183043605507607c0a009, 0x5390ca89d080519e9c789105ff4c7863c31a5ca86c867065a17b2c9172c01c4da08a8dc08004df02112f9974006002000c004001),
  (0x117e2038e6e645852085, 0x6727182c70ca900a5892db0c941d213e0720455974006002000c004001),
  (0x230b8e6e8aad1315f2ba300578a410a0d40b809, 0x810a9c4719a34d3233d1bd436c95a16e2422410b541232508b642da584298839022a370443bf0d974006002000c004001),
  (0x2ab44c64062009, 0xcd553280426296a936e7cb32188a21b80500b585a91165fb86d0084fee63f2c497c84ae32506b8ca03550d886b886c1a23151270cb531c5928268cd827c0e408a8450b7e370867c34216299083ebf0d974006002000c004001),
  (0xaed131901881641a009, 0x4c54dc98a8d1a1740b581fc67660b4469fb91408a30210c542dc4e9087a6380b07ce5400de015037182681644502902c204521bb0cf86842c532107d115bf0d974006002000c004001),
  (0x230b8e716b5d188c11482581a814, 0x31e7112e511f48041003fd8cb021ca7f02893a4ab64da0210589f86cba002000c004001),
  (0x230b8b5aa8c51015f19c2901a809, 0x68b0b5a23511616e86f8cb5208a8343d16509462571af022cff6a6e5390abc6590b108504394fe4762748dbc0a248244e84842da36c2ad8388a624da08a8450e322d9287bf0d974006002000c004001),
  (0x22632031052009, 0x274a2754fe7461960994ff6594196a23111616b028438110f0df241437825233b2db8ccd57421b1bc03a4fdc37106b8c9c4ae0d61930cd8b0e58407204542290dd1b7c33e1a10b183ebf0d974006002000c004001),
  (0x44c64062009, 0x9030b480b113c04227484394e676806584a44303662dba63cfdc371870c37462a24e4c715481d304d0b694c41c811508a0dbe19f0d0858c1f5f86cba002000c004001),
  (0xe391388506a03c04807, 0x266c4c037c2d30b6510e88c23f04087fe0511bc172866c13e2ad96109b40e408a83ed974006002000c004001),
  (0x166a2526e3104b809, 0x26788fc64114204f8b10006002000c004001),
  (0x32031052809, 0x18d2228b4c4db1be439062822b871886c1a224e4c7063609b0cf0b4a40c2044a007d8de02da13e2c214c41c811508a438a1a10b14c7bf0d974006002000c004001)
]
private def learned49 : Array (Nat × Nat) := #[
  (0x2223726b2b5cc197e22e29010809, 0x69147126e88104c554c9f6c66a80719d9638b3232a86a051cb7e16b0b7162829888b2fda41065a3251bc936c94059112b86aa16307d0b684f8b0853108a8dc0b1a02123b3f0d974006002000c004001),
  (0x64062009, 0x348a389374408262aa64fb63350af96fa1cc33b2cc835e1a822f11405ad10e88b2fd8b642405bd26d96980427f71be05b8c7e5892c416fd20832d1928530940591194095c354326872c38a1a03780b684f8b08531072045616299083ebf0d974006002000c004001),
  (0x2271882901a009, 0xd229ba47113142d640819d9f7153488b2fd96846502570d50c98c5022f3e48a002404db2d30df0b7e16e2c40cb429805819296446f005909f16101c40e408ac2c61ce99083ebf0d974006002000c004001),
  (0x4615aaa8d2c23128e0d01780e, 0x9b9346a2809d23714db990c66c16b0b53f0c00c004),
  (0x461716a8cc60a30d81641a00f, 0x11784a1fdc5b744622481d20421b60cd81c81152749165974006002000c004001),
  (0x8c2e39c0b74550a8d1ca37462898c61471461b02c8550680840a009, 0x111632d86d16486e30ea87481a02dc37802c1314b0811502c8085f86006002000c004001),
  (0x1921882901a009, 0x3fb912474602109949d24592db9fec6e25942c90cb4c7e6408759f321d021b2c4a1e86763661188c941d2a9a541022cb445a102c8cd827c0e226d039022a2571940c9c55a0d60d50c9932107d858c39d974006002000c004001),
  (0x1185c0abf556a952c23a364504620c014805006804, 0x2662f9a6d11cd088204223cb9628a196894cb2423c4d8936822a48810bc1342c4fc3003000c004001),
  (0x1558c41480d007809, 0x3d47305f08106e9406a1ea1da83722a88f06ec5ac31608b936e72451213149aaa9812c9220c606290b886640da0a9445a23045e0c302116cc51432d1758ddc24657a2728e001d25920ab8644f92a6e2c58db06d63362c193681c81152dfa6420fb0ec858bf0d974006002000c004001),
  (0x2ab1882901a009, 0x153a37526296b137002132f190cc8016a87722802dc3381bb81609ca3800ab8164f92a6e2c596306d836b19b160c1c81152dfa6420fb0ec858bf0d974006002000c004001),
  (0x702afcc68cc18820c1a009, 0x98a9b8010990cc8033632f41f400c004),
  (0x8c2e2d6ca3b3585ec5904d, 0x4e59330c68635),
  (0x38c716b6551a582fe5f4a394121c420678cc18813407809, 0x1cb54ae89c233c13532225144f1de851f0f141c26f05029b82db8ddc1d217b1b5960c1c81152b511651466ea4c841f5974006002000c004001),
  (0x1185c0abf33636c680c40780a403804, 0x1e85f11cc4084069ba609a002),
  (0x12c0dd1882901a009, 0x2398be64082e581a84ce9b5844223c33221743d43cce4aa2526aa0dcc6062c11e0a2cb5805c11743c815223512d85c511606d0b543c0b2c23645008bc67037722c843c1860422cc85b8b665c308515e89ca38002c03a4f92a6e2c596303220591140dc46d836b2c193681c811587642c532107d877bf0d974006002000c004001),
  (0x2d946c688a39081b81b01a00f, 0x305a28c4b60d911716b01c8115197000c004001),
  (0x1882901a009, 0x1204286ea4c888b84a25ac14598a4042608262c3d21ea17103685aa1e059650b8ce06ee0c3450166421e5c308515e89ca5661c00dc4f92a6e2c596321df0ec0b701600b22281b60dacab6583072045616299083ebf0d974006002000c004001),
  (0x1185c62d95469691da3628e50c8b1080dc1341d009, 0x18d907428f3a408d830460c45228a48b25b71b8a8904a25ac074839022acba002000c004001),
  (0x1882901e009, 0x21e672511e17d91d04082e5064801a88841c8bacc626e9450915544a28b15f0dd85030f745005c42dc06d44f0354b2ca17482223110c2a81bb830c0e689d02116ccb324d52e195e8a784e51c02a60f92a6e2c5a9fc5601a21568abc1d2609010045c11636c1b58cd8b064da07204561ed04d858c39d32107d002bf0d974006002000c004001),
  (0x11851d18314816c1a809, 0x4c0b5222c65c25b37b1658dea88919c0ddd13a0422e193954dc58c19316861ce4762cc96cc0a23740748db06d62f62ad960c1c40e408abf0d974006002000c004001),
  (0x8c2b64c88a40760d40a009, 0x18dc4d483b3a3977043e2363a41df431c5b71b8964865a89e44585a8cbc4551990cccb590f944a1bd867025b37a885d14016e48201cd13a0422e194f09ca7c9537163064c5b32d083a4b3236c1b583881c811508bbf0d974006002000c004001),
  (0x2309161802142c80f, 0x3a30994ff65942db8dc4b2432d445a2301d23360720455974006002000c004001),
  (0x46171cdd11ba31210290428590aa0d40a009, 0x204238cbf65f219696486e25b70949c640a0a9a1941a642d70fb2c58e00b4d0fa1be439c0d058823b0b6520832502883a510e02c0b684f8ab60e2298839022a89d0213f0d974006002000c004001),
  (0xe39ba2d7556aa11ca373183043605507607c0a009, 0x43689b6cba),
  (0x31052009, 0x3702d3100c5b25fb443c3f465a5921b893a61f821b06b06a84ae10e2d1162c6763668490e021f402143d01240a30f887b0df0b1258819284f8ab60e226d039022b0b1873a6420fa006002000c004001),
  (0x230b8e5568dd10a0f2fe3004283502803c04807, 0x15384c51bd26d0b6c76c1b8438e11002114522400a20e92c90cd8ab65840720455974006002000c004001),
  (0x230aab46e89910a0f3245fc2803d04205c0a009, 0xe4017d47297d102619f84418f53684c52042a706f45b614503a4b2444a2c2039022a76c1b80085974006002000c004001),
  (0xaad1b8c41800d40a009, 0x10d9e4d1c02664da131481063d54d0a106ba5884050df0b4d10087f96c11241223b408c493058b0b4a2207005b248180845d65ca2cc84902464a102896486f004910c063422e2d90b68db427c55b2c20388a624da072045616304d4c7c3fa1cf07d443bf0d974006002000c004001),
  (0x1c0acd5568849c0c41800f41a009, 0x22284a631a09026dd3324c50b491f804290332219049422840b684f8a630fe83ebf0d974006002000c004001),
  (0xe0566aab4b489d108c41800f41a009, 0x445094c63412051396986f858888105a52064a10b694c41c8115858c3f9f86cba003000c004001),
  (0x1c0aab46e89c620c007a0d014809, 0x19d42e49b24471f7850e35d3ee095933447e02b08ed3769b126298a11145bd1400c6869a1213b4440cb161690b70d3870090310c0160b324a143d04086f005911416fc2da5842989368aa20fb858a63e1fd0e74c841f5f86cba003000c004001),
  (0x155a3744e3106003d0680a404807, 0x13647de20d96f469aaac4cc99d44ac99a129a2286341204d011f8204172322190511c2871aeaa6a20858b0b48d387009032cc839494237811405b4b080e229883ee1630fe873a641f86cba003000c004001)
]
private def learned50 : Array (Nat × Nat) := #[
  (0xaad1b8c41802800a009, 0x409c2208945f447288ec0b89b44db902098a5f954d067c50e58b3149db0f963801454414b325920c6886022e0e208ac40616304d4c7c3fa1cf07d0b8884c00afc3003000c004001),
  (0x155a371883000a009, 0x2be35d2db2a68ed04c524c008536864a32098f620c5570919db0f96370882c404b4458b0b48e0120659925083a431a21808b85b41c4531072045616304d4c7c3fa1cf07d1098015f86cba002000c004001),
  (0x230b755569612a200364648c69181802840a00f, 0x1e404386f62d5856090835d3c9a3806c064456216c936e5aa0920c691142533be0d6c4cc1574da0db46d836b0720454b7e63d0b13f0d974006002000c004001),
  (0x8c2e0555a584708d8d91922ea430600a11300f40a00f, 0x12a1bb8b725c21b01f7449e88a18d26c41ab1084da18f44c240844617f06d63362df84c035a35965d0018008002),
  (0xe05558c41802840a009, 0x64a44f155c9ca75c3e4a9ba21216948196cc8f64c507296849420e94c703f00422cd1b305b46d60e2298839022a11407ec3fa1ce99083e990609b107858bf0d974006002000c004001),
  (0x1c0aab1883000a009, 0x22a8dd906e22f2d618b009304156926dd13c4e52b31314eb87c953718a450a17188505a52065b314516849420e92c915486cc16d1b5960c1c4531072045531f0fe873c1f609b107858bf0d974006002000c004001),
  (0x1c02d955664c5283d, 0x1ba96b04a289e0b49d712065b325083a4aaea9d27285b46d6583298839022a7c95373f0d974006002000c004001),
  (0x2ab1883000a009, 0x2542dca2286345aa5620d815360d310e1bbcddc47b54e9904260359143c4304c25a11b32a6a20f10b44605a52060e501626381f81170b68dac66c0e2298839022a11407ec3fa1cf04d858bf0d974006002000c004001),
  (0x1c72aa28c3004c00f, 0x35e3e51f4429824f1bc2228b0831a003000c004001),
  (0x230b8e716b5ca38d11802601e80f, 0xd794e4a83087093cad488a4c88388006001),
  (0x1185c738b324644bf8d01881681e83a, 0x4dc1314c5a62a0ba02044a28370bba288ed01291178dbc2503661bb85308b24e92dbaa68b42aba1bc2a081d22871428a186d82902c3960cb080e20720454b7e64a024bf0d974006002000c004001),
  (0x1185c738b440648c88a00b40ec07809, 0x43d086055076844f13a46cc12754116846d60e226d0a1450c006002000c004001),
  (0x46171cb5d511923223004c0820b40840a009, 0x8530f69d24e7426513f9fed5501000bb91f51208ac37788701a688d2dd11809dea830b709886b635e0339548214a82539039493304d1b60cd81c41140870ab422e16a23b3f0d974006002000c004001),
  (0x1921883000a009, 0x21c3bf1bbcddc5ba2e18d6cef82612d08d786cc7673b42278ad44e98891906223110887c4381ca98e10c22302d21294818dbcb6e02c07485306e21174c78de02da36c19b16101c4531072045422907d886c1361cf0fe858bf0d974006002000c004001),
  (0x1883000a009, 0x117a0dcc589b826298a45165ac56905c4c94f29024a278b2c5513ae0ddc8b210f82084a0b8610a27295987005b73e4a9b8b163712a9444e21b04d0b4a40c0580e94c785b46d836b2c194c41c811583e884e1fd0b1002bf0d974006002000c004001),
  (0x1185c0abf4b466c6d8d01880f003804, 0x21e6725),
  (0xb64d88d01883001d009, 0x23a0bec4082e50170479115006a0e53704550c91314c5237626aaa6046888817598c4c608a115f0a2cb582a62cb1d706ee5b3374868450a5c327283a42e2a1743d2218b4236c1b5960c1c44da0720454c940bb88a439e1fd07d002bf0d974006002000c004001),
  (0x8c2e316caa34b48d8a3943210344670cc0dc1341d009, 0x113b0f71170a0544a3772c1800c004001),
  (0x8c2e31c0ad95468d8a3943210344670cc18c1341d009, 0x21051c5ad1170a2cc6060926ac45cb2c3772c1839022aa17002800c004001),
  (0x718e056caa328e50c871081a23306204d07405407809, 0x87908d86e24c551200848ca04837502a84b6059443c460b3211724c830c0850e787f26420facba002000c004001),
  (0x1c0993286344660c407405407809, 0x32fa894a486470b8c4641863772bd1394b8610a1c00db06d6583537162c5010b183ebf0d974006002000c004001),
  (0x1931883001d009, 0x23437422208ca2eb51216486e210f54c446a22c8a00b7030d20857a016139421438015e85b46d836b2988454f92a6e2c5c2c510d1140b43f0d974006002000c004001),
  (0xe01baaab40031c4b009, 0x2a6c6c022c56218246d60e22ba134000acba0030010006001),
  (0x700dd551a00324644a18a304205407809, 0x1b02a6d5882a45291d648ce4633744470de2a9d43d0dc46d60e226d043c8f6006002000c004001),
  (0x461758dd555a5a4a8800c91912863441e02f, 0x8b0dd888744e01089ca7591521f646c0ac452928a89281640b4991d2029031930b9050a35847088509425a216c8a0142ea5607e05b46d60e2298a8914400df07ebf0d974006002000c004001),
  (0x46171cdd551a54400648c898b1a2318600a304205407809, 0x1412af9140a503e88a90eb275a2e18d6ce5c89c52b93a46e311e0b721e88ce465231816131a2bd1b613686bc6e82432219f86006002000c004001),
  (0x8c2e396caa3324644688c004205407809, 0x23845007d94db88b0c88360304ab10af24d02ba03f46e26f12bf15e818711f262902223a16e2fe24104721301720a1435a3590162224b422bd0b68dac5ec0e229891ec042886002bf0d974006002000c004001),
  (0x8c2e34d819112e25010809, 0x14c47fb37409fc8c672f3aca1494c62a400f91bd0f402088a42c801c17b11522c4904a831af04c0b446ec17285748c04ef2c0aae88f70b14c80db0b0e0e226d04514dc6f101091d9974006002000c004001),
  (0x16c9921a231060009, 0x9e4f5013855f1fed1644d237418248c622c3acc4849de2a41adaa0d50410a53fc48111a16e1af19052081301720a140585a143d00802da36c07114c49b411488a439e16307d002bf0d974006002000c004001),
  (0x230b81556648a38c006808810809, 0x1704768e52fa1020bae5f9316067c2e26444db931404228a2c9045400afc3003000c004001),
  (0x118555a37324644a38c71800840a809, 0x2028aee57007dc32cc8835d143aa6a246378304c2c46da58407111009a011723b0015974006002000c004001),
  (0x8c2e39c4237322518638c0, 0x11c24083ec2a686ba80a2bb97f03585880b70df120857007d80b06f07cb0b68db427c58407114c422e7c91403f0d974006002000c004001)
]
private def learned51 : Array (Nat × Nat) := #[
  (0x5228dd0f99218e31060009, 0x2fa175d1ca62c11dc32cb4c4081be2a68bf2588143867c508171320815a24912522015e45145921b895f950435b0ae80b0b441170b684f81c4531072045425e0c3873c2c60fb114002bf0d974006002000c004001),
  (0xaacc91471a23180a809, 0xa99179949100837f32296244620ad1730b8c5d66e82d516a4b2446514f84f81c8115512155d42e006002000c004001),
  (0x8c2b5551a3732451c688c61801b00a809, 0xe582893fda95d4a088e0b922715a2a262339194dd023102cc3189d214c1b8c49c2dc90414f80b10f416d298936942efc3002000c004001),
  (0x1921a231060009, 0x14ac7d8470902153435d40529508ce0df06f433501a1914439ba04628881759f402347cc16c8a0225112654129e86b615d2d10d9a1243588910af510c16e48200b06f016d1b696101c453108ac2c532107d88a439df86006002000c004001),
  (0x32431060009, 0x202a4593bc96dc6e2592175a2205d41432d9049854e19554102b04622e550b9ba4177129449a2246f00e943d0bd8b080e22c293681c811587f42c60fb1148738015974006002000c004001),
  (0x31060009, 0x223689e15416cc9ca380537162e25487a88a05a520602c07485b46d653126d039022b0fe858bf0d974006002000c004001),
  (0xe38c9909, 0x4e51c00dad4dc58b0030010006001),
  (0xff1b03220a40a809, 0x1521d648c687a26d000c004001),
  (0x46171a3044a017, 0xf6c34b4de9e5c4828f04c9952482263c109a09c91e4690c805a018447604c858ca4aa174c82634a1e8f91898b484f21383fd1fec8050b213f2a0c6bc5c63f742494e4a7f2b709f08064041b80dc46d836b070956c1c47f002110047fe400002bf0d974006002000c004001),
  (0xaa862009, 0x8b23d409e4270abe3fd9348c126e88968634b9422c890c4b915e16e02c121950635e53919049de10e1728a186b636f54104294ff12c0a613a531e0421bc0db0b080e226d0dc61fd12b858a6420fb0e7002bf0d974006002000c004001),
  (0x700b655599232231c4b009, 0x44702603592d08388006001),
  (0x36031c62009, 0x80a271136c1f6370274057cfeb0921ac44c0de247b3208d7450ea9a0650ff83020421bc13911be0fc07e8db4b080e22c2a9b94404d0895c2c60fb0e78978015974006002000c004001),
  (0x45d6e8b550f8c1, 0x27120289b60fb1b813a06da15f02132e800c004),
  (0x155a934ac648630a30d80580a809, 0x5b2a244a39ba432287a40691949b46e8003000c004001),
  (0x230b886b2aacc88c60d80580a809, 0x32a6492e5980929e2bd5120234a485132e519140b20ac3e6136c6f90b123b0148bf458811886a05c82e389992a85d649d54d21e8b2416d17b04f81c20e2298936822a7d82c6bf0d974006002000c004001),
  (0x22036e44c648c8946, 0xac41b00d646d67ca3e60018008001),
  (0x8bab55138c1, 0x7f52720d6070b12c0aa44c82064e11b596149b60fa07d8109974006002000c004001),
  (0x3603100a809, 0x3229472551f6553713516ca89101a4658969ba626c6e81ae8b9a26913143d13909be40007e8de02da58407114c49b4a6e4c841f625712f873c2c5f86cba003000c004001),
  (0x3100a809, 0x7fc0ca0c0a8809a113454d0d762648df3fac2486b04e589bc4b09c840002103f46f036b2c20388b0a99083ec4ae25f0e78588015974006002000c004001),
  (0x1185c0a9328c3101e82f, 0x2f43f226282893608dd895c4bc2c694716c92a82da55b2988c69f86cba003000c004001),
  (0xaad2c19228e50c1a010, 0x30326d051419f2c9191022a9b7003000c004001),
  (0x8c2e052ca47, 0x1f902882f455b262800c004001),
  (0x46171ce21acaab48e898c897f1880f41a010, 0x1db22743662d08a14c889b789c85b920913b250aa682da0e22989f60b1afc365d000c004001),
  (0x89862009, 0x89caa6cfb222c37893946b11353e613242f600e23d98acc8220d3220a1e2784df4c8068cb9821450b85b8b9454b89624109c80fc0c6884c08440046e92841fa16d1b58388a624da4c7c4e22570fe897c39e16307d002bf0d974006002000c004001),
  (0x62009, 0x26dcc891393ec1390b9418d89daa686bb13610a0a1142e5880b7152c6f912c482084c9b604220023749420fd1bc263e27112b87f44f625f0e7858c1f42da13e2c20388a624da002bf0d974006002000c004001),
  (0x230b8d5083143501f, 0x7a813ca2c02704ef55f1fec6d84c065d0018008003),
  (0x1185c6a8418a2943503b, 0x1899ea0270abe3fda2b89469030b493bcc1016d1b6156ca6313f292bf0d974006002000c004001),
  (0x230a9032251c6283d, 0x3133d404e157c7fb457128d209140127aa0c6bc5c684929c821c36f4ca95789de56e5618d6c64ea6e08515a94f43710b68db06d60e229883f54ea09a2a93f0d974006002000c004001),
  (0x46153c9d51c1921e630c4708d, 0x2af8f5035b457128d39440f0b68daca623081acbf0d974006002000c004001),
  (0xe396c28c4005744688a, 0x4e299fc67635e),
  (0x8c2e05552840dc1ac14809, 0x11a67a92782afe2867ee8a105ad4e48f1189926537aa6e08703dc27032c47804286de4cc3fd9044ad44a044b928d04e19004c82682da36c2ad94c46e206731d23e520847689f3f0d974006002000c004001),
  (0x8c2e3d068c3, 0x46993c06de4a00b694c5f86cba002000c004001)
]
private def learned52 : Array (Nat × Nat) := #[
  (0x1185c7b6e5ae8350499018a0f41780f, 0x9f535688012721ccc1017a46b0508ab658508a13c08c256f2e0000c004001),
  (0x1185fe38f524a10c814718a0f417820, 0x304192897a5561b7c518ff41600b488f92060568a29ea46261381960a24ab6abf3fd9549f86cba002000c004001),
  (0x461524a111394718a3081e81e, 0xb108031928cb1206169304093a12623053716ec2143782b505306e212411101448ec0080bd2b0c1a016e1b604f8ab658408a1578aac09a4823f0d974006002000c004001),
  (0x1185c7aa2524a10c814718a0f417820, 0x5a4c108f81270ca5356a722b797106df14802b2b209804a38a3aaec2da5872ad94c5f86cba002000c004001),
  (0x230b8e554a10ff19018a3081780e, 0x4400fb0d1617a19d9300fdc7fb18a8cb12049032ad845013216b0b405a5f86cba002000c004001),
  (0x46171caa90f19232051ca08b40dc0bc0f00f, 0x47a85455f11806b69ca2660fb113088030b01f8f2e27b3f70d994e624b12618202f436c2ad84506e2006002000c004001),
  (0x8c2e395eaaa53c878c80c50f80f41d004, 0x411415a3d0bdc5e6130a7253942393cb9fb86cca73125893033008c1b8954849ccba002000c004001),
  (0x8c2e395528443c7f8c814718a3081e820, 0x5c80cd13181962285398d98fdc315481240e29832c1ad9330ff713f44c8f8098114b53745280a210a03105b86d82f62ad8450ad437104c82680ac9042a93f0d974006002000c004001),
  (0x38e554878c80c50b00ec1a00f, 0x2e4066898c0cb11429cc6cc7ee1f00c54c104962ad8450a4acba002000c004001),
  (0x46171caa94f28443c6406286a07a0e81001f, 0x9ca0299e5e2987ee1ad8d9a258a7301c892c49809a2a944fc7c0cba002000c004001),
  (0x8c2e395528443c640628c30d40f41d020, 0x7a84572af881e35b008a7282f46168a79e5c4f63593f729b86cc4cc08529cd12e4a32b5092c49824d0b68db06d655b2988dc413416e2a93f0d974006002000c004001),
  (0x1185c72aa5029d5000c314a0ec0f009, 0x7a855f22b86b640f4e50d646107ee8a1a5a51e28f025923e0c7241153700d02d61690088fb8214897016928cc1017a2b502682da36c1b5956ca6237103901948ed13e002bf0d974006002000c004001),
  (0x57aa791c19014a2381d820, 0xc721694e5125822830818abf0c004001),
  (0x230b8152051c1e809, 0x23c4823143245209c2d68f824c98e43345c81f04544f763223fc04d098c0cc188032c450a731b31fba2a49691ad8c4e28013819603dc9640652661fec06915044b80b49460728a6aa0c6bc0f9537840c2983788a485ba28914107529b821456a1b886400a222104c82682da36c2ad96101c453107204541faa752a902148ed13e002bf0d974006002000c004001),
  (0x1185c32a25225042c807, 0x208a09d1e48f84818dc465816d29883f14fefc3002000c004001),
  (0x880e39ba2392ba51c9f0a4, 0x5390ca8ad280519e8268d3237089f16982c437c47f1624b1032d192964855a13e07204546e458b0393f0d974006002000c004001),
  (0x461880e21c0aa34725d4ae94721a3005203b, 0x14e4136734aaee2aa8e320417ecbe432c196850cfea5920d5161cb0a1151b9162df86006002000c004001),
  (0x8c2e054897528e3141d807, 0xe698490e00acca6e18a8c9a2ac90348123749425aa1b895aa2a816b0b4982098b13b0a185b46d655b2c294c41c811508a0270aca09904d3f0d974006002000c004001),
  (0x230aa23246444c83d, 0x6b6a822b70db01c49950030010006001),
  (0x46171c9691c14718a0f41d020, 0x11508a6c56049ea8308729fcad4371033955c6bc49932504c064c28553715982a836b0710e001345520b43f0d974006002000c004001),
  (0x38e544a451c983, 0x10e1b7a9cc2983661bc1fb8b080fc002000c004001),
  (0x8c2e39c0a9128e3141e820, 0x239cbee26620417500d45f931892b433e1710b7192920828a46e955c9425921b895aa2b458b8ac90ecaa224b8ab864044313b0b6956ca6211504e0268aa4085002bf0d974006002000c004001),
  (0x46171ea8ca390d, 0x39a41f436f0ac95a9974004),
  (0x46170251c1e809, 0x21cc47c17a02b235a28a7a955fa20159027d4d5893a1244f023095bcb8816e1b7819caac4993250cb0512a7f8ae171957715b0a189342d05658abc54c32022104d0dacb0e55b2c28450aa447689f3f0d974006002000c004001),
  (0x1185fe38f5ae9d4c80c51680f41780f, 0x27d4d5a20049c87330405e91ac23e3d48508ab658508a2afc9e04612b7800c004001),
  (0x8c2e3d5121e28e3081e809, 0x24e4d598215904c08af0c4c2701432d945242d29038490ca4ade5c655d8dbc2dc0561b5961cab658507204554fe0fa5392410aa447689f3f0d974006002000c004001),
  (0x46171ea106186e, 0xc4cf5213855f9fec94616d298c515f86cba002000c004001),
  (0x230b8f54451c1e809, 0x8032c40cb064a8f80b4982049d0930682b0cb805562af12f41f636f2b4457c460a6e0b716ec21490402b08880a209a1b604f8ab61148b029fcaa447689f3f0d974006002000c004001),
  (0x155aa2, 0x3f01facba),
  (0x8c2e395114718a3081e820, 0x4ca893cadd1401ad8c9d50514d5418d794e410e1b7a9b829810a1bc0db0b080e253fc589208006002000c004001),
  (0x46170ca88ff19128e3141e807, 0x8ae3d413bd57c4a31adc58d4dd1610852a086261b40b68db0ab60e229884e14fe55220bbf0d974006002000c004001),
  (0x46171caa9462814ea800c915d1e630c46827, 0x157c7a81ada2b939440f1390d64fdd14326623c512e4a320885b46d65311b8bf0d974006002000c004001)
]
private def learned53 : Array (Nat × Nat) := #[
  (0x3fc6d4800f806e, 0x6467fa09b8c4819c004),
  (0x8c2e39512a01861b82c809, 0x3223fc04d01983105398d98fdc7978b3264cf687b3185c5951e0411109819504e0200b585a14e431331ca3e09320b808704e06584cc1b79fed4dc897250128c2143710c808884420990b68db0ab653153fc5888ed13e002bf0d974006002000c004001),
  (0x46154451c1e809, 0x11508a745900ce1693fdc59c9471635418d794e410e1b785306f11612ad0dc411219002882682da55b2c20388a62a7f8b1154810a47689f0015f86cba002000c004001),
  (0x8786803a, 0x29b8acc28504d168627d0920b28938c920d01b58bd81c41143253f0d974006002000c004001),
  (0x1101c538043c3404a01e, 0xc994dc7f554e8cf4d1680554d962465432548184182d616925083f4c1016d1b584f8ab60e22c294c46e31695393f0d974006002000c004001),
  (0xe39c538043e51c8680e, 0x64ca6e3fa959867a33c346aa706f45632b483e46e113e2d305886f88fe2c412b45603250b7240d20832d0830de094259207e85b46d613e2c21614a620e408a8dc553016b0b4bf0d974006002000c004001),
  (0x8c251c1e809, 0x2b30e014dc58b143aa6849c64a30445ae2d48801f505b82f40d048212f8aae5aa2508dc62b810f8b4457413209a0b68dacab60e2298839022a11489f3f0d974006002000c004001),
  (0x1180c990d, 0x5671c18db14dc58c0030010006001),
  (0x23038a5b251c1e83a, 0x1421928b1255709f0dfc6e2006002000c004001),
  (0x23033f5b2b4551a9f360648a38b207a0e817805, 0x6d351c10902223732ac05ccc948813238a151307ee1f7157e2dc54e53c0dec49819889f1614aa40850040015f86cba002000c004001),
  (0x38e43e51c1e809, 0xabe37f3f7162464c32547c05a4c1116f1f684402f4106260840c2dc8f924503e538c09f08715722da37b0a10550acc09a1b584f8ab65851b50e1070b16c89f3f0d974006002000c004001),
  (0x23038f44e51c6280e, 0x892a141421881f880511763ff80c157c6d237f1bf1fd8b125881928c9c3548824818fa494017a04f45b42da13e2ad94c49b455d25e83e813209a0b4bf0d974006002000c004001),
  (0x43e51c1e809, 0x8c92fb9018bf25d445d98c433e2661f88284224a851b48df8fec5881420a182e264a035092cc105568b890d095816e4820a282f44a02c8957497a36f2b445c013d16d04d05b427c55b2988454aa516c89f3f0d974006002000c004001),
  (0x71ee1d6cabc36051c688c51420f41d02f, 0x140a260eb43ef05012555282504ca89ed10085411e01588ec1640bd2404c8e8b04572650ada4ee22f1e6c6e624c0b68dacab60e229884515787ee172a9b8ab055704d154810a168002bf0d974006002000c004001),
  (0x8c0e3d0f14718a0f41d020, 0x8208d74159798bdc3e011d0988c2c0534d626b499603e44002304f824e8490d622e679f2b39fc02dc36903384f46c249909a84d85103295399fc46df16d12589343305581b604501f4a7204c8268aa51690b43f0d974006002000c004001),
  (0x11810f14718a0f41d020, 0x22de11004f85b87da9040bd026c20c4a6260aa054f05661b50e162e837b8b689302da36b2ad9614a6209a2a93f0d974006002000c004001),
  (0x1181bab46674b3d659832822941000e, 0x1af82d88ad3d01fc13e23691b0903d4eea7541392983202221bda3e12066390b68dacab658529885a5f86006002000c004001),
  (0x1181c737568cce8c18c514a1b81d820, 0x17203364c606688a54f04c11f01264c1117619f81446f655b2c28da86a409965d000c004001),
  (0x230346674b655520018a1b81d820, 0x5a4c1090345822b8f3631109a84d89dcabc3f8c5dc61c35919304be2da16d1b5956ca627ee04d3f0d974006002000c004001),
  (0x8c0ff1ba34652099d0f21a31c60c37029, 0x6480cf3d8a6a061279f3f81fe86d236853ba9cc008003),
  (0x46071ed199d23943c868c91410dc0a41000e, 0xd7a8d23d08cf86a27f00990c3e2f29ad4f898e46c241053aa09c94c4a347c240c4461901108dec65236f0b6956cb0a5313f89fbc1f4a720b585a5f86cba002000c004001),
  (0x11810f1471a23141e820, 0x2e4066898c0cb11429dc6d27f02608f8062c499304125a2f45171949fc470b0921ac45e08423734831560aae1900288dec6de55b2c284522eb16d07d29c813209a2a9021400acba002000c004001),
  (0xc106e0b00ec1a004, 0x668b904c606588a0004001),
  (0x23038f68c878628980dc0ec1a00f, 0x22c0f364ee55e424862c7f013c0da426aa7753ac5f00ce4c11f01264c1037b1948dacab65853f8a9c9974006002000c004001),
  (0x46068c878680c50dc0ec1a00f, 0x2e4066c98c49906688a464ca783f70da870b17d2608f802a26081bd9258ab658508a45b4134cba002000c004001),
  (0x46068cb65000c50dc1641d820, 0x8bc10840c88f81931fb82a21901bd956cb0b16d1b98264134cba002000c004001),
  (0x46068c878680c50dc0ec14820, 0x8bd108499606444ba3e12063293f88d6070b17f0b4c5f83200511b785b4ab65318b68dcc1f4a7204c8269f86cba002000c004001),
  (0x51c1e809, 0x34596906783853f7157d00c37f2c51624652326192a40d10016e0b585a47d690430405e89444bf2b0c6022f71758b6c5b14e517204c82682da13e2ad8388a621142a902148ed13e002bf0d974006002000c004001),
  (0x1ac0a809, 0x584c691a41846e8118a9b82164a70290dcc93a4a203981202da36d07094c520847689f3f0d974006002000c004001),
  (0x2303465b09d50f18328e31c628840d80bc0a807, 0x1f018582f69ad839932d14003e03f22004f82b93cfbf183684171ac0dbe2da55b08a0e161240fa2790264134cba002000c004001),
  (0x46068cb613a98328e1b00a809, 0xa961b088b55086ec08909f14980c923701f88e2a1a50f92b132c36f2b4460c706fc605d9ba04620528b692748d016e02406400a209a0b68db066c0e12ad8388a621141c2c6088ed13e002bf0d974006002000c004001),
  (0x46071e89cc19472082500a809, 0x6ec13e08b4fe6a4c54b0da46c2a8554204102240c90629ba04620528b692748e204802882682da36c070956cb080e2298a6581f647689f3f0d974006002000c004001)
]
private def learned54 : Array (Nat × Nat) := #[
  (0x8c0b613a98328e1b00a809, 0x70613ea9acff2367115a9ce12457c1b7c615100a6920a8fac8e80c80bd273c1fc4bf8c2030cdd023102945b493a16e02406400a209904d05b41c255b298845070b18223b44f9f86cba002000c004001),
  (0xe3d6c9f132031c5e02f, 0x15f2af10aa3f90c0c1e510627b22f2ad46d658608a0af400a006002000c004001),
  (0x2302d93e26400a809, 0x19447339226b8fdc27b4400fb413617a08313054f036a8c391a41846e8118814a2da49d1bd85b809009904d05b41c255b2c294c422918223b44f9f86cba002000c004001),
  (0x220b8b54643c0a809, 0x8e8a6a4e8026a27ccba),
  (0x71ee1da32d93e243c6289406805407807, 0x209822d54a032082a6eb0bd22c09dc5803cd89f46d655b0712af0fe2006002000c004001),
  (0x8c051c37009, 0x4586ec2d210546be0c856283f8ac318a45793b8b0036a1b0aa054ff1891b9157d0181301ad16863111864c691a41860c237408c42dc052010012230516d24e8a8453e21415006400a209a0b68dac1c255b07114c630247689f3f0d974006002000c004001),
  (0x46171ea88c88c5, 0x157958636f1ad95a14dd092085171950436c1b58388134cba0030010006001),
  (0x8c2e2d138c712e2500a809, 0x39589fcff6a6653291c88dca1f4cb44f9974004),
  (0x230b8f5442500a809, 0x73153223444fe7fb53111bce0c5822780dbe31a22b8c61ba046205253709f493a10a55d81446e216d1b6161c1c255b298c58809047689f3f0d974006002000c004001),
  (0x230b8f4ea51c0a809, 0x21cc47c17a02b235a28a7a955f93c08c30821b79ba095823144181f9100a6e8c704280a515c24e85b813416d1b60384ab653108a012230447689f3f0d974006002000c004001),
  (0xaf54f29a47063c6289712a1b017820, 0x3b47a05ec7c023930b014d394cba),
  (0x8c2ff1c6a844ea3145986a, 0x8f40ac47645721500104602779ea02f416d1b6156ca62abe89fbf0d974006002000c004001),
  (0x1185c5a844ea8e0c918f28e3144b8950d81a810015, 0xe5c82611c90440a71904e50d6e3224d9266420808003e0610641106880374156c2282e404c85b8090fc365d000c004001),
  (0x54451c37009, 0x13f9cbcff6a6353121488de17a37644fc8c05811adaa084f71923cb88b0fdca831b30d794e6a720870dbc2983788c7a6348d20c237408c40a4a6e00f812230402024e84286e22a11500a7c4280510b68db01c255b2c20388a62a7f8b1460631647689f3f0d974006002000c004001),
  (0x1bf2383244104b894, 0x293cdd836b1ac89ec00c004),
  (0x71ce215598312e2500a809, 0xa6838309f8ff43683fac650828a32533a9b8acc3668658dc132c4705199ba046841654c0328e480a802912748e619004c82682da36b070956cb0a53108a26b809047689f3f0d974006002000c004001),
  (0xe39559923062580a809, 0xaf95a4feb0921ac44c020c35d54d03288e6a204d70dc132c4705199ba046205211592740a209a0b68384ab60e22c294c41fa04823b44f9f86cba002000c004001),
  (0x51c37009, 0x1598700a6e2c5c65a32a07e2b292b41fa16e1b8c608ad429f10a457232718b8c082686d611489f3f0d974006002000c004001),
  (0xc990d, 0x8e0213519952d42e9968cbc4f82c89011752a10ad609e07d0dbc9421591b88e00ad414a2b3170c21416d1b60daca6316d2c69f254dc58b002bf0d974006002000c004001),
  (0x1185c73754002744b009, 0x17f08108dd470c4ecfb2a9b89a8a00ab91970aa285c6b054b0b71fd44269042b2827232c4a12b003f46e256a08baa0c45622c8cc014413416d1b5956c1c45852988d788ed13e002bf0d974006002000c004001),
  (0x8b6e35c3acf3c263ca08a109a0a40f005, 0x13e276e1f7a64c1703ee0ab80f86d86174408018008002),
  (0x38d70ed19679f03c6784a08a10520980f005, 0x2e07dc99344b98f120807d0b9c6682ae7a00b68db0a627f01b9bf0d974006002000c004001),
  (0x46071c8e0f08c705209804805, 0x12283c937e9ca1f70fb512e88231d24104062751a12a007063698cd8d85502a7f14284bca9f1981bd8dc86e22221f0026413416d2ad9614a6236a1a91530a960c323b44f9f86cba002000c004001),
  (0x1185fe38b5aaaf51c06b05209804805, 0x39089250a80f622faaf4ff434b3db26f535079747802e546224120893306de4d92a48d6404682744b928113419004c85b46d60e12ad94c4ff658c31e23e520847689f3f0d974006002000c004001),
  (0x8c2e316bad547051c14809, 0x721124a1501ec45f55e9fe86967b6478a6a04e43083cba728172411266004407c61644005ba33a27b5410904ad43e02479fec6e235b1ac85d82d054d25a952e3305492a9149542e09904d05b46d60e107114c422919789f3f0d974006002000c004001),
  (0x38e47051c0a009, 0x924e420f655e9fe86967b64d423c41722723cb90449988544c9a09d12e88231e23e520820613c9ea1328abe23015ba33c13853f9fec48256a8ce123c6e23590bb08582d054d25a952e3305491bc0550aa452550b864013209a0b68db06d60e12ad9610a623808cb884c8ed13e002bf0d974006002000c004001),
  (0x4615aa8e0fe18e0d60a404805, 0x39089250a80f622faaf4ff434b3db090491e168292c598f688f12088d642603713fdc660a920c1011a09c9424a30c8088813209a0b68dac1c2a6c2ad94c44e43083cba3e520847689f3f0d974006002000c004001),
  (0x461708a791c1921e62384686b, 0x2d048f292a85c6267a855f22b86b640f4e5128c2da36b2988d6461063c4823f0d974006002000c004001),
  (0x8c2b5569a3828c1ac14809, 0x22ce0672a905da3409934d412d234282731d02e417013826613a4ab47cd1b88dbcff6042044aaec942897250128c05819004c82682da36c2c3a9b0ab65313e4a3e520847689f3f0d974006002000c004001),
  (0x8c2ff1c5b755ae8e0c714111e0a413005, 0x4920f6390a1508beabd3fd0d2cf6c8f120880444829a805c8fb807c8810b981f634519f1bc0d78b8c2850980d6233004804d15248ed13e0b68dac1c25842989fec4e47970043f0d974006002000c004001),
  (0x8c2ff1c5ad75408e0c914111e0a413005, 0x1ea1328abe2b70d6d4631a313c84e2344a7f8cf953c1863780240dc8c8e35e2e311da27c36c1b59610ff65bf1428d642603580043f0d974006002000c004001),
  (0x461716af55123831e5041781e, 0x7dc9ca01f185910027b0bd2a08ab60e208a000c004001)
]
private def learned55 : Array (Nat × Nat) := #[
  (0x8c2b5d1c14618a1bc35029, 0xf5099455f15b86b71a518446904f21382ad15a87c048f3fd9f346e20890bb05a0a9a4b52a58db0f9209904d1548a4aa170b73f0d974006002000c004001),
  (0x230b8d544a111c1fe18a1b83503d, 0x7d919144009ed32a24f126c500adc3260bd46606d855b08a44fc13209a0b73f0d974006002000c004001),
  (0x8c2e39c5a3831e518828c50dc1a81e820, 0x45322a40534e513311323e0518c694fa035b8d3aa0c21c35e0aa1f3464c1301b5838870055a2b5157cf9209904d05b9f86cba0030010006001),
  (0x118555a3819a31417829, 0x1f651c24082fe2376276a9b89a893ceb256624a191c50a60813d95702d28800aa240c7d43260d68d6094256504e05ea33016d1b5956c1c453108a152cac00fd25f458895a09904d3f0d974006002000c004001),
  (0x46171c8e00a009, 0x22ce169033123c0ca0c11260c20f2f1a82ad15a86e31a910a469811216e8d10d782601541bc1f2450009a1b5a9b0b083808cf884c8ed13e002bf0d974006002000c004001),
  (0x38e4701bc0a009, 0x8ce085891e1760b412d4aa452550bc6a84260057e1b2e8004001),
  (0x4605b2800628a50dc1641d820, 0x94416d298c5fd206fc365d000c004001),
  (0x71c8e00a009, 0x17203364c61f018202d31ac114893019a7cf2afa0306d51ab8d5467c64c1301ad46600a209a1b5956c70047689f3f0d974006002000c004001),
  (0x23042b71c43c0a809, 0x1b94624ae680c54088a531a4690611ba04620528cc12740a209a0b68dac1c255b2988da809047689f3f0d974006002000c004001),
  (0x1185c69912bc25c0a809, 0x72f13f9fed4c6a622379bb0b026e8172a2be3304ef55d05b813436c2c3812230447689f3f0d974006002000c004001),
  (0x8c2e2d4223812e05404805, 0x1191841220d10027c8d7a1488c035b8d2807cf2e22911526348d20c23740b90ad51980b701447c009904d0db0ab6114024460804047689f3f0d974006002000c004001),
  (0x1185c5a3828c25c0a809, 0x1cb8472826029a7289b2040208c64099888313d9f40f2e35b114c4fd13298d0bd11a63600c23e69ba02dc190028956c2285bf1721f2409118223b44f9f86cba003000c004001),
  (0x1185c72ab30625c0a809, 0x232a8801f515942f416e04c956c2280fd25f460a27cfc365d000c004001),
  (0xe391c009, 0x46484f6a821adc4fe36217a8d829fcad43718d9466635c79711488a045498d234830c1846e8024460a35a1ad0980d686b22e48cc014413455b07111da27ccba002000c004001),
  (0x46171ce351c894, 0x9010b200b227c04204d13a4ad410e1b785321245a12df89f05ca15755d0de02da36c2c396101c45312c5bf0d974006002000c004001),
  (0x46171c25c0a809, 0x8729cc6de3662b50530fdc3718d908a131a4690611ba046205224e8de0b1604802882682da0e12ad9610a631b323b44f9f86cba002000c004001),
  (0x8c2e2cc10c718a1a81480f, 0x3de27207da9bd3da8d20ff00f4123a6a84863414d69fba366abf3d4a6a41726171f70f8007c17613ca204aa424009c0a2449654953f85c82c47fb0328dbc1c256a03d93c8a9a4b52479528ae609904d0015f86cba002000c004001),
  (0x46171caa91c99018a2501a029, 0x93232c8be1fec7c04c0304092d42f1b60b59a2c676a831af29cd4e410e1b785314fe3781b315a895655b2c20388fdc3710e98269f86cba002000c004001),
  (0x1185c7374556608a30c515e2503706a, 0xa9b204238cd3268b19ea0146547ca2ae0df00285892c4062064a8824818fa82d616925085e8c1016d09f156c1c453126d158097c24b04cbf0d974006002000c004001),
  (0x1c738a306518628a4, 0x32a4028da0f947cb2ae1fdc6f85892c40c94ac032609f0dc4f92cba0030010006001),
  (0x46171c6404a009, 0x1250ec427e2b4991c10428e40295506d07cb1b815706f855312718202d29038dcc6e0fea5652b003f40642148cba85ca964a125f16fe2c51b70ba12ac5202138da81fc3a622b13d162c0a209a0b684f8ab658529889ec8ed13e002bf0d974006002000c004001),
  (0x46171ce2155a59472644a30c5, 0x17f11ba408470c4ecfb0a9a1ae86b10145632c40df0ab816e4820de09400fb0b68db427c58407114c4f987c91403f0d974006002000c004001),
  (0x8c2e384a009, 0x8cb46d442654b50bc65e37609c2b2a9e822e3712b52a0a37435b8da162c1340e28d9c4f800acba002000c004001),
  (0x230b8b5aab4d1aa333041bc14809, 0x3d048e7f81a426a81727b54dea3c14624111f7136505089744d18f11f88f948246d82902400cbc6cc91e7fb0bb0dbd5765490b4153496a54a06105b4b0e0e12989548a4aa1789f0015f86cba002000c004001),
  (0x1185c72a25401b835809, 0x1167033a410004001),
  (0x46171caa807009, 0x45282dd1be8b394c1ef6a830370d7865a7cc3e50468298a7f8cb8de0ad452504d16101c41158d98dc42d016989f3f0d974006002000c004001),
  (0x8c2e3955009, 0x93232c8be1fec7c04c0304092e37a2138da8d386831bf1162a0c6bca7353904386de14c1b329fc6f07ee2b5014413455b2c2038a36637123b44f800acba002000c004001),
  (0x1185c7009, 0x1f505e897c8800b724109431c08de02642da55b298845227cfc365d000c004001),
  (0x1c7009, 0x50b95304282138c401f42e65551ab8938c1016913d22052068801420c947d616e2c485e920837f25f958494255f0a89684fdc37b1c2c6ce3820990b684f8ab60e22c294c422913e002bf0d974006002000c004001),
  (0x118155809, 0x4264702a628cd42f19714022e8fa456203d85c91022841b4855c7e099607d8dbcb121591bf957c7d617a0b712fd2081512508dec13216d1b604f8ab6585298a73a38513e002bf0d974006002000c004001),
  (0x46028e344638bc05e05407809, 0x1161bb0b484151af832158a0fe2b0c6286c2a7f8c4a9c8ad08af8c405509dc5808c30dc86e222911408a832005104d0dacab60e28e1830d31a4768e144f9974006002000c004001),
  (0x38f70eb65551f132243c6283405e05407807, 0x1161bb0b484151af832158a0fe2b0c628b00a722b422bc2a84ee1b58388134cba0030010006001)
]
private def learned56 : Array (Nat × Nat) := #[
  (0xe35c3aaa3e2644a30c705e0a007809, 0x37611b845aa4c50faa58192471062a6581f67cc1ac47143200511b6156c1c47c9061884c8ed1c289f0015974006002000c004001),
  (0x6e289c14009, 0x23883242080c537408c40a519824e82682da0e1298a6581f621323b44f800afc365d000c004001),
  (0x38d68e640a30c705e0a004805, 0x7f913e9c194d6a691b39f2c6df1c720a91d0fe60c84e7aad44f627c11422003d898d1f580dc8d21900288264ab65842c304501fc4bf06183084264768e144f800acba002000c004001),
  (0x8c03446382f05007807809, 0x132c6de03e1f4a6b4c2c8803cf89f1f8c3588e4462238c3693e708a44503613e6c71045498d8cc05e88d205104c8268ab6114061084e3864768e144f800acba002000c004001),
  (0x46071ee2da32d757aa88a08a10d40a41301e, 0x2434d426b499603e30ba20425e13d3d085c844207b23b44f95001621a88da426a4f22ad9fc4fe058c53f991df86cba002000c004001),
  (0x2303fc71ed196c2d7578878c91410d40a41301e, 0x2765398da0ff47b21a626a0f3e2434d6932c07c24230b2200a9227c3f783842290921ac04c82dcfc3002000c004001),
  (0x1180688c70d407807809, 0x9943cdaaf0adb1cb8e50a20a9e37253909e0ad01351b7a9d4fe254d2a51538a991c98cc0dec6e209904d0dacb0b1c3247830c2dd1c289f3f0d974006002000c004001),
  (0x23007c0de1a807809, 0x79b4582af09dc3588398ae4f3e17b7e308a931a469234084c96a03913c04d54ea1763f88dbc9823e025f92f633037b8e6030817619002882686d63362ad9614aa4a170b711da38513e002bf0d974006002000c004001),
  (0x46068c8e45286e05e0a007809, 0x20e617b15c91a008488d13e1f306de98d1f012f48d31cc0611e7cdd07f01188da40a47ce24ec60854229f18d06402da336070956ca621148e1962c4260858cb91da38513e002bf0d974006002000c004001),
  (0x8c0ff1c7b465aeaf1482674728790d19018a1f03706a07a0a407804, 0x8d720820acbcc5ee13126b011823a4d6c5e433024b24b0450fde31665d0010004001),
  (0x8c0e3dc5b464ce8e4a30c50f81b83505807a0d01481f, 0x45f04967ce1b49fc239e4cb260a264ad037b3e60dbcb0b1c304d05a42c63e026012f5f86cba002000c004001),
  (0x38f5aeaf11c98f28c3141781e, 0x3e265a6b4c2c88013e1f302285bc04cb2e8004001),
  (0x1181a32390f81a82c009, 0x9f0eb28802118fa41f436f8e89e7c49a6471431fc0ace3693e7094033024b8e618202f51d010a012239c2573eb0d84f9a31a1b8c65c44605104c82686d855b08a470cb171cd0b705a48ed1c289f3f0d974006002000c004001),
  (0xe1db933f578834ea9b019a318628940740bc07805, 0x11743f13eb8284ac8a961281d650164953238a186b827c1b603894dc006002000c004001),
  (0x38d70ecfd138cd18c3144a03d0740bc07805, 0x1f4049c5533fb474cacf1c356189e813c36c09f12b0aba0fa2af03ec1340087e1b2e800c004),
  (0x2302d80f81a82c009, 0x1d8892a27d4031554c8e0821468d9cad024e3e61f2c6df1d407f08506d227a0241f391006e81258fae3986080bd12fcac23618e908c4f9a28018d0d600a51978cc127639a09904d05b427c0e12ad94c42291c30b705a48ed1c289f3f0d974006002000c004001),
  (0x1c7ad92822d059805, 0x11e21508bcabc1b58fac00c004),
  (0x38f5b28e0c80c51681b81780f, 0xf36abc45812fc2f51d644009ec4984ee24b0dacab611418a8265974006002000c004001),
  (0x1c7ad95083143501f, 0x2783cda2c026a4ee55e1fc46d64bf65d0018008003),
  (0x8c02d02c009, 0xac51af9584b487d6127894132b1d73e516f0ada15410a0120dd11cc30447606c27cd18d465cfdd1cd8ea81884620528b692742dc09a0b68dac5ec0e12ad8388a631c347c85a48ed1c289f3f0d974006002000c004001),
  (0x1c3b46674b65680c316603c04805, 0xe4224842a03d48bc9bd10998f08d31cc247830942e0cd12e8fb531b169168139cf364991b7810915c32630445b494002c2e313b8286ab51f002682da36b2ad9614a625863f8aaf238513e002bf0d974006002000c004001),
  (0x1181fe3465a48e50d1ac0d616014820, 0x3b06d07fa3d926a8698ad93cf9fc06a27a14d40908480549110a878c784d82478dbd42e4a044d05b41c255b2988e10fde06748205a5f86cba002000c004001),
  (0x4600b00a40f009, 0x8bca6b449605350bc74a3991db05c1fbc6b03ee8ed45a40461351b090849cea752659fc46e636f021129912e4a2250128c05916d0bd0dec0c80563040dc444619004c82682da36c2ad9614a631d90b4c70c8ed1c289f3f0d974006002000c004001),
  (0x8c01600f009, 0x47323040bb1099ba23b823102945b493a09a0b68384a6216923b44f800afc365d000c004001),
  (0x8c0d18c70c705e05407809, 0x1e7df8c22a4c691a40a255b06113c88ed13e65d000c004001),
  (0x2303fc6e8d194821e434638c08c70d403c04804, 0x4971792a905d8968243032884e3bc223536156c91e16e23b44f800afc365d000c004001),
  (0x8c01a82c009, 0x8be092e2f26e850bc77d35a0531124748fde3588ec12e84464e753a932c0844a644b80b00ad1d911881486df16d24e81446f63e025f930097a09a0b68384ab6585298c7742d24768e144f9f86cba002000c004001),
  (0x11802c009, 0x3e00bb12d0c7848f109954942f182033c7763c0a6c0b4c4f800afc365d000c004001),
  (0x118035809, 0x6b117a8bf94942d0499194a9c89ce4212659fc46e636f02145b442606444b928894002c0c8026413416d2ad94c63048f948247848ed1c289f0015f86cba002000c004001),
  (0x8c0e3da323943c648a086e0b20a41000e, 0x45e88424cb032225d1f01904818ca46de16d2ad94c4fe237307d29c9f86cba002000c004001),
  (0x8c0d19412272ba3142c82f, 0xcf8fe06cd193a2012063e925005ea2da16d2ad94c42284bd04c8269f86cba002000c004001),
  (0x1181c7b8768c518628590760bc1000e, 0x478c6b117f27381080589031949f286df1e43eb084c0401b40b6956ca627f13e48264a4a16b002bf0d974006002000c004001)
]
private def learned57 : Array (Nat × Nat) := #[
  (0x1169c7b445b0b4cae894, 0x1a2c6785a40712018006001),
  (0x23038f554518628590760bc1000e, 0x203aa591866cd3708cf80281883e70da4fec37e2ae97c8f943298f30c9c3548824400facac2ab52c5162064c3250bd240c97e4a28f28d8465a7cd08d05ac2da13e2ad8388a6258626d04542287c904cbf0d974006002000c004001),
  (0x230009, 0x4bf3f88ca4f944bd30412663cf19729281a02dd1e28f0c70cab64768e144f9f86cba002000c004001),
  (0x16407809, 0x6588035421578ad636f04f17114e43292c42aec64a09a09f161c9331e88e144f9974006002000c004001),
  (0x46171e89c62859, 0x192962100632c54215ad20609e8a284f81f455e07d8269974006002000c004001),
  (0x2c809, 0x1160481a9fc65256a5390564b885251b785a23d51e955d8268b0f1e88e144f9f86cba002000c004001),
  (0x1185c7a8442c3143501f, 0x4f27a909c2afcff68d626032e8008003),
  (0x5449d50b21441831c17809, 0x46384268832a6c20957e1143d4c7a238400565d000c004001),
  (0x230b8f434830630a31320e817820, 0x5642afc47c8730bd015a3d916053fa200ad427d03382693571eb89f05649e046110a2aec36836f024161cab611407d9ba142ecba002000c004001),
  (0x1512844348590a20c1321a81d009, 0x153442718e441c208ff613813cc7b63dc2e755d91d8b0e11453785ba3d11c289f0015f86cba002000c004001),
  (0x544a110d21642864061009, 0x26a542e2144d5884e31c27d44021cc47c5c08f789382f46088f6015957616e0b491d8b0e55b08a24123d71e88e144f800afc365d000c004001),
  (0x16b809, 0x49475607ba1cd37a17647812d1104411109a0a23048fc47c98f0aa420613c865c91e0c250bc580f5213855f9fec9471458f84248b8ca7f2b50564ade4f023085a413416d1b5a9b0a625c48f5c7a238513e002bf0d974006002000c004001),
  (0x1185c7a2718a0e814820, 0x4e710f86e256a42e9dc4eec42313f991d00655304109e851e88054295ac7d209e125885049c17a07d0264330a17024152a1262300b716ed208222028ab0e28a5c08cc0db027c55b08a157897a0fb04d3f0d974006002000c004001),
  (0x9, 0x5198dc631a470109a20c7ee1812678308dd11f20f608c612623030400dcb7622202901455865c02af12f41f719823b26582dc9042500dbc2d209a8f8c7ae3d11c289f12742da36c070956ca62114002bf0d974006002000c004001),
  (0x1185c78c3, 0x3d4aafe28a2d209c29fc9d27fb1b88108a1e4a325080b02c616d298c7cdf86cba002000c004001),
  (0x118614b8f, 0x8c12031f4950a5fa178aae853e1a80568b951faa173e48a0063457226e96a05d65911b79700b88a6f5390b9c2dc90155da4102c81622c3839022b1f48f9bf0d974006002000c004001),
  (0x1185c78d1, 0xbc4fa40ad4609f24500a1a2e00a7d42e0c52bf93a95082ea1b7a00cb88588537a9c85c62e70b724051faabb4822b0c2c81621b604f8b0f1f48fac7cdf86006002000c004001),
  (0x1672853a03085283b, 0x117e77f0b4a40df86002),
  (0x230b8f, 0x33104a0b6e3714a792a953006e0b4a2300da2bd0b897c00628c33320ac05f058c0d10ab63ee0432dd8a2918412127503a11fc32d2c88dbcb88a6f5420ba9006ac318529c8b102e717185b92029048fa0304c920bb18d47da3eaabb07485942c81620b68db05ec33609f161d4d80e2298839022a0058f9bf0d974006002000c004001),
  (0x230b8a6aeb5d179832320bc13817, 0x1a3d1c4a273ed9020a4816654cc7cdf86003),
  (0x1185138c2, 0x51c5d058e2df201c2be2f38fc8becb322ef2fd1fdc55029f0d402b45c82e647e991942e7c918d0480ae04db2de9698b7e14c1be1628b125881718bad2025911bc05b82ca1640b10bd827c58407204563f09048f9bf0d974006002000c004001),
  (0x230b8a6b2aa11ca263065f068827, 0x54c94905e6a264021a3095a5aa17d9f2cb322ef0b724109423780b305b4b0853107204563f07f71b8c7cdf86cba002000c004001),
  (0x8c2d655da392f834461027, 0xa263460bed1407ee3e716fca4810f274c7ecb12a801718a7d2028fd1bc05b942e1660b2058827c5848fd47e12080668f9bf0d974006002000c004001),
  (0xd91922103081e03b, 0x156a40c116169287a2782c62a88f9bf0c004001),
  (0x1185c5aa332451c6103b, 0x114232d2eca3f855a779175050cb64693093165c34a76945147f42521281bc1a305f67ee17205e0b6e90147f96a41d28a01b785b82cc1640b100206d83362c216141c81158fc13a63f49048f9bf0d974006002000c004001),
  (0x230b8b32451c6103b, 0x5680694ff66920688ba94e4a8254029fc21d1fe4810bec5e2aba3f702b45ca2e4480a3fcb5236f0b305902c43362c383881c811508a47e23f45258f9bf0d974006002000c004001),
  (0x8c2dcd55a5545e83cc111814a1b835011, 0x54e0de8b6c767349223880040807485c8b981662c213681c811503d8a7e3e6fc365d000c004001),
  (0x230b575568bd1311819c3305286e0d413c1d811, 0x6024a7972c57a08d2e61020954a99900238cbe22eb3461a5cb241660b694c49b41151b847cdf86006002000c004001),
  (0x8c264861027, 0x2db1d9c5d080517ec8045e680424c12b4a265aa0b4a40c0362ad47f0cb4b241233fb8dc63fe64918d47f05e2aba2c38b9942e0662c482b43502e51720b8d2020e91b805b82ca1640b185885ec13e07204563f49048f9bf0d974006002000c004001),
  (0x230aab3261681d82f, 0x5a40dc88c4a801b457c1712f800c51c869b2040be4b9858f0d10ab8eb82a84a6048c5164aa2d6aa74b8465d2cb0cb55a68a00210be06ee5b3074964a2585c31c005942da36c1b58cd8b0653126d039022b1f83e4a9b8b1658c8f9bf0d974006002000c004001),
  (0x11862f38157ea9142a3a3644606005a, 0x16903722312a006d15f05c4be00314721a6c8102f91459730b1e1a21571d7240464619713c895402c2cb02142ca1620b68bd866c53126d04545500058f9bf0d974006002000c004001),
  (0x118461027, 0x12a02be03705a411a89e4514810b6e371901992544a52425523f865c59654e9708b5a65d17c0ddd5a62ea0a52428a785c3450010a25858d2d98e00f92a6e2c59632404178480a3fc1d216e0b285902c616200405b46d836b17b0cd8b0653107204563f09048f9bf0d974006002000c004001)
]
private def learned58 : Array (Nat × Nat) := #[
  (0x1185550c2, 0x10824419a285f67ee17229b8214a833fd8b9c5d4a7253f8438afc0c348099186de16e0b285982c836c17b03882292058fc0dc63f49048f9bf0d974006002000c004001),
  (0x45f880dcc878a2, 0xba14e48052be96245c613e0030010006001),
  (0x1184c90c2, 0xff91bca4e34b9a045fa37a90386049a03703fb95d0be22eb2b9964a40d1fa2c486a05c82e3061a404c8c1650b305905ec13e2c2045640a0058f9bf0d974006002000c004001),
  (0x2308c2, 0x15e87000c3537162cc8d20890285946d62f68fc47cdf86cba0030010006001),
  (0x4614707bca1826, 0xb4426e7fa1709ed014c8f13cb89c946235b55f1ea115c40f208a0a06b22d231da3ed4dc13817529c8216a7f0870a4894e4e92790dcc6de4d93fd8dc4084646287928894089a25192840580730b285902c61620b68db46d62f6298c82432e0058f9bf0d974006002000c004001),
  (0x8c28e063827, 0x10451e68292f197ac5709601adaaf8f509174b2259852e4b06cb1ee8f2e2a24b50d986bc69653729cd4e42f408584395024a725913a453e2a1150068010a3731b780d09b237102114949e44a225000b51344a325080b00e60720b505a02c81620b68db46d6531904c7e091e0058f9bf0d974006002000c004001),
  (0x8c31791c0c7, 0x3da0b851e227205328c49b2a781370d6d57c7a845723c881e4114140b48c768fb53704e05d410b53f929c9d22921b99fec6e204228793c894489a251928405849d039c82832e1640b185882da36d1b58384a632091c1482c1840058f9bf0d974006002000c004001),
  (0xaf54d23831231861811, 0x1dbc5705e3479a3c82da5317e1800c004001),
  (0x8c2af51c0c6, 0x1dd057082a2f5a0a482320d34b0bd12d8a812590c205401a127d0c555044e901a0dc40846e806080b494202c0390b902c81620b6a9b01c453108a48263f058c50bc7cdf86cba002000c004001),
  (0x230b8d, 0x1691ea02708ae55f13bd4fe4e93fd8dc408450f25192840581630b68db0a632098f9bf0d974006002000c004001),
  (0x230a38, 0x9bc26f20a3fd48324160c29070d6c93a0e1907a9b94e410b087129c9d23731b78dc40844a2250128c94202c03985b46da531904bf0d974006002000c004001),
  (0x2308c7, 0x145c52e33f23c4f767b31701fe02680a4167a3c882282831da3ec5d419724785a0a4a29f1af29cd4e4a7f0870bec6cc4e90428a446de7fb1b89fb808450f279162c9404a325080b02cc1640b185882da53190848263f00c2002c7cdf86cba002000c004001),
  (0x461, 0x7be33f10386308f2478a3b4d14a83208805463235e414971cb985d10d193ec6584fa0658a7d4e6a7253f84386160c11b313a4ff637117da9b06de7ee021285c9404a325080b2423210904c7e02cc1620b68388a624da08a47cdf86cba002000c004001),
  (0x68cb494828242c6402d03d, 0x235062e5c70d1832d4ee6cb1b48bf8fe031650b93e89e41660b1045010a00590947cdf86cba002000c004001),
  (0x1fe3465a4a414123943c8610b06e, 0x12640ce16a49f0ae42dc5e3017a354dbe2f53eaa4e84102d53fd1fc06d0369539a9dc3422a114fc84e1244fb55a85902c61622c31fbc652384539484a3e6fc3002000c004001),
  (0x1a32904728790c0f20dc0f014818, 0x4960b524f85725eb0d0866002e2a349fc248f3eab53f80da86d264627929e14ee1650b10bd8b0c1141508a8053f2128f9bf0d974006002000c004001),
  (0x8e4630c3, 0x65868d4ee3693f80c58ba24fa90a93ec6526e841490405cf21484929c89ce0420162a509627f11b0929c70aa751b780d06e67ee253128005a4a325112846f61620b68388b0a53108a285c0e607290947cdf86cba002000c004001),
  (0xb64f88c3, 0x79b4572af09dc36a53c129894437b0b68dacb0a5319093f0d974006002000c004001),
  (0x630c3, 0x8af207a0a4ba25c718a86909f64fa0668c98d982ff3f884d45402d090b8d646b12165372a50216361253a9d46e650f25312886f61670b185882da36d1b58388b0a53108a285c0e72128f9bf0d974006002000c004001),
  (0x6186e, 0x5725eb49f20a42d441090a24fc91e63b50f15f09624d83f88d6070a79f90b8a84540a941729fc06d2a7714f868010aa6e0858d8494ea751b780d06e64a625000b51344a32510dec9e40c30b205882da36d0711614a6321803981c800b2128f9bf0d974006002000c004001),
  (0x7f8dd15e26743c860c918e, 0xf627fa1710da014e9385398b3836855b3cf8b2826450f0b1c84a3e6fc3002000c004001),
  (0x3fc70ed196baaa4725d4a190b2023dc1300f, 0x11a47a135d8d445fc7f090d28788204b126c1fbc47ea4924da0a00e063b47d8b9d4e457c0619fc4c8c3850b285982c816d17b14c46e658b3f7065c00b2128f9bf0d974006002000c004001),
  (0xc3, 0x8ad3d01af06a4a4917f9fc426a40f24d9fc06d2a7716820a00e02cd90b98ed1f612f1ac8d605c921b0cba9b821648f1b0929c2d0292148a9d46e603429293c86de89a253128c9444a12500db418402d90cc8600e60722878dec2ce1640b185882da36b2c294c400b2128f9bf0d974006002000c004001),
  (0x800d91932144206c83d, 0x1a606c176514232d47f0ab91ff04104d05880103368b6c8724251f37e1b2e800c004),
  (0x8a2e38d919321442037027, 0x1470424324866113c1694818ab81162a890e943cda06db2cc0decb1c8a00b385942c616e17b16152081151c20bfcf9321c90947cdf86006002000c004001),
  (0x57c8ece91b22103381e03b, 0x113c1690370cbd25459515f845411a2a87e1800c004001),
  (0x71ee34c9825, 0x6e0b4a23125406d15f85c4be00314621b8c5f459020317315081a2157c10643e64950d948c9528fe1978a307045ae2d69974b2a2f71ba0269214a972c197051407c98b69918b680c302103a4af653d27305942c616200405b42dc36c1b58bd866c53126d0391208115537162e4392128f9bf0d974006002000c004001),
  (0x2bc, 0xa48ba556458e90f0e12440025323285c18657b29e93994dc58b17296d070690107485942c816d1b60dac5ec53107204564392128f9bf0d974006002000c004001),
  (0xe38d9108, 0x28d8848108404a0005e02a336616641fe1512d0859c5fe1988fe8a7d1fa64650b8c68ae65a91bf9fb8b120ad1720b8d20237b44685942c81620b70bd827c0e22c29618b180e4482045422838502148864392128f9bf0d974006002000c004001),
  (0x38f71abd8c18d1, 0xb1e8081738514b7c5bc3e5a8dc5dc7f61792ad4b125880568b905c69010b204f8b0c58c2cd9fc244321c8f9bf0d974006002000c004001),
  (0x1c7af6306464840d1, 0xfa88c220317e85d65bc2c91f28f9c8a03679b505ce5a43452a1417436917f488d470a391bfaad4b122e417186a120237b44685982c816e09f0388b0a5862c6241022a11402148864392128f9bf0d974006002000c004001),
  (0xe3d7babb41a60ca300d, 0x2ac46fa7d22de2304f9428017396908484063451918bf488d2b9937817437f55a9624b102e417186a05d690117f16482ca1660b205b85ec13e0711618b1890408a845150a59b3e748864392128f9bf0d974006002000c004001)
]
private def learned59 : Array (Nat × Nat) := #[
  (0x44571ebdd66a1f28e3441380d, 0xb4e36f1bf2acc226588171a4042c813e072045422442490e47cdf86006002000c004001),
  (0xe3dc62f73064206880d, 0x8c320397e8be237e17595c4b2236f2be030cc8d2261bc96bcd188a037016a644a584340a9cc1742ee1bfaad4b125880568b905c61a8089240550a1650b305902dc2f609f1618b180e448204546d22fe02148864392128f9bf0d974006002000c004001),
  (0x1c79192101b81e03a, 0x6de57c2b8830cc8c42408420045e40ff2cd9fd8fe122791206614e62ee55a962015a2e417199252021650b20bd827c5862c60a7e44321c8f9bf0d974006002000c004001),
  (0x71eb4c63894, 0x15d500c2fc55a96285c82e33452404b481660b204f81c45862c61fc644321c8f9bf0d974006002000c004001),
  (0xe3c638c0, 0x22382e428903daa59508a8520390191866e03658da45fc37e3fb15c4be25fa17596446de57c5390b9e4525730618dfcb1258817186a120288d0b305902dc13e071163120811508a48864392128f9bf0d974006002000c004001),
  (0x1c7ab350689ca3817, 0x28954b2a1111c17203daa1480e4064619b80be25a91b48dfc6fc7f62c496205c61a8175a404b4e5910b3059027c0e22c603912081151ffc8864392128f9bf0d974006002000c004001),
  (0x3644206880f, 0x24502a88fea85d1fb22a0b11632444042910c8723e6fc365d000c004001),
  (0x89cd9108, 0x48acd962fe3fb169c63522c0b4a40c55a58847f17e85c61a81968bad20259144685982c81620b704f8b180e4482045422922202148864392128f9bf0d974006002000c004001),
  (0x38f5668808c108, 0x4509764db432d47f0ab4ece2e72d21660d1437b0710694ed20ba55a8b912028ff44685982c81620b70cd8b0a5862c6241022a11402148864392128f9bf0d974006002000c004001),
  (0x6c8840d0, 0x5f88063490b9cece88e0b901ecb362ad159a3f865a5ab2c99fc05fd22e3b422882f00082da8dbe45b1fd3248bb956a58a0568b905c690147f83a42ca1660b205885ec33609f1618b180e4482045644404218d48864392128f9bf0d974006002000c004001),
  (0xd9108, 0x48a23fa2a850ba3f645522f9110588b18042910c8723e6fc365d000c004001),
  (0x71e8784a03c, 0x17e1a0500c4e127048a942e29f5398bb82847f155a96285ce0ad1720b8d2021660b204f8b0a5862c629ca44321c8f9bf0d974006002000c004001),
  (0x38f6e687c848db, 0x9b85fa20186a120236f0b216309cf22190e47cdf86cba002000c004001),
  (0x71ee348483c, 0x4e04030bf0d024e10a122345cf23153948c85d65933f81fd956a58a2c40b905c69010b305902dc13e2c29618b1890408a845244321c8f9bf0d974006002000c004001),
  (0x71e4244a83c, 0x3023f7267830942e29f3e712b06de4e75390b9c2844e12c2937911a88334082e86feab52c48b905c690103f0da45fc1660b205b827c5862c62410229233002c8864392128f9bf0d974006002000c004001),
  (0x22fb8f57689d068c7, 0x11254286201928851fe80507ee8bd1ff86064544cf06283089b400565d000c004001),
  (0xe3c848d1, 0xfe13e700949bc5fa2022a00c8c29f50bc8d46fd2323448bacb2236f273c8c4d020ba1b48bfa4672340b285b45ec53147e8dfd56a5892c40b905c61a848085982c816209f1618b1890408ac8864392128f9bf0d974006002000c004001),
  (0xe3d139b2, 0x7f02a1457a29f0469730b9522b3658da45fc7f600d96211fc2e30d401f865aa172d3a404a244ac2c882ec6341660b2058c2c416e09f16309b40e44820454229236918001644321c90947cdf86006002000c004001),
  (0x1c79b2, 0x2fc349201911c5ab20085c8fe25cc0d281ec5ce0d114fa9cd4e5092177139d56a58a056a3fd42e0bb18d034066c5861b7c8dc00a2e4171a4042cc1640b104f8b184da072241022a11491b48c244321c8f9bf0d974006002000c004001),
  (0x1b2, 0x1010bf42eb2c9137a2c437f3f716245c838591c48c05c61a8480859027c58c08ac8864392128f9bf0d974006002000c004001),
  (0x0, 0x1fc12365428af408429f04697e8b985ca915a85c0366cb91aa3f80fc37e1968baca244ac2d39644d0236f05d16d4b1036917f0e145c61a82da16cd2020e909384802cc1640b185882dc36c1b584f8b184da072241022a11491cc8864392128f9bf0d974006002000c004001)
]

private def learned : Array (Array (Nat × Nat)) := #[learned0, learned1, learned2, learned3, learned4, learned5, learned6, learned7, learned8, learned9, learned10, learned11, learned12, learned13, learned14, learned15, learned16, learned17, learned18, learned19, learned20, learned21, learned22, learned23, learned24, learned25, learned26, learned27, learned28, learned29, learned30, learned31, learned32, learned33, learned34, learned35, learned36, learned37, learned38, learned39, learned40, learned41, learned42, learned43, learned44, learned45, learned46, learned47, learned48, learned49, learned50, learned51, learned52, learned53, learned54, learned55, learned56, learned57, learned58, learned59]

private def unpackLiterals : Nat → Nat → Clause
  | 0, _ => (0, 0)
  | fuel+1, w =>
    if w = 0 then (0, 0) else
    let c := w % 2048
    addLiteral ((c - 2)/2) (c % 2 == 1) (unpackLiterals fuel (w >>> 11))

private def unpackHints : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, w =>
    if w = 0 then [] else
    (w % 8192 - 1) :: unpackHints fuel (w >>> 13)

private def premiseWord (i : Nat) : Nat :=
  (premiseWords[i/32]! >>> (32 * (i%32))) % 2^32

private def learnedWords (i : Nat) : Nat × Nat :=
  let k := i - premiseCount
  (learned[k/32]!)[k%32]!

private def database (i : Nat) : Clause :=
  if i < premiseCount then ofLiterals (premise (premiseWord i))
  else unpackLiterals 25 (learnedWords i).1

private def hints (i : Nat) : List Nat := unpackHints 94 (learnedWords i).2

private def checkStep (i : Nat) : Bool :=
  let p := database i
  let parents := hints i
  parents.all (fun j => decide (j < i)) && unitPropagate database (p.2, p.1) parents

private def checkWindow (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checkWindow start n && checkStep (start+n)

private theorem window_sound {start count : Nat} (checked : checkWindow start count = true)
    {i : Nat} (lo : start ≤ i) (hi : i < start+count) : checkStep i = true := by
  induction count with
  | zero => omega
  | succ n ih =>
    simp only [checkWindow, Bool.and_eq_true] at checked
    by_cases h : i = start+n
    · exact h.symm ▸ checked.2
    · exact ih checked.1 (by omega)

private theorem derived_sound {h : Coloring} (hp : Packet h) (ha : Anchors h) (hc : ¬ CupCap h)
    (checked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true) :
    ∀ i ≤ finalIndex, Holds (value h) (database i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hle
    by_cases hinput : i < premiseCount
    · simpa [database, hinput] using premise_sound hp ha hc (premiseWord i)
    · have chk := checked i (by omega) hle
      simp only [checkStep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
      apply rup_sound (hints := hints i) (database := database) ?_ chk.2
      intro j hj
      exact ih j (chk.1 j hj) (by have := chk.1 j hj; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkWindow 2757 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkWindow 2789 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkWindow 2821 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkWindow 2853 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkWindow 2885 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkWindow 2917 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkWindow 2949 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkWindow 2981 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkWindow 3013 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkWindow 3045 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkWindow 3077 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkWindow 3109 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkWindow 3141 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkWindow 3173 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkWindow 3205 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkWindow 3237 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkWindow 3269 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkWindow 3301 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkWindow 3333 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkWindow 3365 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkWindow 3397 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkWindow 3429 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkWindow 3461 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkWindow 3493 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkWindow 3525 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkWindow 3557 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkWindow 3589 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkWindow 3621 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkWindow 3653 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkWindow 3685 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkWindow 3717 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkWindow 3749 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkWindow 3781 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkWindow 3813 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkWindow 3845 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkWindow 3877 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkWindow 3909 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkWindow 3941 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkWindow 3973 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkWindow 4005 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkWindow 4037 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkWindow 4069 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkWindow 4101 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkWindow 4133 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkWindow 4165 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkWindow 4197 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkWindow 4229 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkWindow 4261 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkWindow 4293 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkWindow 4325 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkWindow 4357 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkWindow 4389 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkWindow 4421 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkWindow 4453 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkWindow 4485 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkWindow 4517 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkWindow 4549 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkWindow 4581 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkWindow 4613 32 = true := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkWindow 4645 21 = true := by
  decide +kernel

private theorem allChecked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true := by
  intro i lo hi
  change 2757 ≤ i at lo
  change i ≤ 4665 at hi
  by_cases h0 : i < 2789
  · exact window_sound checked0 (by omega) (by omega)
  by_cases h1 : i < 2821
  · exact window_sound checked1 (by omega) (by omega)
  by_cases h2 : i < 2853
  · exact window_sound checked2 (by omega) (by omega)
  by_cases h3 : i < 2885
  · exact window_sound checked3 (by omega) (by omega)
  by_cases h4 : i < 2917
  · exact window_sound checked4 (by omega) (by omega)
  by_cases h5 : i < 2949
  · exact window_sound checked5 (by omega) (by omega)
  by_cases h6 : i < 2981
  · exact window_sound checked6 (by omega) (by omega)
  by_cases h7 : i < 3013
  · exact window_sound checked7 (by omega) (by omega)
  by_cases h8 : i < 3045
  · exact window_sound checked8 (by omega) (by omega)
  by_cases h9 : i < 3077
  · exact window_sound checked9 (by omega) (by omega)
  by_cases h10 : i < 3109
  · exact window_sound checked10 (by omega) (by omega)
  by_cases h11 : i < 3141
  · exact window_sound checked11 (by omega) (by omega)
  by_cases h12 : i < 3173
  · exact window_sound checked12 (by omega) (by omega)
  by_cases h13 : i < 3205
  · exact window_sound checked13 (by omega) (by omega)
  by_cases h14 : i < 3237
  · exact window_sound checked14 (by omega) (by omega)
  by_cases h15 : i < 3269
  · exact window_sound checked15 (by omega) (by omega)
  by_cases h16 : i < 3301
  · exact window_sound checked16 (by omega) (by omega)
  by_cases h17 : i < 3333
  · exact window_sound checked17 (by omega) (by omega)
  by_cases h18 : i < 3365
  · exact window_sound checked18 (by omega) (by omega)
  by_cases h19 : i < 3397
  · exact window_sound checked19 (by omega) (by omega)
  by_cases h20 : i < 3429
  · exact window_sound checked20 (by omega) (by omega)
  by_cases h21 : i < 3461
  · exact window_sound checked21 (by omega) (by omega)
  by_cases h22 : i < 3493
  · exact window_sound checked22 (by omega) (by omega)
  by_cases h23 : i < 3525
  · exact window_sound checked23 (by omega) (by omega)
  by_cases h24 : i < 3557
  · exact window_sound checked24 (by omega) (by omega)
  by_cases h25 : i < 3589
  · exact window_sound checked25 (by omega) (by omega)
  by_cases h26 : i < 3621
  · exact window_sound checked26 (by omega) (by omega)
  by_cases h27 : i < 3653
  · exact window_sound checked27 (by omega) (by omega)
  by_cases h28 : i < 3685
  · exact window_sound checked28 (by omega) (by omega)
  by_cases h29 : i < 3717
  · exact window_sound checked29 (by omega) (by omega)
  by_cases h30 : i < 3749
  · exact window_sound checked30 (by omega) (by omega)
  by_cases h31 : i < 3781
  · exact window_sound checked31 (by omega) (by omega)
  by_cases h32 : i < 3813
  · exact window_sound checked32 (by omega) (by omega)
  by_cases h33 : i < 3845
  · exact window_sound checked33 (by omega) (by omega)
  by_cases h34 : i < 3877
  · exact window_sound checked34 (by omega) (by omega)
  by_cases h35 : i < 3909
  · exact window_sound checked35 (by omega) (by omega)
  by_cases h36 : i < 3941
  · exact window_sound checked36 (by omega) (by omega)
  by_cases h37 : i < 3973
  · exact window_sound checked37 (by omega) (by omega)
  by_cases h38 : i < 4005
  · exact window_sound checked38 (by omega) (by omega)
  by_cases h39 : i < 4037
  · exact window_sound checked39 (by omega) (by omega)
  by_cases h40 : i < 4069
  · exact window_sound checked40 (by omega) (by omega)
  by_cases h41 : i < 4101
  · exact window_sound checked41 (by omega) (by omega)
  by_cases h42 : i < 4133
  · exact window_sound checked42 (by omega) (by omega)
  by_cases h43 : i < 4165
  · exact window_sound checked43 (by omega) (by omega)
  by_cases h44 : i < 4197
  · exact window_sound checked44 (by omega) (by omega)
  by_cases h45 : i < 4229
  · exact window_sound checked45 (by omega) (by omega)
  by_cases h46 : i < 4261
  · exact window_sound checked46 (by omega) (by omega)
  by_cases h47 : i < 4293
  · exact window_sound checked47 (by omega) (by omega)
  by_cases h48 : i < 4325
  · exact window_sound checked48 (by omega) (by omega)
  by_cases h49 : i < 4357
  · exact window_sound checked49 (by omega) (by omega)
  by_cases h50 : i < 4389
  · exact window_sound checked50 (by omega) (by omega)
  by_cases h51 : i < 4421
  · exact window_sound checked51 (by omega) (by omega)
  by_cases h52 : i < 4453
  · exact window_sound checked52 (by omega) (by omega)
  by_cases h53 : i < 4485
  · exact window_sound checked53 (by omega) (by omega)
  by_cases h54 : i < 4517
  · exact window_sound checked54 (by omega) (by omega)
  by_cases h55 : i < 4549
  · exact window_sound checked55 (by omega) (by omega)
  by_cases h56 : i < 4581
  · exact window_sound checked56 (by omega) (by omega)
  by_cases h57 : i < 4613
  · exact window_sound checked57 (by omega) (by omega)
  by_cases h58 : i < 4645
  · exact window_sound checked58 (by omega) (by omega)
  exact window_sound checked59 (by omega) (by omega)

private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

private theorem cupCap_of_rev {h : Coloring}
    (hc : CupCap (fun a b c => h (Fin.rev c) (Fin.rev b) (Fin.rev a))) : CupCap h := by
  let r (a : Fin 16) := Fin.rev a
  have rl {a b : Fin 16} (hab : a < b) : r b < r a := Fin.rev_lt_rev.mpr hab
  rcases hc with
    ⟨a,b,c,d,e,ab,bc,cd,de,t1,t2,t3⟩ |
    ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,t1,t2,t3,t4⟩ |
    ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,t1,t2,t3,t4⟩ |
    ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,t1,t2,t3,t4⟩
  · exact Or.inl ⟨r e,r d,r c,r b,r a,rl de,rl cd,rl bc,rl ab,t3,t2,t1⟩
  · exact Or.inr (Or.inl ⟨r f,r e,r d,r c,r b,r a,rl ef,rl de,rl cd,rl bc,rl ab,t4,t3,t2,t1⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨r b,r a,r y,r x,r v,r u,rl yb,rl xy,rl ax,rl vb,rl uv,rl au,t2,t1,t4,t3⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨r b,r a,r x,r w,r v,r u,rl xb,rl ax,rl wb,rl vw,rl uv,rl au,t1,t4,t3,t2⟩))

private theorem packet_rev {h : Coloring} (hp : Packet h) :
    Packet (fun a b c => h (Fin.rev c) (Fin.rev b) (Fin.rev a)) := by
  let r (a : Fin 16) := Fin.rev a
  have rl {a b : Fin 16} (hab : a < b) : r b < r a := Fin.rev_lt_rev.mpr hab
  intro a b c d ab bc cd
  rcases hp (r d) (r c) (r b) (r a) (rl cd) (rl bc) (rl ab) with h1 | h1 | h1
  · exact Or.inr (Or.inr ⟨h1.2.symm, h1.1.symm⟩)
  · exact Or.inr (Or.inl ⟨h1.2.symm, h1.1.symm⟩)
  · exact Or.inl ⟨h1.2.symm, h1.1.symm⟩

end OMA.CupCapCertificate

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h hp h6 h7 hne h4 h9
  cases e5 : h 5 6 7 with
  | false =>
    have e8 : h 8 9 10 = true := by
      cases e8' : h 8 9 10
      · exact absurd (e5.trans e8'.symm) hne
      · rfl
    exact OMA.CupCapCertificate.anchored hp ⟨h6, h7, e5, e8, h4, h9⟩
  | true =>
    have e8 : h 8 9 10 = false := by
      cases e8' : h 8 9 10
      · rfl
      · exact absurd (e5.trans e8'.symm) hne
    exact OMA.CupCapCertificate.cupCap_of_rev
      (OMA.CupCapCertificate.anchored (OMA.CupCapCertificate.packet_rev hp)
        ⟨h7, h6, e8, e5, h9, h4⟩)
