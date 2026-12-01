import OMAStatements.S_oeis_a137727

/-!
Split the digit-frequency conjectures in OEIS A137727 into two independent pairs H1 (digits 1, 9) and H2 (digits 3, 7).
-/

namespace OMA.R_oeis_a137727_R1

def H1 : Prop :=
  OMA.S_oeis_a137727.HasFreq 1 (17 / 66) ∧ OMA.S_oeis_a137727.HasFreq 9 (17 / 66)

def H2 : Prop :=
  OMA.S_oeis_a137727.HasFreq 3 (8 / 33) ∧ OMA.S_oeis_a137727.HasFreq 7 (8 / 33)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137727.main := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end OMA.R_oeis_a137727_R1
