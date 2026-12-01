import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn hm f
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, fun i j hij => by
    ext
    have hval : (Fin.castLE hmn i).val = (Fin.castLE hmn j).val := congrArg Fin.val hij
    simpa only [Fin.val_castLE] using hval⟩
  obtain ⟨S, hScard, b, hb⟩ := hm (fun e => f (e.map emb))
  refine ⟨S.map emb, by rw [Finset.card_map, hScard], b, ?_⟩
  intro e he hecard
  let e₀ : Finset (Fin m) := S.filter (fun x => emb x ∈ e)
  have he₀_sub : e₀ ⊆ S := Finset.filter_subset _ S
  have he₀_map : e₀.map emb = e := by
    ext y
    simp only [Finset.mem_map, e₀, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp (he hy)
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
  have he₀_card : e₀.card = 3 := by
    rw [← Finset.card_map emb, he₀_map]
    exact hecard
  rw [← he₀_map]
  exact hb e₀ he₀_sub he₀_card
