import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2

-- Credit: @kasugan0-haruka
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- At most `m` earlier vertices can be out-neighbours of the endpoint of
a simple path of length `m`. The endpoint itself has no loop. -/
private theorem greedy_path {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : IsOriented G)
    (d : ℕ) (hd : ∀ v, d ≤ outdegree G v) :
    ∀ m : ℕ, m ≤ d → HasDirectedPathOfLength G m := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ ↦ Classical.choice ‹Nonempty V›, fun i j _ ↦ Fin.ext (by omega),
      fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    obtain ⟨p, hp, harcs⟩ := ih (by omega)
    let v := p (Fin.last m)
    let old := Finset.univ.image (fun i : Fin m ↦ p i.castSucc)
    have hold : old.card ≤ m := by
      simpa [old] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
          (f := fun i : Fin m ↦ p i.castSucc))
    have hout := hd v
    change d ≤ (Finset.univ.filter (G.Adj v)).card at hout
    have hnot : ¬ Finset.univ.filter (G.Adj v) ⊆ old := by
      intro h
      have hle := Finset.card_le_card h
      omega
    obtain ⟨w, hw, hwold⟩ := Finset.not_subset.mp hnot
    have hvw := (Finset.mem_filter.mp hw).2
    have fresh : w ∉ Set.range p := by
      rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => exact hG v v hvw hvw
      | cast j => exact hwold (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    refine ⟨(Fin.snoc p w : Fin (m + 1 + 1) → V),
      Fin.snoc_injective_of_injective hp fresh, ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      change G.Adj ((Fin.snoc p w : Fin (m + 1 + 1) → V) (Fin.last m).castSucc) ((Fin.snoc p w : Fin (m + 1 + 1) → V) (Fin.last (m + 1)))
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hvw
    | cast j =>
      change G.Adj ((Fin.snoc p w : Fin (m + 1 + 1) → V) j.castSucc.castSucc) ((Fin.snoc p w : Fin (m + 1 + 1) → V) j.succ.castSucc)
      simpa only [Fin.snoc_castSucc] using harcs j

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2.H1 := by
  intro V _ _ G _ k hor _ hdegree
  exact greedy_path G hor (2 * k) hdegree (2 * k) le_rfl
