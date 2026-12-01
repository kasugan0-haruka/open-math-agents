import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1

/-!
A vertex in a source strongly connected component of a tournament beats every
vertex outside the component. Thus monochromatic paths are needed only inside
that component. The colours incident with a vertex can change on restriction,
so the two remaining cases refer to incidence inside the component.
-/

-- Credit: @kasugan0-haruka
namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R2

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles
open Relation

/-- Locally two-coloured incidence inside a strongly connected tournament. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∀ x y : V, ReflTransGen G.Adj x y) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) →
    (∀ v : V, ¬ ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    ∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
      TransGen (fun x y => G.Adj x y ∧ col x y = k) v w

/-- A vertex sees all three colours inside a strongly connected tournament. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∀ x y : V, ReflTransGen G.Adj x y) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) →
    (∃ v : V, ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    ∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
      TransGen (fun x y => G.Adj x y ∧ col x y = k) v w

/-- In a smallest nonempty set that beats its complement, every vertex
reaches every other internally. Otherwise the unreachable vertices form
a smaller nonempty set that still beats its complement. -/
theorem source_component {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (ht : IsTournament G) :
    ∃ s : Finset V, s.Nonempty ∧ (∀ a ∈ s, ∀ b, b ∉ s → G.Adj a b) ∧
      ∀ x y : ↥s, ReflTransGen (fun a b : ↥s => G.Adj a.val b.val) x y := by
  classical
  let dominates (s : Finset V) := ∀ a ∈ s, ∀ b, b ∉ s → G.Adj a b
  let candidates := (Finset.univ : Finset (Finset V)).filter
    (fun s => s.Nonempty ∧ dominates s)
  have hall : (Finset.univ : Finset V) ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty,
      fun _ _ b hb => (hb (Finset.mem_univ b)).elim⟩
  obtain ⟨s, hs, hmin⟩ := candidates.exists_min_image Finset.card ⟨_, hall⟩
  obtain ⟨hne, hout⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s, hne, hout, ?_⟩
  intro x y
  let arc (a b : ↥s) := G.Adj a.val b.val
  by_contra hxy
  let cut := s.filter (fun z => ∀ h : z ∈ s, ¬ ReflTransGen arc x ⟨z, h⟩)
  have mem_cut (z : ↥s) : z.val ∈ cut ↔ ¬ ReflTransGen arc x z := by
    simp [cut, z.property]
  have hsub : cut ⊆ s := Finset.filter_subset _ _
  have hx : x.val ∉ cut := fun hx => (mem_cut x).mp hx ReflTransGen.refl
  have hcut : dominates cut := by
    intro a ha b hb
    by_cases hbs : b ∈ s
    · have hr : ReflTransGen arc x ⟨b, hbs⟩ := by
        by_contra hu
        exact hb ((mem_cut ⟨b, hbs⟩).mpr hu)
      apply (ht.2 a b (fun e => hb (e ▸ ha))).mpr
      intro hba
      exact (mem_cut ⟨a, hsub ha⟩).mp ha (hr.tail hba)
    · exact hout a (hsub ha) b hbs
  have hmember : cut ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨y.val, (mem_cut y).mpr hxy⟩, hcut⟩
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨x.val, x.property, hx⟩)
  exact (Nat.not_le_of_lt hlt) (hmin cut hmember)

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1.H2 := by
  classical
  intro h1 h2 V _ _ G col ht _
  by_cases rainbow : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a
  · exact Or.inl rainbow
  right
  obtain ⟨s, hs, hout, hstrong⟩ := source_component G ht
  let : Nonempty (↥s) := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨⟨x, hx⟩⟩
  let D : Digraph (↥s) := ⟨fun a b => G.Adj a.val b.val⟩
  let colour (a b : ↥s) := col a.val b.val
  have hD : IsTournament D :=
    ⟨fun a => ht.1 a.val, fun a b h => ht.2 a.val b.val (fun e => h (Subtype.ext e))⟩
  have hr : ¬ ∃ a b c : ↥s, D.Adj a b ∧ D.Adj b c ∧ D.Adj c a ∧
      colour a b ≠ colour b c ∧ colour b c ≠ colour c a ∧ colour a b ≠ colour c a := by
    rintro ⟨a, b, c, hab, hbc, hca, h₁, h₂, h₃⟩
    exact rainbow ⟨a.val, b.val, c.val, hab, hbc, hca, h₁, h₂, h₃⟩
  have hlocal : ∃ v : ↥s, ∀ w : ↥s, w ≠ v → ∃ k : Fin 3,
      TransGen (fun x y => D.Adj x y ∧ colour x y = k) v w := by
    by_cases h : ∃ v : ↥s, ∀ k : Fin 3, ∃ w : ↥s,
        (D.Adj v w ∧ colour v w = k) ∨ (D.Adj w v ∧ colour w v = k)
    · exact h2 _ D colour hD hstrong hr h
    · exact h1 _ D colour hD hstrong hr (fun v hv => h ⟨v, hv⟩)
  obtain ⟨v, hv⟩ := hlocal
  refine ⟨v.val, ?_⟩
  intro w hw
  by_cases hin : w ∈ s
  · obtain ⟨k, path⟩ := hv ⟨w, hin⟩ (fun e => hw (congrArg Subtype.val e))
    exact ⟨k, TransGen.lift (r := fun x y : ↥s => D.Adj x y ∧ colour x y = k)
      (p := fun x y : V => G.Adj x y ∧ col x y = k)
      Subtype.val (fun _ _ h => h) v ⟨w, hin⟩ path⟩
  · exact ⟨col v.val w, TransGen.single ⟨hout v.val v.property w hin, rfl⟩⟩

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R2
