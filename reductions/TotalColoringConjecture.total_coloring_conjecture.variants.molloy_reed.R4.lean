import FormalConjectures.Wikipedia.TotalColoringConjecture
import Mathlib

/-!
# Total coloring from one-factorizations

A proper edge coloring with `q` colors expresses a graph as a union of partial matchings.
We extend these to perfect matchings on `2q` copies of the vertex set. The copies are indexed
by two copies of the cyclic group of order `q`. A missing edge of color `i` joins the left
copy at `t` to the right copy at `t+i`. The shifts keep different colors disjoint, and any
one layer induces the original graph.

Thus the additive bound need only be proved for an edge-disjoint union of perfect matchings on
a common vertex set, with the factorization given as data. The other input is Vizing's
theorem, already proved for the identification of edges used here in Molloy–Reed R2.H1.
Credit: @kasugan0-haruka. The restriction of a total coloring uses the pullback argument
of the existing Molloy–Reed R2.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R4

open SimpleGraph

/-- The two ends of a new matching edge lie in opposite layers. -/
private def switch {d : ℕ} (i : Fin (d + 1)) : Bool × Fin (d + 1) → Bool × Fin (d + 1)
  | (false, t) => (true, t + i)
  | (true, t) => (false, t - i)

private theorem switch_twice {d : ℕ} (i : Fin (d + 1)) : Function.Involutive (switch i) := by
  rintro ⟨b, t⟩
  cases b <;> simp [switch]

private theorem switch_ne {d : ℕ} (i : Fin (d + 1)) (x : Bool × Fin (d + 1)) :
    switch i x ≠ x := by
  rcases x with ⟨b, t⟩
  cases b <;> simp [switch]

private theorem switch_injective {d : ℕ} (x : Bool × Fin (d + 1)) :
    Function.Injective (fun i => switch i x) := by
  rcases x with ⟨b, t⟩
  intro i j h
  cases b <;> simpa [switch] using h

/-- Use the given mate where it exists and the layer matching elsewhere. -/
private noncomputable def extend {V : Type} {d : ℕ} (R : Fin (d + 1) → V → V → Prop)
    (i : Fin (d + 1)) (x : V × (Bool × Fin (d + 1))) : V × (Bool × Fin (d + 1)) := by
  classical
  exact if h : ∃ w, R i x.1 w then (h.choose, x.2) else (x.1, switch i x.2)

private theorem extend_hit {V : Type} {d : ℕ} {R : Fin (d + 1) → V → V → Prop}
    (unique : ∀ i u v w, R i u v → R i u w → v = w)
    {i u v} (h : R i u v) (t : Bool × Fin (d + 1)) :
    extend R i (u, t) = (v, t) := by
  classical
  have ex : ∃ w, R i u w := ⟨v, h⟩
  simp only [extend, dif_pos ex, Prod.mk.injEq, and_true]
  exact unique i u _ v ex.choose_spec h

private theorem extend_miss {V : Type} {d : ℕ} {R : Fin (d + 1) → V → V → Prop}
    {i u} (h : ¬ ∃ w, R i u w) (t : Bool × Fin (d + 1)) :
    extend R i (u, t) = (u, switch i t) := by
  classical
  simp [extend, h]

/-- Every system of edge-disjoint partial matchings extends, on the stated finite vertex
type, to edge-disjoint perfect matchings. Inside a layer the colored relations are exact. -/
theorem complete_matchings {V : Type} (d : ℕ) (R : Fin (d + 1) → V → V → Prop)
    (sym : ∀ i u v, R i u v → R i v u)
    (irr : ∀ i u, ¬ R i u u)
    (unique : ∀ i u v w, R i u v → R i u w → v = w)
    (label : ∀ i j u v, R i u v → R j u v → i = j) :
    ∃ s : Fin (d + 1) → V × (Bool × Fin (d + 1)) → V × (Bool × Fin (d + 1)),
      (∀ i, Function.Involutive (s i)) ∧
      (∀ i x, s i x ≠ x) ∧
      (∀ x, Function.Injective (fun i => s i x)) ∧
      ∀ i u v t, s i (u, t) = (v, t) ↔ R i u v := by
  classical
  refine ⟨extend R, ?_, ?_, ?_, ?_⟩
  · rintro i ⟨u, t⟩
    by_cases h : ∃ w, R i u w
    · obtain ⟨w, hw⟩ := h
      rw [extend_hit unique hw, extend_hit unique (sym i u w hw)]
    · rw [extend_miss h, extend_miss h, switch_twice]
  · rintro i ⟨u, t⟩
    by_cases h : ∃ w, R i u w
    · obtain ⟨w, hw⟩ := h
      rw [extend_hit unique hw]
      intro heq
      have hwu : w = u := congrArg Prod.fst heq
      exact irr i u (hwu ▸ hw)
    · rw [extend_miss h]
      exact fun heq => switch_ne i t (congrArg Prod.snd heq)
  · rintro ⟨u, t⟩ i j heq
    change extend R i (u, t) = extend R j (u, t) at heq
    by_cases hi : ∃ v, R i u v
    · obtain ⟨v, hv⟩ := hi
      rw [extend_hit unique hv] at heq
      by_cases hj : ∃ w, R j u w
      · obtain ⟨w, hw⟩ := hj
        rw [extend_hit unique hw] at heq
        have hvw : v = w := congrArg Prod.fst heq
        exact label i j u w (hvw ▸ hv) hw
      · rw [extend_miss hj] at heq
        exact (switch_ne j t (congrArg Prod.snd heq.symm)).elim
    · rw [extend_miss hi] at heq
      by_cases hj : ∃ w, R j u w
      · obtain ⟨w, hw⟩ := hj
        rw [extend_hit unique hw] at heq
        exact (switch_ne i t (congrArg Prod.snd heq)).elim
      · rw [extend_miss hj] at heq
        exact switch_injective t (congrArg Prod.snd heq)
  · intro i u v t
    refine ⟨?_, fun h => extend_hit unique h t⟩
    intro heq
    by_cases h : ∃ w, R i u w
    · obtain ⟨w, hw⟩ := h
      rw [extend_hit unique hw] at heq
      have hwv : w = v := congrArg Prod.fst heq
      exact hwv ▸ hw
    · rw [extend_miss h] at heq
      exact (switch_ne i t (congrArg Prod.snd heq)).elim

/-- Vizing's proper edge-color witness (the established R2.H1). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∃ e : G.edgeSet → Fin (G.maxDegree + 1),
      ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
        e a ≠ e b

/-- The additive total-coloring bound for graphs presented as edge-disjoint perfect matchings. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ {W : Type} [Fintype W] (K : SimpleGraph W) (q : ℕ) (s : Fin q → W → W),
    (∀ i, Function.Involutive (s i)) → (∀ i x, s i x ≠ x) →
    (∀ x, Function.Injective (fun i => s i x)) →
    (∀ x y, K.Adj x y ↔ ∃ i, s i x = y) → K.TotalColorable (q + C)

theorem main : H1 → H2 → type_of% @TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed := by
  classical
  intro vizing h
  obtain ⟨C, color⟩ := h
  refine ⟨1 + C, ?_⟩
  intro V _ _ G _
  obtain ⟨e, proper⟩ := vizing G
  let d := G.maxDegree
  let R (i : Fin (d + 1)) (u v : V) : Prop :=
    ∃ h : G.Adj u v, e ⟨s(u,v), h⟩ = i
  have sym (i u v) (h : R i u v) : R i v u := by
    obtain ⟨ha, hcol⟩ := h
    refine ⟨ha.symm, ?_⟩
    have he : (⟨s(v,u), ha.symm⟩ : G.edgeSet) = ⟨s(u,v), ha⟩ := Subtype.ext Sym2.eq_swap
    exact (congrArg e he).trans hcol
  have irr (i u) : ¬ R i u u := fun ⟨h, _⟩ => G.loopless.irrefl u h
  have unique (i u v w) (hv : R i u v) (hw : R i u w) : v = w := by
    obtain ⟨ha, h1⟩ := hv
    obtain ⟨hb, h2⟩ := hw
    by_contra hne
    have ne : (⟨s(u,v), ha⟩ : G.edgeSet) ≠ ⟨s(u,w), hb⟩ := by
      intro eq
      exact hne (Sym2.congr_right.mp (congrArg Subtype.val eq))
    exact proper _ _ ne ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ (h1.trans h2.symm)
  have label (i j u v) (hi : R i u v) (hj : R j u v) : i = j := by
    obtain ⟨_, h1⟩ := hi
    obtain ⟨_, h2⟩ := hj
    exact h1.symm.trans h2
  obtain ⟨s, inv, free, disjoint, inside⟩ := complete_matchings d R sym irr unique label
  let K : SimpleGraph (V × (Bool × Fin (d + 1))) :=
    { Adj := fun x y => ∃ i, s i x = y
      symm := ⟨by rintro x _ ⟨i, rfl⟩; exact ⟨i, inv i x⟩⟩
      loopless := ⟨by rintro x ⟨i, hi⟩; exact free i x hi⟩ }
  let t : Bool × Fin (d + 1) := (false, 0)
  let f : G ↪g K :=
    { toEmbedding := ⟨fun v => (v, t), fun _ _ eq => congrArg Prod.fst eq⟩
      map_rel_iff' := by
        intro u v
        change (∃ i, s i (u, t) = (v, t)) ↔ G.Adj u v
        constructor
        · rintro ⟨i, hi⟩
          exact ((inside i u v t).mp hi).choose
        · intro huv
          exact ⟨_, (inside _ u v t).mpr ⟨huv, rfl⟩⟩ }
  obtain ⟨paint, valid⟩ := color K (d+1) s inv free disjoint (fun _ _ => Iff.rfl)
  have mem {v : V} {a : G.edgeSet} (hv : v ∈ (a : Sym2 V)) :
      f v ∈ (f.mapEdgeSet a : Sym2 (V × (Bool × Fin (d+1)))) :=
    Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  have restricted : G.TotalColorable ((d+1)+C) := by
    refine ⟨fun x => paint (x.map f f.mapEdgeSet), ?_, ?_, ?_⟩
    · intro u v huv
      exact valid.1 _ _ (f.map_adj_iff.mpr huv)
    · intro a b hab shared
      obtain ⟨u, ha, hb⟩ := shared
      exact valid.2.1 _ _ (f.mapEdgeSet.injective.ne hab) ⟨f u, mem ha, mem hb⟩
    · intro u a hu
      exact valid.2.2 _ _ (mem hu)
  simpa only [d, SimpleGraph.totalChromaticNumber, Nat.add_assoc] using
    (Nat.sInf_le restricted : G.totalChromaticNumber ≤ (d + 1) + C)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R4
