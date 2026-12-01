import OMAReductions.R_wp_fujita_conjecture_R1

-- Reduction wp-fujita-conjecture.R1.H2.R1 of the two-point part of Fujita's conjecture.
-- Credit: @kasugan0-haruka

namespace OMA.R_wp_fujita_conjecture_R1_H2_R1

open OMA.S_wp_fujita_conjecture
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- Affine interpolation inside a chart, with no prescribed value outside its source. -/
private lemma local_interpolant (L : HolomorphicLineBundle n M) (i x y : M)
    (hxy : x ≠ y) (t : ℂ) :
    ∃ a : Coordinates n → ℂ, AnalyticOnNhd ℂ a (L.chart i).target ∧
      (x ∈ (L.chart i).source → a (L.chart i x) = 0) ∧
      (y ∈ (L.chart i).source → a (L.chart i y) = t) := by
  classical
  by_cases hy : y ∈ (L.chart i).source
  · by_cases hx : x ∈ (L.chart i).source
    · have hne : L.chart i y ≠ L.chart i x := fun h => hxy ((L.chart i).injOn hy hx h).symm
      obtain ⟨k, hk⟩ : ∃ k, L.chart i y k ≠ L.chart i x k := by
        by_contra! h
        exact hne (funext h)
      let den := L.chart i y k - L.chart i x k
      have hd : den ≠ 0 := sub_ne_zero.mpr hk
      refine ⟨fun z => (z k - L.chart i x k) * (t / den), ?_, ?_, ?_⟩
      · have hproj : AnalyticOnNhd ℂ (fun z : Coordinates n => z k) (L.chart i).target :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).analyticOnNhd _
        exact (hproj.sub analyticOnNhd_const).mul analyticOnNhd_const
      · intro _
        simp
      · intro _
        change den * (t / den) = t
        field_simp
    · exact ⟨fun _ => t, analyticOnNhd_const, fun h => (hx h).elim, fun _ => rfl⟩
  · exact ⟨fun _ => 0, analyticOnNhd_const, fun _ => rfl, fun h => (hy h).elim⟩

/-- The Jacobian determinant and the m-th power of the bundle transition define
a normalized holomorphic cocycle. This part is independent of positivity. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓘(ℂ, Coordinates n)) ω M] (L : HolomorphicLineBundle n M) (m : ℕ),
    let g := adjointTransition L m
    (∀ i j, AnalyticOnNhd ℂ (L.chart j ∘ (L.chart i).symm)
      ((L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart j).source)) ∧
    (∀ i j, AnalyticOnNhd ℂ (g i j ∘ (L.chart i).symm)
      ((L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart j).source)) ∧
    (∀ i p, p ∈ (L.chart i).source → g i i p = 1) ∧
    (∀ i j k p, p ∈ (L.chart i).source → p ∈ (L.chart j).source →
      p ∈ (L.chart k).source → g j k p * g i j p = g i k p)

/-- Čech vanishing for the adjoint bundle twisted by the ideal of the two points.
On an overlap, coordinates are from chart i and the scalar is in frame j. A primitive
must vanish at both marked points in every chart containing them. -/
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L → ∀ m, n + 2 ≤ m →
    ∀ x y : M, x ≠ y →
    let g := adjointTransition L m
    ∀ d : M → M → Coordinates n → ℂ,
      (∀ i j, AnalyticOnNhd ℂ (d i j)
      ((L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart j).source)) →
      (∀ i j k p, p ∈ (L.chart i).source → p ∈ (L.chart j).source → p ∈ (L.chart k).source →
        d i k (L.chart i p) = d j k (L.chart j p) + g j k p * d i j (L.chart i p)) →
      (∀ i j p, p = x ∨ p = y → p ∈ (L.chart i).source → p ∈ (L.chart j).source →
        d i j (L.chart i p) = 0) →
      ∃ b : M → Coordinates n → ℂ,
        (∀ i, AnalyticOnNhd ℂ (b i) (L.chart i).target) ∧
        (∀ i p, p = x ∨ p = y → p ∈ (L.chart i).source → b i (L.chart i p) = 0) ∧
        ∀ i j p, p ∈ (L.chart i).source → p ∈ (L.chart j).source →
          d i j (L.chart i p) = b j (L.chart j p) - g i j p * b i (L.chart i p)

/-- Lift values 0 and 1 in the two distinguished frames to a global section.
Subtracting a pointed primitive from the local interpolants leaves their values intact. -/
theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R1.H2 := by
  intro frames vanish n hn M _ _ _ _ _ L hL m hm x y hxy c
  classical
  let g := adjointTransition L m
  obtain ⟨hchart, hg, hdiag, hcomp⟩ := frames n M L m
  choose a ha hax hay using fun i => local_interpolant L i x y hxy (g y i y)
  let d (i j : M) (z : Coordinates n) :=
    a j (L.chart j ((L.chart i).symm z)) - g i j ((L.chart i).symm z) * a i z
  have eval_d (i j p : M) (hi : p ∈ (L.chart i).source) :
      d i j (L.chart i p) = a j (L.chart j p) - g i j p * a i (L.chart i p) := by
    simp only [d, (L.chart i).left_inv hi]
  have hd (i j : M) : AnalyticOnNhd ℂ (d i j)
      ((L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart j).source) := by
    have maps : Set.MapsTo (L.chart j ∘ (L.chart i).symm)
      ((L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart j).source) (L.chart j).target :=
      fun _ hz => (L.chart j).map_source hz.2
    exact ((ha j).comp (hchart i j) maps).sub
      ((hg i j).mul ((ha i).mono fun _ hz => hz.1))
  have cocycle (i j k p : M) (hi : p ∈ (L.chart i).source) (hj : p ∈ (L.chart j).source)
      (hk : p ∈ (L.chart k).source) :
      d i k (L.chart i p) = d j k (L.chart j p) + g j k p * d i j (L.chart i p) := by
    have hc : g j k p * g i j p = g i k p := hcomp i j k p hi hj hk
    rw [eval_d i k p hi, eval_d j k p hj, eval_d i j p hi, ← hc]
    ring
  have marked (i j p : M) (hp : p = x ∨ p = y) (hi : p ∈ (L.chart i).source)
      (hj : p ∈ (L.chart j).source) : d i j (L.chart i p) = 0 := by
    rw [eval_d i j p hi]
    rcases hp with hp | hp <;> subst p
    · simp [hax i hi, hax j hj]
    · have hc : g i j y * g y i y = g y j y := hcomp y i j y (L.mem_source y) hi hj
      rw [hay i hi, hay j hj, hc, sub_self]
  obtain ⟨b, hb, hbmark, hdiff⟩ :=
    vanish n hn M L hL m hm x y hxy d hd cocycle marked
  let s : GlobalSection L g := ⟨fun i z => a i z - b i z, fun i => (ha i).sub (hb i), by
    intro i j p hi hj
    have h := hdiff i j p hi hj
    rw [eval_d i j p hi] at h
    dsimp only
    linear_combination h⟩
  have hx : s.val x (L.chart x x) = 0 := by
    simp [s, hax x (L.mem_source x), hbmark x x (Or.inl rfl) (L.mem_source x)]
  have hy : s.val y (L.chart y y) = 1 := by
    simp [s, g, hay y (L.mem_source y), hbmark y y (Or.inr rfl) (L.mem_source y),
      hdiag y y (L.mem_source y)]
  exact ⟨s, by simp [hx, hy]⟩

end OMA.R_wp_fujita_conjecture_R1_H2_R1
