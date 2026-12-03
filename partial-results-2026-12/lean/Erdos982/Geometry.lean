import Mathlib
import Erdos982.Counting

/-!
# Erdős problem 982: the two geometric inputs of the counting reduction

* `collinear_of_dist_eq`: in the plane, three points equidistant from `x ≠ y` are collinear
  (they lie on the perpendicular bisector of `xy`).
* `IsConvexPolygon.not_collinear`: three distinct vertices of a convex polygon are not collinear.
* `card_apexSet_le_two`: in a convex polygon every pair of vertices has at most two apexes.
* `card_le_two_of_two_centres`: two circles with different centres share at most two points
  (so distance classes of different centres share at most two vertices).
* `exists_vertex_convex`: **in every convex `n`-gon some vertex sees `K` distinct distances with
  `3 n (n-1) ≤ 2 B₂ + 6 n K`**, i.e. `K ≥ (n-1)/2 - B₂/(3n)`.

`IsCcwConvexPolygon` and `IsConvexPolygon` are copied verbatim from
`FormalConjecturesForMathlib/Geometry/2d.lean` (google-deepmind/formal-conjectures, Apache 2.0),
so the results apply to the statement of `Erdos982.erdos_982` there.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- **Pencil Lemma 1(a).** If the pair `x`, `y` has the two apexes `a`, `b`, then every point `O`
on the line `ab` (the mirror line of the pair) is equidistant from `x` and `y`. So all the pairs
mirrored in lines through `O` lie in distance classes of `O`. Holds in any dimension. -/
theorem dist_eq_of_mem_axis {x y a b O : P} (ha : dist a x = dist a y) (hb : dist b x = dist b y)
    (hO : O ∈ line[ℝ, a, b]) : dist O x = dist O y := by
  have ha' : a ∈ AffineSubspace.perpBisector x y :=
    AffineSubspace.mem_perpBisector_iff_dist_eq.2 ha
  have hb' : b ∈ AffineSubspace.perpBisector x y :=
    AffineSubspace.mem_perpBisector_iff_dist_eq.2 hb
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.1
    (affineSpan_pair_le_of_mem_of_mem ha' hb' hO)

section Plane

variable [Fact (Module.finrank ℝ V = 2)]

omit [MetricSpace P] [NormedAddTorsor V P] in
theorem finiteDimensional_of_fact : FiniteDimensional ℝ V :=
  FiniteDimensional.of_fact_finrank_eq_two

/-- In the plane, three points equidistant from two distinct points `x`, `y` are collinear. -/
theorem collinear_of_dist_eq {x y a b c : P} (hxy : x ≠ y)
    (ha : dist a x = dist a y) (hb : dist b x = dist b y) (hc : dist c x = dist c y) :
    Collinear ℝ ({a, b, c} : Set P) := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_fact
  have hmem : ∀ z : P, dist z x = dist z y → z ∈ AffineSubspace.perpBisector x y :=
    fun z hz => AffineSubspace.mem_perpBisector_iff_dist_eq.2 hz
  have hsub : ({a, b, c} : Set P) ⊆ (AffineSubspace.perpBisector x y : Set P) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hmem _ ha
    · exact hmem _ hb
    · exact hmem _ hc
  have hdir : Module.finrank ℝ (AffineSubspace.perpBisector x y).direction = 1 := by
    rw [AffineSubspace.direction_perpBisector]
    have : Fact (Module.finrank ℝ V = 1 + 1) := ⟨(Fact.out : Module.finrank ℝ V = 2)⟩
    exact Submodule.finrank_orthogonal_span_singleton (vsub_ne_zero.2 hxy.symm)
  have hle : vectorSpan ℝ ({a, b, c} : Set P) ≤ (AffineSubspace.perpBisector x y).direction :=
    vectorSpan_mono ℝ hsub
  have h1 : Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set P)) ≤ 1 := by
    rw [← hdir]
    exact Submodule.finrank_mono hle
  exact collinear_iff_finrank_le_one.2 h1

include V in
/-- Two circles with different centres share at most two points. -/
theorem card_le_two_of_two_centres {c₁ c₂ : P} (hc : c₁ ≠ c₂) {r₁ r₂ : ℝ} (S : Finset P)
    (h₁ : ∀ q ∈ S, dist q c₁ = r₁) (h₂ : ∀ q ∈ S, dist q c₂ = r₂) : #S ≤ 2 := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_fact
  by_contra hcon
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (Fact.out : Module.finrank ℝ V = 2) hc hab (h₁ a ha) (h₁ b hb) (h₁ c hc')
    (h₂ a ha) (h₂ b hb) (h₂ c hc') with h | h
  · exact hac h.symm
  · exact hbc h.symm

end Plane

section Polygon

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

/-- Copy of `EuclideanGeometry.IsCcwConvexPolygon` from formal-conjectures. -/
def IsCcwConvexPolygon (p : Fin n → P) : Prop :=
  ∀ ⦃i j k⦄, i < j → j < k → (∡ (p i) (p j) (p k)).sign = 1

/-- Copy of `EuclideanGeometry.IsConvexPolygon` from formal-conjectures. -/
def IsConvexPolygon (p : Fin n → P) : Prop :=
  IsCcwConvexPolygon p ∨ IsCcwConvexPolygon fun i => p (-i)

theorem IsCcwConvexPolygon.not_collinear (hp : IsCcwConvexPolygon p) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) : ¬ Collinear ℝ ({p i, p j, p k} : Set P) := by
  intro hc
  have h := hp hij hjk
  have h0 : (∡ (p i) (p j) (p k)).sign = 0 := by
    rw [Real.Angle.sign_eq_zero_iff]
    exact EuclideanGeometry.oangle_eq_zero_or_eq_pi_iff_collinear.2 hc
  rw [h0] at h
  exact absurd h (by decide)

theorem IsCcwConvexPolygon.not_collinear_of_ne (hp : IsCcwConvexPolygon p) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : ¬ Collinear ℝ ({p a, p b, p c} : Set P) := by
  have key : ∀ {i j k : Fin n}, i < j → j < k → ∀ s : Set P, s = {p i, p j, p k} →
      ¬ Collinear ℝ s := by
    intro i j k hij hjk s hs
    rw [hs]
    exact hp.not_collinear hij hjk
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact key h1 h2 _ rfl
  · exact absurd (h1.trans h2) (lt_asymm h3)
  · exact key h3 h2 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact key h3 h1 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact key h1 h3 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact key h2 h3 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact absurd (h2.trans h1) (lt_asymm h3)
  · exact key h2 h1 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- Three distinct vertices of a convex polygon are never collinear. -/
theorem IsConvexPolygon.not_collinear (hp : IsConvexPolygon p) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : ¬ Collinear ℝ ({p a, p b, p c} : Set P) := by
  rcases hp with hp | hp
  · exact hp.not_collinear_of_ne hab hbc hac
  · have h := hp.not_collinear_of_ne (a := -a) (b := -b) (c := -c)
      (neg_injective.ne hab) (neg_injective.ne hbc) (neg_injective.ne hac)
    simpa only [neg_neg] using h

/-- In a convex polygon, every pair of vertices has at most two apexes. -/
theorem card_apexSet_le_two (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    {j k : Fin n} (hjk : j ≠ k) : #(apexSet p j k) ≤ 2 := by
  by_contra hcon
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
  have ha' := (Finset.mem_filter.1 ha).2.2.2
  have hb' := (Finset.mem_filter.1 hb).2.2.2
  have hc' := (Finset.mem_filter.1 hc).2.2.2
  exact hp.not_collinear hab hbc hac (collinear_of_dist_eq (hinj.ne hjk) ha' hb' hc')

/-- **Reduction for convex polygons.** Some vertex of a convex `n`-gon sees `K` distinct distances
with `3 n (n-1) ≤ 2 B₂ + 6 n K`, where `B₂ = #(twoApexPairs p) / 2` is the number of pairs of
vertices with exactly two apexes. Equivalently `K ≥ (n-1)/2 - B₂/(3n)`. -/
theorem exists_vertex_convex (hn : 0 < n) (hp : IsConvexPolygon p) (hinj : Function.Injective p) :
    ∃ i, 3 * n * (n - 1) ≤ #(twoApexPairs p) +
      6 * n * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard :=
  exists_vertex_of_two_apex' hn p fun _ _ hjk => card_apexSet_le_two hp hinj hjk

end Polygon

end Erdos982
