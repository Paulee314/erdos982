import Mathlib
import Erdos982.Geometry

/-!
# Erdős problem 982: the pencil at a point that is not a vertex (Lemma 2)

For a pair of vertices `x`, `y` with two apexes `a ≠ b`, the mirror line (axis) is the line `ab`.
In the plane it is the perpendicular bisector of `xy`, so the axis passes through a point `O`
exactly when `O` is equidistant from `x` and `y` (`dist_eq_of_mem_axis`, `mem_axis_of_dist_eq`).
The pencil at `O` is therefore defined by equidistance:

* `pencilPartners p O j`: the `k ≠ j` such that `{j, k}` has exactly two apexes and
  `dist O (p j) = dist O (p k)`;
* `pencilPairs p O`: the ordered pairs `(j, k)` of that kind; its cardinality is `2 L(O)`.

Results, for `O` not a vertex and `p` injective (convexity is not needed):

* `two_mul_card_pencilPartners_le`: every vertex has at most `n/2` partners;
* `card_pencilPartners_lt_classAt`: and fewer partners than the size of its distance class at `O`;
* `two_mul_card_pencilPairs_le`: `L(O) ≤ n²/4`;
* `two_mul_card_pencilPairs_le_sum_min`: `2 L(O) ≤ ∑ over vertices j of min (n/2) (a(j) - 1)`,
  which is Lemma 2 of the project note (`a(j)` = size of the class of `j`).
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Fact (Module.finrank ℝ V = 2)]

/-- Converse of `dist_eq_of_mem_axis` in the plane: a point equidistant from `x ≠ y` lies on the
line through two distinct apexes `a`, `b` of the pair. -/
theorem mem_axis_of_dist_eq {x y a b O : P} (hxy : x ≠ y) (hab : a ≠ b)
    (ha : dist a x = dist a y) (hb : dist b x = dist b y) (hO : dist O x = dist O y) :
    O ∈ line[ℝ, a, b] :=
  (collinear_of_dist_eq hxy ha hb hO).mem_affineSpan_of_mem_of_ne
    (by simp) (by simp) (by simp) hab

include V in
/-- Two circles with different centres `c₁ ≠ c₂` through two distinct points `q₁ ≠ q₂`:
any further common point is `q₁` or `q₂`. -/
theorem eq_or_eq_of_dist_eq {c₁ c₂ q₁ q₂ q : P} (hc : c₁ ≠ c₂) (hq : q₁ ≠ q₂)
    (h1 : dist c₁ q₂ = dist c₁ q₁) (h1' : dist c₁ q = dist c₁ q₁)
    (h2 : dist c₂ q₂ = dist c₂ q₁) (h2' : dist c₂ q = dist c₂ q₁) : q = q₁ ∨ q = q₂ := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_fact
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (Fact.out : Module.finrank ℝ V = 2) hc hq (r₁ := dist c₁ q₁) (r₂ := dist c₂ q₁)
    (dist_comm q₁ c₁) ((dist_comm q₂ c₁).trans h1) ((dist_comm q c₁).trans h1')
    (dist_comm q₁ c₂) ((dist_comm q₂ c₂).trans h2) ((dist_comm q c₂).trans h2')

/-- Partners of `j` in the pencil at `O`. -/
noncomputable def pencilPartners (p : Fin n → P) (O : P) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun k => k ≠ j ∧ #(apexSet p j k) = 2 ∧ dist O (p j) = dist O (p k)

/-- Ordered pairs with exactly two apexes whose mirror line passes through `O`.
Its cardinality is `2 L(O)`. -/
noncomputable def pencilPairs (p : Fin n → P) (O : P) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n)).offDiag.filter
    fun x => #(apexSet p x.1 x.2) = 2 ∧ dist O (p x.1) = dist O (p x.2)

/-- The distance class of `p j` seen from `O`. -/
noncomputable def classAt (p : Fin n → P) (O : P) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun k => dist O (p j) = dist O (p k)

include V in
/-- For two different partners `k ≠ k'` of `j` in the pencil at a point `O` that is not a vertex,
the two pairs have no apex in common. -/
theorem disjoint_apexSet_of_pencil {p : Fin n → P} (hinj : Function.Injective p) {O : P}
    (hO : ∀ i, p i ≠ O) {j k k' : Fin n} (hk : k ≠ j) (hk' : k' ≠ j) (hkk' : k ≠ k')
    (hOk : dist O (p j) = dist O (p k)) (hOk' : dist O (p j) = dist O (p k')) :
    Disjoint (apexSet p j k) (apexSet p j k') := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  have h1 := (Finset.mem_filter.1 ha).2.2.2
  have h2 := (Finset.mem_filter.1 ha').2.2.2
  rcases eq_or_eq_of_dist_eq (hO a) (hinj.ne hk.symm) h1.symm h2.symm hOk.symm hOk'.symm
    with h | h
  · exact hk' (hinj h)
  · exact hkk' (hinj h).symm

include V in
/-- **Lemma 2, degree form.** If `O` is not a vertex, every vertex has at most `n/2` partners in
the pencil at `O`. -/
theorem two_mul_card_pencilPartners_le {p : Fin n → P} (hinj : Function.Injective p) {O : P}
    (hO : ∀ i, p i ≠ O) (j : Fin n) : 2 * #(pencilPartners p O j) ≤ n := by
  have hdisj : ∀ k ∈ pencilPartners p O j, ∀ k' ∈ pencilPartners p O j, k ≠ k' →
      Disjoint (apexSet p j k) (apexSet p j k') := by
    intro k hk k' hk' hne
    have hk := (Finset.mem_filter.1 hk).2
    have hk' := (Finset.mem_filter.1 hk').2
    exact disjoint_apexSet_of_pencil hinj hO hk.1 hk'.1 hne hk.2.2 hk'.2.2
  have hcard : #((pencilPartners p O j).biUnion fun k => apexSet p j k) =
      ∑ k ∈ pencilPartners p O j, #(apexSet p j k) := Finset.card_biUnion hdisj
  have hle : #((pencilPartners p O j).biUnion fun k => apexSet p j k) ≤ n := by
    simpa using Finset.card_le_univ ((pencilPartners p O j).biUnion fun k => apexSet p j k)
  have hsum : ∑ k ∈ pencilPartners p O j, #(apexSet p j k) = ∑ _k ∈ pencilPartners p O j, 2 :=
    Finset.sum_congr rfl fun k hk => (Finset.mem_filter.1 hk).2.2.1
  rw [Finset.sum_const, smul_eq_mul] at hsum
  rw [hsum] at hcard
  omega

/-- A vertex has fewer partners at `O` than the size of its distance class at `O`. -/
theorem card_pencilPartners_lt_classAt (p : Fin n → P) (O : P) (j : Fin n) :
    #(pencilPartners p O j) + 1 ≤ #(classAt p O j) := by
  have hsub : insert j (pencilPartners p O j) ⊆ classAt p O j := by
    intro k hk
    rcases Finset.mem_insert.1 hk with h | h
    · rw [h]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.2.2⟩
  have hj : j ∉ pencilPartners p O j := fun h => (Finset.mem_filter.1 h).2.1 rfl
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hj] at h
  exact h

/-- The load of the pencil is the sum of the numbers of partners. -/
theorem card_pencilPairs_eq_sum (p : Fin n → P) (O : P) :
    #(pencilPairs p O) = ∑ j, #(pencilPartners p O j) := by
  have h1 : pencilPairs p O = (univ ×ˢ univ : Finset (Fin n × Fin n)).filter
      fun x => x.2 ≠ x.1 ∧ #(apexSet p x.1 x.2) = 2 ∧ dist O (p x.1) = dist O (p x.2) := by
    ext x
    rw [pencilPairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨fun e => hne e.symm, h⟩
    · rintro ⟨hne, h⟩
      exact ⟨fun e => hne e.symm, h⟩
  rw [h1, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pencilPartners, Finset.card_filter]

include V in
/-- **Single pencil, centre not a vertex: `L(O) ≤ n²/4`** (`#(pencilPairs p O) = 2 L(O)`). -/
theorem two_mul_card_pencilPairs_le {p : Fin n → P} (hinj : Function.Injective p) {O : P}
    (hO : ∀ i, p i ≠ O) : 2 * #(pencilPairs p O) ≤ n * n := by
  rw [card_pencilPairs_eq_sum, Finset.mul_sum]
  calc ∑ j, 2 * #(pencilPartners p O j) ≤ ∑ _j : Fin n, n :=
        Finset.sum_le_sum fun j _ => two_mul_card_pencilPartners_le hinj hO j
    _ = n * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

include V in
/-- **Lemma 2.** For `O` not a vertex, `4 L(O) ≤ ∑_j min n (2 (a(j) - 1))`, where `a(j)` is the
size of the distance class of `p j` at `O`. Grouping the vertices by class this reads
`2 L(O) ≤ ∑_classes a * min (n/2) (a - 1)`. -/
theorem two_mul_card_pencilPairs_le_sum_min {p : Fin n → P} (hinj : Function.Injective p) {O : P}
    (hO : ∀ i, p i ≠ O) :
    2 * #(pencilPairs p O) ≤ ∑ j, min n (2 * (#(classAt p O j) - 1)) := by
  rw [card_pencilPairs_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_min (two_mul_card_pencilPartners_le hinj hO j) ?_
  have h := card_pencilPartners_lt_classAt p O j
  omega

end Erdos982
