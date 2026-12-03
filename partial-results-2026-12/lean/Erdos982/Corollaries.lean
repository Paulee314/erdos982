import Mathlib
import Erdos982.Geometry

/-!
# Erdős problem 982: what the reduction gives

* `exists_vertex_third` (unconditional): some vertex of a convex `n`-gon sees at least `(n-1)/3`
  distinct distances. This is the classical bound; it is here as a sanity check of the pipeline.
* `exists_vertex_of_B2_le` (conditional): if the number `B₂` of pairs with two apexes satisfies
  `B₂ ≤ n (n-2) / 4`, some vertex sees at least `(5n-4)/12` distinct distances.
  The hypothesis is the project's conjecture `B₂ ≤ n(n-2)/4`; it is NOT proved.
-/

open Finset EuclideanGeometry

namespace Erdos982

/-- There are at most `n (n-1)` ordered pairs with two apexes (there are only that many pairs). -/
theorem card_twoApexPairs_le {X : Type*} [Dist X] {n : ℕ} (p : Fin n → X) :
    #(twoApexPairs p) ≤ n * (n - 1) := by
  have h := Finset.card_filter_le ((univ : Finset (Fin n)).offDiag)
    fun x => #(apexSet p x.1 x.2) = 2
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at h
  exact h

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

/-- **Unconditional.** Some vertex of a convex `n`-gon sees at least `(n-1)/3` distinct distances. -/
theorem exists_vertex_third (hn : 0 < n) (hp : IsConvexPolygon p) (hinj : Function.Injective p) :
    ∃ i, n - 1 ≤ 3 * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard := by
  obtain ⟨i, hi⟩ := exists_vertex_convex hn hp hinj
  refine ⟨i, ?_⟩
  generalize {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard = K at hi ⊢
  have hB := card_twoApexPairs_le p
  have e1 : 3 * n * (n - 1) = n * (n - 1) + n * (2 * (n - 1)) := by ring
  have e2 : n * (6 * K) = 6 * n * K := by ring
  have h1 : n * (2 * (n - 1)) ≤ n * (6 * K) := by omega
  have h2 := Nat.le_of_mul_le_mul_left h1 hn
  omega

/-- **Conditional on the conjecture `B₂ ≤ n (n-2) / 4`.** Then some vertex of a convex `n`-gon
sees at least `(5n-4)/12` distinct distances. (`#(twoApexPairs p) = 2 B₂`.) -/
theorem exists_vertex_of_B2_le (hn : 2 ≤ n) (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    (hB : 2 * #(twoApexPairs p) ≤ n * (n - 2)) :
    ∃ i, 5 * n ≤ 12 * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard + 4 := by
  obtain ⟨i, hi⟩ := exists_vertex_convex (by omega) hp hinj
  refine ⟨i, ?_⟩
  generalize {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard = K at hi ⊢
  have e1 : n * (6 * (n - 1)) = 2 * (3 * n * (n - 1)) := by ring
  have e2 : n * ((n - 2) + 12 * K) = n * (n - 2) + 2 * (6 * n * K) := by ring
  have h1 : n * (6 * (n - 1)) ≤ n * ((n - 2) + 12 * K) := by omega
  have h2 := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < n)
  omega

end Erdos982
