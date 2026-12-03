import Mathlib
import Erdos982.HubExclusion
import Erdos982.CapturedOff
import Erdos982.Ledger
import Erdos982.Stability
import Erdos982.Corollaries
import Erdos982.Pencil
import Erdos982.PencilGeom
import Erdos982.RichCircles
import Erdos982.PencilClasses
import Erdos982.TheoremB
import Erdos982.LemmaThreeCount
import Erdos982.LemmaThreeGeom
import Erdos982.LemmaThreeLine
import Erdos982.LemmaThree
import Erdos982.TheoremBVertex
import Erdos982.TheoremBMixed
import Erdos982.BigKites
import Erdos982.RotationRigid
import Erdos982.NonVacuity
import Erdos982.LemmaA
import Erdos982.RichCount
import Erdos982.LemmaM
import Erdos982.LemmaD
import Erdos982.OppositeSides
import Erdos982.HeavyAxis
import Erdos982.Captured

/-!
# Checks

1. The results apply verbatim to the setting of `Erdos982.erdos_982` in formal-conjectures
   (`ℝ² = EuclideanSpace ℝ (Fin 2)`, same instances, same shape of conclusion).
2. `#print axioms`: only the three standard axioms may appear (no `sorryAx`).
-/

open EuclideanGeometry

/-- Same instance as `Module.orientedEuclideanSpaceFinTwo` in formal-conjectures. -/
noncomputable instance Module.orientedEuclideanSpaceFinTwo' :
    Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- Same instance as `fact_finrank_euclideanSpace_fin_two` in formal-conjectures. -/
instance fact_finrank_euclideanSpace_fin_two' :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Unconditional: `(n-1)/3` distances, in the exact setting of the 982 statement. -/
example (n : ℕ) (hn : 3 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hp : Function.Injective p)
    (hp' : Erdos982.IsConvexPolygon p) :
    ∃ i : Fin n, n - 1 ≤ 3 * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard :=
  Erdos982.exists_vertex_third (by omega) hp' hp

/-- Conditional on `B₂ ≤ n(n-2)/4`: `(5n-4)/12` distances, in the exact setting of the statement. -/
example (n : ℕ) (hn : 3 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hp : Function.Injective p)
    (hp' : Erdos982.IsConvexPolygon p)
    (hB : 2 * (Erdos982.twoApexPairs p).card ≤ n * (n - 2)) :
    ∃ i : Fin n, 5 * n ≤ 12 * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard + 4 :=
  Erdos982.exists_vertex_of_B2_le (by omega) hp' hp hB

/-- Conjecture T implies problem 982, with the conclusion exactly as in the 982 statement. -/
example (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (hT : ∃ i, (Erdos982.apexPairs p i).card ≤ 2 * ((n - 1) / 2)) :
    ∃ i : Fin n, {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard ≥ n / 2 := by
  obtain ⟨i, hi⟩ := hT
  exact ⟨i, Erdos982.ncard_ge_of_apexPairs_le p i hi⟩

/-- Lemma 2 consequence in ℝ²: a pencil whose centre is not a vertex has load at most `n²/4`. -/
example (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hp : Function.Injective p)
    (O : EuclideanSpace ℝ (Fin 2)) (hO : ∀ i, p i ≠ O) :
    2 * (Erdos982.pencilPairs p O).card ≤ n * n :=
  Erdos982.two_mul_card_pencilPairs_le hp hO

#print axioms Erdos982.theoremB_nonvertex
#print axioms Erdos982.exists_top_two
#print axioms Erdos982.pencil_le_top_two
#print axioms Erdos982.sum_classAt_regroup
#print axioms Erdos982.bonferroni
#print axioms Erdos982.card_family_le
#print axioms Erdos982.rich_circles
#print axioms Erdos982.centre_mem_axis
#print axioms Erdos982.mem_axis_of_dist_eq
#print axioms Erdos982.two_mul_card_pencilPartners_le
#print axioms Erdos982.two_mul_card_pencilPairs_le
#print axioms Erdos982.two_mul_card_pencilPairs_le_sum_min
#print axioms Erdos982.ncard_ge_of_apexPairs_le
#print axioms Erdos982.dist_eq_of_mem_axis
#print axioms Erdos982.lemma4_nonvertex
#print axioms Erdos982.lemma4_vertex
#print axioms Erdos982.four_card_le
#print axioms Erdos982.exists_vertex
#print axioms Erdos982.exists_vertex_of_two_apex'
#print axioms Erdos982.collinear_of_dist_eq
#print axioms Erdos982.card_le_two_of_two_centres
#print axioms Erdos982.card_apexSet_le_two
#print axioms Erdos982.exists_vertex_convex
#print axioms Erdos982.exists_vertex_third
#print axioms Erdos982.exists_vertex_of_B2_le
#print axioms Erdos982.lemma3_count
#print axioms Erdos982.four_mul_sum_min_range
#print axioms Erdos982.oangle_sign_eq_neg_of_dist_eq
#print axioms Erdos982.areaForm_eq_neg_of_inner_eq
#print axioms Erdos982.card_lineSet_le
#print axioms Erdos982.exists_rank
#print axioms Erdos982.lemma3_class
#print axioms Erdos982.pencil_vertex_le
#print axioms Erdos982.theoremB_vertex
#print axioms Erdos982.theoremB_mixed
#print axioms Erdos982.big_kites
#print axioms Erdos982.card_imgIdx_inter_le
#print axioms Erdos982.rich_rotation_centres
#print axioms Erdos982.NonVacuity.hypotheses_satisfiable
#print axioms Erdos982.translationRigid_of_convex
#print axioms Erdos982.rich_rotation_centres_convex
#print axioms Erdos982.few_rich_circles
#print axioms Erdos982.few_rich_rotation_centres
#print axioms Erdos982.family_incidences_le
#print axioms Erdos982.medium_circles
#print axioms Erdos982.card_quads_le
#print axioms Erdos982.rich_maps_le
#print axioms Erdos982.lemmaD
#print axioms Erdos982.OppSides.apexes_opposite_sides
#print axioms Erdos982.OppSides.apexes_opposite_sides_oangle
#print axioms Erdos982.Heavy.kite_refl
#print axioms Erdos982.Heavy.IsDirect.eq
#print axioms Erdos982.Heavy.pair_count
#print axioms Erdos982.Heavy.card_kites_le_mirror
#print axioms Erdos982.Heavy.fiber_card_le
#print axioms Erdos982.Heavy.heavy_axes
#print axioms Erdos982.family_incidences_sharp
#print axioms Erdos982.circle_kites_vertex
#print axioms Erdos982.circle_kites_nonvertex
#print axioms Erdos982.captured_kites
#print axioms Erdos982.captured_kites_le
#print axioms Erdos982.exists_vertex_off
#print axioms Erdos982.exists_vertex_off'
#print axioms Erdos982.dist_ne_of_mem_twoApexPairsOff
#print axioms Erdos982.circle_kites_off_vertex
#print axioms Erdos982.captured_kites_off
#print axioms Erdos982.captured_kites_off_le
#print axioms Erdos982.card_add_singletons
#print axioms Erdos982.ledger
#print axioms Erdos982.surplus_bound
#print axioms Erdos982.two_mul_card_distSet_ge
#print axioms Erdos982.exists_vertex_surplus
#print axioms Erdos982.key_sq
#print axioms Erdos982.stability_coord
#print axioms Erdos982.no_three_equidistant
#print axioms Erdos982.stability_zone
