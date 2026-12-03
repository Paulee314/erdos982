import Mathlib
import Erdos982.PencilGeom
import Erdos982.PencilClasses
import Erdos982.LemmaThreeGeom

/-!
# Erdős problem 982: the per-line count of Lemma 3 (centre at a vertex)

Fix a vertex `c`, another vertex `q` and a distance `d`. `lineSet p c q d` is the set of ordered
pencil pairs `(x, y)` at `c` in the distance class `d` of `c` that have `q` as an apex, i.e. the
pairs mirrored across the line `cq`. `side p c q d s` is the part of that class on side `s`
(`s = 1` or `s = -1`) of the line `cq`, measured by the sign of `∡ q c x`.

* `card_lineSet_le`: for a convex polygon and `s ≠ 0`, `#(lineSet p c q d) ≤ 2 * #(side p c q d s)`:
  the (unordered) pairs mirrored across `cq` number at most the smaller side of the class.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]

theorem mem_apexSet_comm (p : Fin n → P) {j k i : Fin n} :
    i ∈ apexSet p j k ↔ i ∈ apexSet p k j := by
  simp only [apexSet, mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, h3.symm⟩

theorem apexSet_comm (p : Fin n → P) (j k : Fin n) : apexSet p j k = apexSet p k j := by
  ext i; exact mem_apexSet_comm p

/-- Ordered pencil pairs at the vertex `c`, in the class `d` of `c`, with `q` as an apex. -/
noncomputable def lineSet (p : Fin n → P) (c q : Fin n) (d : ℝ) : Finset (Fin n × Fin n) :=
  (pencilPairs p (p c)).filter fun x => dist (p c) (p x.1) = d ∧ q ∈ apexSet p x.1 x.2

/-- The vertices of the class `d` of `c` on side `s` of the line `cq`. -/
noncomputable def side (p : Fin n → P) (c q : Fin n) (d : ℝ) (s : SignType) : Finset (Fin n) :=
  (cls p (p c) d).filter fun k => (∡ (p q) (p c) (p k)).sign = s

theorem lineSet_facts {p : Fin n → P} {c q : Fin n} {d : ℝ} {x : Fin n × Fin n}
    (hx : x ∈ lineSet p c q d) :
    x.1 ≠ x.2 ∧ dist (p c) (p x.1) = d ∧ dist (p c) (p x.1) = dist (p c) (p x.2) ∧ x.1 ≠ q ∧
      x.2 ≠ q ∧ dist (p q) (p x.1) = dist (p q) (p x.2) ∧ #(apexSet p x.1 x.2) = 2 := by
  have h := Finset.mem_filter.1 hx
  have hp' := Finset.mem_filter.1 h.1
  have hoff := Finset.mem_offDiag.1 hp'.1
  have ha := Finset.mem_filter.1 h.2.2
  exact ⟨hoff.2.2, h.2.1, hp'.2.2, ha.2.1, ha.2.2.1, ha.2.2.2, hp'.2.1⟩

theorem swap_mem_lineSet {p : Fin n → P} {c q : Fin n} {d : ℝ} {x : Fin n × Fin n}
    (hx : x ∈ lineSet p c q d) : x.swap ∈ lineSet p c q d := by
  have h := Finset.mem_filter.1 hx
  have hp' := Finset.mem_filter.1 h.1
  have hoff := Finset.mem_offDiag.1 hp'.1
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
    ⟨mem_univ _, mem_univ _, hoff.2.2.symm⟩, ?_, hp'.2.2.symm⟩, hp'.2.2.symm.trans h.2.1, ?_⟩
  · show #(apexSet p x.2 x.1) = 2
    rw [apexSet_comm]; exact hp'.2.1
  · exact (mem_apexSet_comm p).1 h.2.2

theorem sign_ne_zero_of_mem_lineSet {p : Fin n → P} (hp : IsConvexPolygon p)
    (hinj : Function.Injective p) {c q : Fin n} (hcq : c ≠ q) {d : ℝ} {x : Fin n × Fin n}
    (hx : x ∈ lineSet p c q d) : (∡ (p q) (p c) (p x.1)).sign ≠ 0 := by
  obtain ⟨hne, -, hdist, hq1, -, -, -⟩ := lineSet_facts hx
  have hc1 : x.1 ≠ c := by
    intro h
    apply hne
    apply hinj
    rw [h] at hdist ⊢
    rw [dist_self] at hdist
    exact dist_eq_zero.1 hdist.symm
  intro h0
  rw [oangle_sign_eq_zero_iff_collinear] at h0
  exact hp.not_collinear hcq.symm hc1.symm hq1.symm h0

theorem sign_swap_of_mem_lineSet {p : Fin n → P} (hinj : Function.Injective p) {c q : Fin n}
    {d : ℝ} {x : Fin n × Fin n} (hx : x ∈ lineSet p c q d) :
    (∡ (p q) (p c) (p x.2)).sign = -(∡ (p q) (p c) (p x.1)).sign := by
  obtain ⟨hne, -, hdist, -, -, hq, -⟩ := lineSet_facts hx
  exact oangle_sign_eq_neg_of_dist_eq hdist hq (hinj.ne hne)

/-- **Per-line count.** The ordered pairs mirrored across the line `cq` number at most twice the
class on either side of that line. -/
theorem card_lineSet_le {p : Fin n → P} (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    {c q : Fin n} (hcq : c ≠ q) (d : ℝ) {s : SignType} (hs : s ≠ 0) :
    #(lineSet p c q d) ≤ 2 * #(side p c q d s) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := lineSet p c q d)
    (fun x => (∡ (p q) (p c) (p x.1)).sign = s)
  -- pairs whose first point is on side `s` map injectively to that side
  have h1 : #((lineSet p c q d).filter fun x => (∡ (p q) (p c) (p x.1)).sign = s)
      ≤ #(side p c q d s) := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨-, hd, -⟩ := lineSet_facts hx'.1
      apply Finset.mem_coe.2
      simp only [side, cls, mem_filter, mem_univ, true_and]
      exact ⟨hd, hx'.2⟩
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
      have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
      obtain ⟨hne, -, hxd, -, -, hxq, -⟩ := lineSet_facts hx'
      obtain ⟨hne', -, hyd, -, -, hyq, -⟩ := lineSet_facts hy'
      have hxy1 : x.1 = y.1 := hxy
      rw [← hxy1] at hyd hyq hne'
      have hcq' : p c ≠ p q := hinj.ne hcq
      rcases eq_or_eq_of_dist_eq hcq' (hinj.ne hne) hxd.symm hyd.symm hxq.symm hyq.symm with h | h
      · exact absurd (hinj h).symm hne'
      · exact Prod.ext hxy1 (hinj h).symm
  -- pairs whose first point is not on side `s`: swapping puts them on side `s`
  have h2 : #((lineSet p c q d).filter fun x => ¬(∡ (p q) (p c) (p x.1)).sign = s)
      ≤ #((lineSet p c q d).filter fun x => (∡ (p q) (p c) (p x.1)).sign = s) := by
    apply Finset.card_le_card_of_injOn Prod.swap
    · intro x hx
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      apply Finset.mem_coe.2
      refine Finset.mem_filter.2 ⟨swap_mem_lineSet hx'.1, ?_⟩
      show (∡ (p q) (p c) (p x.2)).sign = s
      rw [sign_swap_of_mem_lineSet hinj hx'.1]
      have h0 := sign_ne_zero_of_mem_lineSet hp hinj hcq hx'.1
      have hns := hx'.2
      revert h0 hns
      generalize (∡ (p q) (p c) (p x.1)).sign = t
      cases s <;> cases t <;> simp_all
    · intro x _ y _ h
      exact Prod.swap_injective h
  omega

end Erdos982
