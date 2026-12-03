import Mathlib
import Erdos982.Geometry
import Erdos982.PencilGeom

/-!
# Erdős problem 982: few rich circles (17 Nov 2026)

* `bonferroni`: for sets `A i ⊆ U`, `2 ∑ |A i| ≤ 2 |U| + ∑_{i ≠ j} |A i ∩ A j|` (second Bonferroni inequality,
  ordered pairs).
* `card_family_le`: if `m` sets inside `U` each have `≥ s` elements and pairwise meet in `≤ 2` elements, then
  `m s ≤ |U| + m² − m`.  (So with `s = εn` there are at most about `2/ε` of them once `n` is large.)
* `rich_circles`: the same for circles (centre, radius) through vertices of an injective `p : Fin n → P` in the
  plane: two distinct circles share at most two vertices.
* `centre_mem_axis`: if two vertices `x ≠ y` of a kite pair (apexes `a ≠ b`) lie on a common circle, the circle's
  centre lies on the kite's mirror line `ab`.
-/

open Finset EuclideanGeometry

namespace Erdos982

section Comb

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Number of sets of the family containing `x`. -/
def mult (I : Finset ι) (A : ι → Finset α) (x : α) : ℕ := #(I.filter fun i => x ∈ A i)

theorem card_eq_sum_indicator (U B : Finset α) (h : B ⊆ U) :
    #B = ∑ x ∈ U, if x ∈ B then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro hx; exact ⟨h hx, hx⟩
  · rintro ⟨-, hx⟩; exact hx

theorem sum_card_eq_sum_mult (U : Finset α) (I : Finset ι) (A : ι → Finset α) (hA : ∀ i ∈ I, A i ⊆ U) :
    ∑ i ∈ I, #(A i) = ∑ x ∈ U, mult I A x := by
  calc ∑ i ∈ I, #(A i) = ∑ i ∈ I, ∑ x ∈ U, (if x ∈ A i then 1 else 0) :=
        Finset.sum_congr rfl fun i hi => card_eq_sum_indicator U (A i) (hA i hi)
    _ = ∑ x ∈ U, ∑ i ∈ I, (if x ∈ A i then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ U, mult I A x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mult, Finset.card_filter]

theorem sum_inter_eq_sum_mult (U : Finset α) (I : Finset ι) (A : ι → Finset α) (hA : ∀ i ∈ I, A i ⊆ U) :
    ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) = ∑ x ∈ U, (mult I A x * mult I A x - mult I A x) := by
  calc ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2)
      = ∑ p ∈ I.offDiag, ∑ x ∈ U, (if x ∈ A p.1 ∩ A p.2 then 1 else 0) :=
        Finset.sum_congr rfl fun p hp => card_eq_sum_indicator U _
          (fun x hx => hA p.1 (Finset.mem_offDiag.1 hp).1 (Finset.mem_inter.1 hx).1)
    _ = ∑ x ∈ U, ∑ p ∈ I.offDiag, (if x ∈ A p.1 ∩ A p.2 then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ U, (mult I A x * mult I A x - mult I A x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.card_filter, mult, ← Finset.offDiag_card]
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_inter]
        tauto

theorem three_mul_le (r : ℕ) : 3 * r ≤ r * r + 2 := by
  rcases Nat.lt_or_ge r 3 with h | h
  · interval_cases r <;> norm_num
  · nlinarith

/-- **Second Bonferroni inequality** (ordered pairs). -/
theorem bonferroni (U : Finset α) (I : Finset ι) (A : ι → Finset α) (hA : ∀ i ∈ I, A i ⊆ U) :
    2 * ∑ i ∈ I, #(A i) ≤ 2 * #U + ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) := by
  rw [sum_card_eq_sum_mult U I A hA, sum_inter_eq_sum_mult U I A hA, Finset.card_eq_sum_ones U,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have h1 := three_mul_le (mult I A x)
  have h2 := Nat.le_mul_self (mult I A x)
  omega

/-- `m` sets of size `≥ s` in `U`, pairwise meeting in `≤ 2` elements: `m s ≤ |U| + m² − m`. -/
theorem card_family_le (U : Finset α) (I : Finset ι) (A : ι → Finset α) (s : ℕ)
    (hA : ∀ i ∈ I, A i ⊆ U) (hs : ∀ i ∈ I, s ≤ #(A i))
    (h2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(A i ∩ A j) ≤ 2) :
    #I * s ≤ #U + #I * #I - #I := by
  have hb := bonferroni U I A hA
  have h1 : #I * s ≤ ∑ i ∈ I, #(A i) := by
    have := Finset.card_nsmul_le_sum I (fun i => #(A i)) s hs
    simpa [smul_eq_mul] using this
  have h3 : ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) ≤ 2 * (#I * #I - #I) := by
    calc ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) ≤ ∑ _p ∈ I.offDiag, 2 :=
          Finset.sum_le_sum fun p hp => by
            obtain ⟨ha, hb', hc⟩ := Finset.mem_offDiag.1 hp
            exact h2 p.1 ha p.2 hb' hc
      _ = 2 * (#I * #I - #I) := by rw [Finset.sum_const, Finset.offDiag_card, smul_eq_mul, mul_comm]
  have h4 := Nat.le_mul_self #I
  omega

end Comb

section Geom

variable {V P : Type*} {n : ℕ}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable [Fact (Module.finrank ℝ V = 2)]

open Classical in
/-- Vertices of `p` on the circle with centre `c.1` and radius `c.2`. -/
noncomputable def onCircle (p : Fin n → P) (c : P × ℝ) : Finset (Fin n) :=
  univ.filter fun i => dist (p i) c.1 = c.2

include V in
theorem card_onCircle_inter_le (p : Fin n → P) (hinj : Function.Injective p) {c d : P × ℝ} (hcd : c ≠ d) :
    #(onCircle p c ∩ onCircle p d) ≤ 2 := by
  classical
  by_cases h : c.1 = d.1
  · have hr : c.2 ≠ d.2 := fun hr => hcd (Prod.ext h hr)
    have : onCircle p c ∩ onCircle p d = ∅ := by
      ext i
      simp only [onCircle, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro h1 h2
      exact hr (h1.symm.trans (h ▸ h2))
    rw [this, Finset.card_empty]; omega
  · have himg := card_le_two_of_two_centres (V := V) h ((onCircle p c ∩ onCircle p d).image p)
      (r₁ := c.2) (r₂ := d.2)
      (by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
        exact (Finset.mem_filter.1 (Finset.mem_inter.1 hi).1).2)
      (by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
        exact (Finset.mem_filter.1 (Finset.mem_inter.1 hi).2).2)
    rwa [Finset.card_image_of_injective _ hinj] at himg

include V in
/-- **Few rich circles.** `m` distinct circles each through `≥ s` vertices satisfy `m s ≤ n + m² − m`. -/
theorem rich_circles (p : Fin n → P) (hinj : Function.Injective p) (C : Finset (P × ℝ)) (s : ℕ)
    (hs : ∀ c ∈ C, s ≤ #(onCircle p c)) :
    #C * s ≤ n + #C * #C - #C := by
  classical
  have := card_family_le (univ : Finset (Fin n)) C (onCircle p) s (fun _ _ => Finset.subset_univ _) hs
    (fun c _ d _ hcd => card_onCircle_inter_le p hinj hcd)
  rwa [Finset.card_univ, Fintype.card_fin] at this

include V in
/-- If both vertices of a kite pair lie on one circle, its centre lies on the kite's mirror line. -/
theorem centre_mem_axis (p : Fin n → P) (hinj : Function.Injective p) {x y a b : Fin n} (hxy : x ≠ y)
    (hab : p a ≠ p b) (ha : dist (p a) (p x) = dist (p a) (p y)) (hb : dist (p b) (p x) = dist (p b) (p y))
    (c : P × ℝ) (hx : x ∈ onCircle p c) (hy : y ∈ onCircle p c) :
    c.1 ∈ line[ℝ, p a, p b] := by
  classical
  have hx' := (Finset.mem_filter.1 hx).2
  have hy' := (Finset.mem_filter.1 hy).2
  refine mem_axis_of_dist_eq (hinj.ne hxy) hab ha hb ?_
  rw [dist_comm, hx', dist_comm, hy']

end Geom

end Erdos982
