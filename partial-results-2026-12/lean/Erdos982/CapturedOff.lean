import Mathlib
import Erdos982.Captured
import Erdos982.HubExclusion

/-!
# Captured kites after hub exclusion (21 Nov 2026)

`HubExclusion.lean` shows that only kites with both apexes outside a chosen set `H` of vertices
count in the reduction (`twoApexPairsOff p H`). Here: if `H` contains every vertex that is the
centre of a circle of the family `R`, those kites are captured by `R` at most
`(n/4) ∑_{c ∈ R} |c|` times (unordered), instead of `(n/3) ∑ |c|`.

* `circle_kites_nonvertex_half`: ordered kite pairs on a circle with non-vertex centre:
  `2 · (pairs) ≤ n · (vertices on it)`.
* `circle_kites_off_vertex`: no pair of `twoApexPairsOff p H` lies on a circle centred at a vertex
  of `H` (the centre would be an apex in `H`).
* `captured_kites_off`: `2 · (ordered captured pairs of twoApexPairsOff) ≤ n ∑_{c ∈ R} |c|`.
* `captured_kites_off_le`: if every circle of `R` holds `≥ K` vertices then
  `(captured) · (K² − 2n) ≤ 2 (n/4) · n K²`. With `K = C√n`: captured kites with no apex in `H`
  number `≤ n² / (4 (1 − 2/C²))`.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]
  {p : Fin n → P}

include V in
open Classical in
/-- Ordered kite pairs on one circle centred at a non-vertex point: twice their number is at most
`n ·` (vertices on the circle). -/
theorem circle_kites_nonvertex_half (hinj : Function.Injective p) (O : P) (hO : ∀ i, p i ≠ O)
    (r : ℝ) :
    #((twoApexPairs p).filter fun x => x.1 ∈ onCircle p (O, r) ∧ x.2 ∈ onCircle p (O, r)) * 2
      ≤ #(onCircle p (O, r)) * n := by
  have hsub : ((twoApexPairs p).filter fun x => x.1 ∈ onCircle p (O, r) ∧ x.2 ∈ onCircle p (O, r))
      ⊆ (onCircle p (O, r)).biUnion fun j => (pencilPartners p O j).image fun k => (j, k) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hx1, h1, h2⟩ := hx
    have h1' : dist (p x.1) O = r := (mem_filter.1 h1).2
    have h2' : dist (p x.2) O = r := (mem_filter.1 h2).2
    rw [twoApexPairs, mem_filter, mem_offDiag] at hx1
    rw [mem_biUnion]
    refine ⟨x.1, h1, mem_image.2 ⟨x.2, ?_, rfl⟩⟩
    rw [pencilPartners, mem_filter]
    exact ⟨mem_univ _, Ne.symm hx1.1.2.2, hx1.2, by rw [dist_comm, h1', dist_comm, h2']⟩
  have hcard : #((onCircle p (O, r)).biUnion fun j => (pencilPartners p O j).image fun k => (j, k))
      * 2 ≤ #(onCircle p (O, r)) * n := by
    calc #((onCircle p (O, r)).biUnion fun j => (pencilPartners p O j).image fun k => (j, k)) * 2
        ≤ (∑ j ∈ onCircle p (O, r), #((pencilPartners p O j).image fun k => (j, k))) * 2 :=
          Nat.mul_le_mul_right 2 card_biUnion_le
      _ ≤ (∑ j ∈ onCircle p (O, r), #(pencilPartners p O j)) * 2 :=
          Nat.mul_le_mul_right 2 (sum_le_sum fun j _ => card_image_le)
      _ = ∑ j ∈ onCircle p (O, r), 2 * #(pencilPartners p O j) := by
          rw [sum_mul]; exact sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ ∑ _j ∈ onCircle p (O, r), n :=
          sum_le_sum fun j _ => two_mul_card_pencilPartners_le (V := V) hinj hO j
      _ = #(onCircle p (O, r)) * n := by rw [sum_const, smul_eq_mul]
  exact (Nat.mul_le_mul_right 2 (card_le_card hsub)).trans hcard

open Classical in
/-- No pair counted in `twoApexPairsOff p H` lies on a circle centred at a vertex of `H`. -/
theorem circle_kites_off_vertex (hinj : Function.Injective p) (H : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ H) (r : ℝ) :
    ((twoApexPairsOff p H).filter fun x =>
      x.1 ∈ onCircle p (p i, r) ∧ x.2 ∈ onCircle p (p i, r)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro x hx ⟨h1, h2⟩
  have h1' : dist (p x.1) (p i) = r := (mem_filter.1 h1).2
  have h2' : dist (p x.2) (p i) = r := (mem_filter.1 h2).2
  have hne : x.1 ≠ x.2 := by
    have h := twoApexPairsOff_subset p H hx
    rw [twoApexPairs, mem_filter, mem_offDiag] at h
    exact h.1.2.2
  have hd : dist (p i) (p x.1) = dist (p i) (p x.2) := by
    rw [dist_comm (p i) (p x.1), dist_comm (p i) (p x.2), h1', h2']
  have hx1 : x.1 ≠ i := by
    intro h
    apply hne
    have h0 : dist (p i) (p x.2) = 0 := by rw [← hd, h, dist_self]
    have h3 : p i = p x.2 := dist_eq_zero.1 h0
    rw [h]
    exact hinj h3
  have hx2 : x.2 ≠ i := by
    intro h
    apply hne
    have h0 : dist (p i) (p x.1) = 0 := by rw [hd, h, dist_self]
    have h3 : p i = p x.1 := dist_eq_zero.1 h0
    rw [h]
    exact (hinj h3).symm
  exact dist_ne_of_mem_twoApexPairsOff p H hx hi hx1 hx2 hd

include V in
open Classical in
/-- **Captured kites after hub exclusion.** If `H` contains every vertex that is the centre of a
circle of `R`, the ordered kite pairs with no apex in `H` and both endpoints on a common circle of
`R` satisfy `2 · (their number) ≤ n ∑_{c ∈ R} |c|`. -/
theorem captured_kites_off (hinj : Function.Injective p) (H : Finset (Fin n))
    (R : Finset (P × ℝ)) (hH : ∀ c ∈ R, ∀ i, p i = c.1 → i ∈ H) :
    #((twoApexPairsOff p H).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) * 2
      ≤ (∑ c ∈ R, #(onCircle p c)) * n := by
  have hsub : ((twoApexPairsOff p H).filter fun x =>
      ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c)
      ⊆ R.biUnion fun c => (twoApexPairsOff p H).filter fun x =>
          x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hx1, c, hc, h1, h2⟩ := hx
    exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨hx1, h1, h2⟩⟩
  have hper : ∀ c ∈ R, #((twoApexPairsOff p H).filter fun x =>
      x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) * 2 ≤ #(onCircle p c) * n := by
    rintro ⟨O, r⟩ hc
    by_cases hv : ∀ i, p i ≠ O
    · refine le_trans (Nat.mul_le_mul_right 2 (card_le_card ?_))
        (circle_kites_nonvertex_half (V := V) hinj O hv r)
      exact filter_subset_filter _ (twoApexPairsOff_subset p H)
    · push Not at hv
      obtain ⟨i, hi⟩ := hv
      have hiH : i ∈ H := hH (O, r) hc i hi
      subst hi
      rw [circle_kites_off_vertex hinj H i hiH r, card_empty, zero_mul]
      exact Nat.zero_le _
  calc #((twoApexPairsOff p H).filter fun x =>
        ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) * 2
      ≤ #(R.biUnion fun c => (twoApexPairsOff p H).filter fun x =>
          x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) * 2 :=
        Nat.mul_le_mul_right 2 (card_le_card hsub)
    _ ≤ (∑ c ∈ R, #((twoApexPairsOff p H).filter fun x =>
          x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c)) * 2 :=
        Nat.mul_le_mul_right 2 card_biUnion_le
    _ = ∑ c ∈ R, #((twoApexPairsOff p H).filter fun x =>
          x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) * 2 := by rw [sum_mul]
    _ ≤ ∑ c ∈ R, #(onCircle p c) * n := sum_le_sum hper
    _ = (∑ c ∈ R, #(onCircle p c)) * n := by rw [sum_mul]

include V in
open Classical in
/-- **Captured kites after hub exclusion, explicit form.** If every circle of `R` holds at least
`K` vertices and `H` contains every vertex that is a centre of a circle of `R`, then
`(ordered captured pairs with no apex in H) · (K² − 2n) ≤ 2 (n/4) · n K²`. With `K = C√n` this is
`captured kites ≤ n² / (4 (1 − 2/C²))`. -/
theorem captured_kites_off_le (hinj : Function.Injective p) (H : Finset (Fin n))
    (R : Finset (P × ℝ)) (hH : ∀ c ∈ R, ∀ i, p i = c.1 → i ∈ H) (K : ℕ)
    (hK : ∀ c ∈ R, K ≤ #(onCircle p c)) :
    (#((twoApexPairsOff p H).filter fun x =>
        ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ)
      * ((K : ℝ) * K - 2 * n) ≤ 2 * ((n : ℝ) / 4) * (n * ((K : ℝ) * K)) := by
  have h1 : (#((twoApexPairsOff p H).filter fun x =>
      ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ) * 2
      ≤ (∑ c ∈ R, (#(onCircle p c) : ℝ)) * n := by
    exact_mod_cast captured_kites_off (V := V) hinj H R hH
  have h2 := family_incidences_sharp (univ : Finset (Fin n)) R (onCircle p) K
    (fun _ _ => subset_univ _) hK (fun c _ d _ hcd => card_onCircle_inter_le p hinj hcd)
  rw [card_univ, Fintype.card_fin] at h2
  push_cast at h2
  set F := (#((twoApexPairsOff p H).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧
    x.2 ∈ onCircle p c) : ℝ)
  set S := ∑ c ∈ R, (#(onCircle p c) : ℝ)
  have hF0 : 0 ≤ F := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 2 * ((n : ℝ) / 4) := by positivity
  have hR0 : (0 : ℝ) ≤ 2 * ((n : ℝ) / 4) * (n * ((K : ℝ) * K)) := by positivity
  have h1' : F ≤ 2 * ((n : ℝ) / 4) * S := by nlinarith [h1]
  by_cases hneg : (K : ℝ) * K - 2 * n ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hF0 hneg]
  · push Not at hneg
    calc F * ((K : ℝ) * K - 2 * n) ≤ (2 * ((n : ℝ) / 4) * S) * ((K : ℝ) * K - 2 * n) :=
          mul_le_mul_of_nonneg_right h1' hneg.le
      _ = 2 * ((n : ℝ) / 4) * (S * ((K : ℝ) * K - 2 * n)) := by ring
      _ ≤ 2 * ((n : ℝ) / 4) * (n * ((K : ℝ) * K)) := mul_le_mul_of_nonneg_left h2 hc0

end Erdos982
