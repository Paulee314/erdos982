import Mathlib
import Erdos982.BigKites
import Erdos982.LemmaM

/-!
# Captured kites (21 Nov 2026)

A kite pair `{x, y}` is *captured* by a family `R` of circles when both `x` and `y` lie on a common
circle of `R`; the circle's centre is then on the kite's mirror line.

* `family_incidences_sharp`: **Lemma M, sharp constant.** Distinct sets `A i ⊆ U` of size `≥ K`,
  pairwise meeting in `≤ 2` elements, have total size `S` with `S (K² − 2|U|) ≤ |U| K²`;
  so `S ≤ |U| / (1 − 2|U|/K²)`, close to `|U|` when `K ≫ √|U|`.
* `circle_kites_vertex`, `circle_kites_nonvertex`: ordered kite pairs on one circle of `a` vertices
  number `≤ 2 (n/3) a` (vertex centre: from Lemma 3/4, `min(a²/2, a(2N − a)/4) ≤ (N/3) a`;
  other centre: Lemma 2, every vertex has `≤ n/2` partners).
* `captured_kites`: ordered captured kite pairs `≤ 2 (n/3) ∑_{c ∈ R} |c|` (no overlap term).
* `captured_kites_le`: if every circle of `R` holds `≥ K` vertices then
  `(captured) · (K² − 2n) ≤ 2 (n/3) · n K²`. With `K = C√n`: captured kites
  `≤ n² / (3 (1 − 2/C²))`, i.e. `(1/3 + o_C(1)) n²` with **no bound on the number of circles**.
-/

open Finset EuclideanGeometry

namespace Erdos982

section Comb
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- **Lemma M with the sharp constant.** -/
theorem family_incidences_sharp (U : Finset α) (I : Finset ι) (A : ι → Finset α) (K : ℕ)
    (hA : ∀ i ∈ I, A i ⊆ U) (hs : ∀ i ∈ I, K ≤ #(A i))
    (h2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(A i ∩ A j) ≤ 2) :
    ((∑ i ∈ I, #(A i) : ℕ) : ℝ) * ((K : ℝ) * K - 2 * #U) ≤ #U * ((K : ℝ) * K) := by
  set S := ∑ i ∈ I, #(A i) with hS
  set N := #U
  set m := #I
  have hSd : S = ∑ x ∈ U, mult I A x := sum_card_eq_sum_mult U I A hA
  have hoff : ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) ≤ 2 * (m * m - m) := by
    calc ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) ≤ ∑ _p ∈ I.offDiag, 2 :=
          Finset.sum_le_sum fun p hp => by
            obtain ⟨ha, hb', hc⟩ := Finset.mem_offDiag.1 hp
            exact h2 p.1 ha p.2 hb' hc
      _ = 2 * (m * m - m) := by rw [Finset.sum_const, Finset.offDiag_card, smul_eq_mul, mul_comm]
  rw [sum_inter_eq_sum_mult U I A hA] at hoff
  have hQ : ∑ x ∈ U, mult I A x * mult I A x ≤ S + 2 * (m * m) := by
    have e : ∑ x ∈ U, mult I A x * mult I A x =
        ∑ x ∈ U, (mult I A x * mult I A x - mult I A x) + ∑ x ∈ U, mult I A x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := Nat.le_mul_self (mult I A x)
      omega
    rw [e, ← hSd]
    have : 2 * (m * m - m) ≤ 2 * (m * m) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
    omega
  have hCS : S * S ≤ N * (S + 2 * (m * m)) := by
    have h := sq_sum_le_card_mul_sum_sq (s := U) (f := fun x => mult I A x)
    rw [← hSd] at h
    have h' : S * S ≤ N * ∑ x ∈ U, mult I A x * mult I A x := by simpa [sq] using h
    exact h'.trans (Nat.mul_le_mul_left N hQ)
  have hmK : m * K ≤ S := by
    have := Finset.card_nsmul_le_sum I (fun i => #(A i)) K hs
    simpa [smul_eq_mul] using this
  have hCS' : (S : ℝ) * S ≤ N * (S + 2 * (m * m)) := by exact_mod_cast hCS
  have hmK' : (m : ℝ) * K ≤ S := by exact_mod_cast hmK
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hsq : ((m : ℝ) * K) * (m * K) ≤ S * S := mul_self_le_mul_self (by positivity) hmK'
  have key : (S : ℝ) * S * (K * K) ≤ N * S * (K * K) + 2 * N * (S * S) := by
    have a1 : (S : ℝ) * S * (K * K) ≤ N * S * (K * K) + 2 * N * ((m * K) * (m * K)) := by
      nlinarith [mul_le_mul_of_nonneg_right hCS' (mul_self_nonneg (K : ℝ))]
    have a2 : 2 * (N : ℝ) * ((m * K) * (m * K)) ≤ 2 * N * (S * S) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; positivity
  · have : (S : ℝ) * (S * ((K : ℝ) * K - 2 * N)) ≤ S * (N * ((K : ℝ) * K)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

end Comb

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]
  {p : Fin n → P}

open Classical in
/-- Ordered kite pairs on one circle centred at a vertex: `≤ 2 (n/3) · (vertices on it)`. -/
theorem circle_kites_vertex (hp : IsConvexPolygon p) (hinj : Function.Injective p) (i : Fin n)
    (r : ℝ) :
    (#((twoApexPairs p).filter fun x => x.1 ∈ onCircle p (p i, r) ∧ x.2 ∈ onCircle p (p i, r)) : ℝ)
      ≤ 2 * ((n : ℝ) / 3) * #(onCircle p (p i, r)) := by
  have hsub : ((twoApexPairs p).filter fun x => x.1 ∈ onCircle p (p i, r) ∧
      x.2 ∈ onCircle p (p i, r)) ⊆ (pencilPairs p (p i)).filter fun x => dist (p i) (p x.1) = r := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hx1, h1, h2⟩ := hx
    have h1' : dist (p x.1) (p i) = r := (mem_filter.1 h1).2
    have h2' : dist (p x.2) (p i) = r := (mem_filter.1 h2).2
    rw [twoApexPairs, mem_filter] at hx1
    rw [mem_filter]
    refine ⟨?_, by rw [dist_comm, h1']⟩
    rw [pencilPairs, mem_filter]
    exact ⟨hx1.1, hx1.2, by rw [dist_comm, h1', dist_comm, h2']⟩
  have h1 := pencil_class_real hp hinj i r
  set a := #((cls p (p i) r).erase i) with ha_def
  have ha : (a : ℝ) ≤ #(onCircle p (p i, r)) := by
    have : a ≤ #(onCircle p (p i, r)) := by
      calc a ≤ #(cls p (p i) r) := card_erase_le
        _ = #(onCircle p (p i, r)) := by rw [cls_eq_onCircle]
    exact_mod_cast this
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hmin : min ((a : ℝ) ^ 2 / 2) ((a : ℝ) * (2 * ((n : ℝ) - 1) - a) / 4) ≤ ((n : ℝ) / 3) * a := by
    by_cases hc : (a : ℝ) ≤ 2 * ((n : ℝ) - 1) / 3
    · exact (min_le_left _ _).trans (by nlinarith)
    · push Not at hc
      exact (min_le_right _ _).trans
        (by nlinarith [mul_nonneg ha0 (le_of_lt (by linarith : (0 : ℝ) < 3 * a - 2 * n + 6))])
  have hc0 : (0 : ℝ) ≤ 2 * ((n : ℝ) / 3) := by positivity
  calc (#((twoApexPairs p).filter fun x => x.1 ∈ onCircle p (p i, r) ∧
        x.2 ∈ onCircle p (p i, r)) : ℝ)
      ≤ (#((pencilPairs p (p i)).filter fun x => dist (p i) (p x.1) = r) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ 2 * min ((a : ℝ) ^ 2 / 2) ((a : ℝ) * (2 * ((n : ℝ) - 1) - a) / 4) := h1
    _ ≤ 2 * (((n : ℝ) / 3) * a) := by linarith [hmin]
    _ = 2 * ((n : ℝ) / 3) * a := by ring
    _ ≤ 2 * ((n : ℝ) / 3) * #(onCircle p (p i, r)) := mul_le_mul_of_nonneg_left ha hc0

include V in
open Classical in
/-- Ordered kite pairs on one circle centred at a non-vertex point: `≤ 2 (n/3) · (vertices on it)`
(in fact `≤ (n/2) ·` that). -/
theorem circle_kites_nonvertex (hinj : Function.Injective p) (O : P) (hO : ∀ i, p i ≠ O) (r : ℝ) :
    (#((twoApexPairs p).filter fun x => x.1 ∈ onCircle p (O, r) ∧ x.2 ∈ onCircle p (O, r)) : ℝ)
      ≤ 2 * ((n : ℝ) / 3) * #(onCircle p (O, r)) := by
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
  have h2 : (#((twoApexPairs p).filter fun x => x.1 ∈ onCircle p (O, r) ∧
      x.2 ∈ onCircle p (O, r)) : ℝ) * 2 ≤ #(onCircle p (O, r)) * n := by
    exact_mod_cast (Nat.mul_le_mul_right 2 (card_le_card hsub)).trans hcard
  have ha0 : (0 : ℝ) ≤ #(onCircle p (O, r)) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith [mul_nonneg ha0 hn0]

open Classical in
/-- **Captured kites.** Ordered kite pairs with both endpoints on a common circle of `R`:
at most `2 (n/3) ∑_{c ∈ R} |c|`. -/
theorem captured_kites (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    (R : Finset (P × ℝ)) :
    (#((twoApexPairs p).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ)
      ≤ 2 * ((n : ℝ) / 3) * ∑ c ∈ R, (#(onCircle p c) : ℝ) := by
  have hsub : ((twoApexPairs p).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c)
      ⊆ R.biUnion fun c => (twoApexPairs p).filter fun x =>
          x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hx1, c, hc, h1, h2⟩ := hx
    exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨hx1, h1, h2⟩⟩
  have hper : ∀ c ∈ R, (#((twoApexPairs p).filter fun x =>
      x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ) ≤ 2 * ((n : ℝ) / 3) * #(onCircle p c) := by
    rintro ⟨O, r⟩ _
    by_cases hv : ∀ i, p i ≠ O
    · exact circle_kites_nonvertex (V := V) hinj O hv r
    · push Not at hv
      obtain ⟨i, hi⟩ := hv
      subst hi
      exact circle_kites_vertex hp hinj i r
  calc (#((twoApexPairs p).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ)
      ≤ (#(R.biUnion fun c => (twoApexPairs p).filter fun x =>
          x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ R, (#((twoApexPairs p).filter fun x =>
          x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ c ∈ R, 2 * ((n : ℝ) / 3) * (#(onCircle p c) : ℝ) := sum_le_sum hper
    _ = 2 * ((n : ℝ) / 3) * ∑ c ∈ R, (#(onCircle p c) : ℝ) := by rw [mul_sum]

open Classical in
/-- **Captured kites, explicit form.** If every circle of `R` holds at least `K` vertices, then
`(ordered captured pairs) · (K² − 2n) ≤ 2 (n/3) · n K²`. With `K = C√n` this is
`captured kites ≤ n² / (3 (1 − 2/C²))`, whatever the number of circles. -/
theorem captured_kites_le (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    (R : Finset (P × ℝ)) (K : ℕ) (hK : ∀ c ∈ R, K ≤ #(onCircle p c)) :
    (#((twoApexPairs p).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ)
      * ((K : ℝ) * K - 2 * n) ≤ 2 * ((n : ℝ) / 3) * (n * ((K : ℝ) * K)) := by
  have h1 := captured_kites hp hinj R
  have h2 := family_incidences_sharp (univ : Finset (Fin n)) R (onCircle p) K
    (fun _ _ => subset_univ _) hK (fun c _ d _ hcd => card_onCircle_inter_le p hinj hcd)
  rw [card_univ, Fintype.card_fin] at h2
  push_cast at h2
  set F := (#((twoApexPairs p).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧
    x.2 ∈ onCircle p c) : ℝ)
  set S := ∑ c ∈ R, (#(onCircle p c) : ℝ)
  have hF0 : 0 ≤ F := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 2 * ((n : ℝ) / 3) := by positivity
  have hR0 : (0 : ℝ) ≤ 2 * ((n : ℝ) / 3) * (n * ((K : ℝ) * K)) := by positivity
  by_cases hneg : (K : ℝ) * K - 2 * n ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hF0 hneg]
  · push Not at hneg
    calc F * ((K : ℝ) * K - 2 * n) ≤ (2 * ((n : ℝ) / 3) * S) * ((K : ℝ) * K - 2 * n) :=
          mul_le_mul_of_nonneg_right h1 hneg.le
      _ = 2 * ((n : ℝ) / 3) * (S * ((K : ℝ) * K - 2 * n)) := by ring
      _ ≤ 2 * ((n : ℝ) / 3) * (n * ((K : ℝ) * K)) := mul_le_mul_of_nonneg_left h2 hc0

end Erdos982
