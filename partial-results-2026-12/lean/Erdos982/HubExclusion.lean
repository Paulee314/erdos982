import Erdos982.Counting

/-!
# Erdős problem 982: the counting reduction with a set of vertices left out ("hub exclusion")

Pure counting, like `Counting.lean`. Sum the per-vertex bound `4 (n-1) ≤ 2 Z_i + 6 K_i` over the
vertices outside a set `H` only. A pair then contributes the number of its apexes outside `H`, so
only pairs with two apexes, both outside `H`, count twice:

* `exists_vertex_off`: if every pair has at most two apexes, some vertex outside `H` sees `K`
  distances with `4 (n-h)(n-1) ≤ n (n-1) + 2 B₂' + 6 (n-h) K`, where `h = #H` and `B₂'` is the
  number of pairs with exactly two apexes, neither in `H`
  (`twoApexPairsOff` has cardinality `2 B₂'`). That is `(n-h)(2(n-1) - 3K) ≤ C(n,2) + B₂'`.
* `dist_ne_of_mem_twoApexPairsOff`: a pair counted in `B₂'` is not equidistant from any point of
  `H`. In particular it does not lie on a circle centred at a point of `H`.
-/

open Finset

namespace Erdos982

section Hub

variable {X : Type*} [Dist X] {n : ℕ}

/-- Ordered pairs `(j, k)`, `j ≠ k`, with exactly two apexes, neither of them in `H`. -/
noncomputable def twoApexPairsOff (p : Fin n → X) (H : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n)).offDiag.filter fun x =>
    #(apexSet p x.1 x.2) = 2 ∧ Disjoint (apexSet p x.1 x.2) H

theorem twoApexPairsOff_subset (p : Fin n → X) (H : Finset (Fin n)) :
    twoApexPairsOff p H ⊆ twoApexPairs p := by
  intro x hx
  rw [twoApexPairsOff, Finset.mem_filter] at hx
  rw [twoApexPairs, Finset.mem_filter]
  exact ⟨hx.1, hx.2.1⟩

theorem twoApexPairsOff_empty (p : Fin n → X) : twoApexPairsOff p ∅ = twoApexPairs p := by
  ext x
  rw [twoApexPairsOff, twoApexPairs, Finset.mem_filter, Finset.mem_filter]
  simp

/-- A point equidistant from `p x` and `p y` (and different from both) is an apex of the pair. -/
theorem mem_apexSet_of_dist_eq (p : Fin n → X) {o x y : Fin n} (hx : x ≠ o) (hy : y ≠ o)
    (hd : dist (p o) (p x) = dist (p o) (p y)) : o ∈ apexSet p x y := by
  rw [apexSet, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hx, hy, hd⟩

/-- A pair counted in `twoApexPairsOff p H` is not equidistant from any point of `H`: it does not
lie on a circle centred at a point of `H`. -/
theorem dist_ne_of_mem_twoApexPairsOff (p : Fin n → X) (H : Finset (Fin n)) {x : Fin n × Fin n}
    (hx : x ∈ twoApexPairsOff p H) {o : Fin n} (ho : o ∈ H) (h1 : x.1 ≠ o) (h2 : x.2 ≠ o) :
    dist (p o) (p x.1) ≠ dist (p o) (p x.2) := by
  intro hd
  rw [twoApexPairsOff, Finset.mem_filter] at hx
  exact Finset.disjoint_left.1 hx.2.2 (mem_apexSet_of_dist_eq p h1 h2 hd) ho

/-- Double counting over the apexes outside `H`. -/
theorem sum_apexPairs_off (p : Fin n → X) (H : Finset (Fin n)) :
    ∑ i ∈ Hᶜ, #(apexPairs p i) =
      ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2 \ H) := by
  have hL : ∀ i, #(apexPairs p i) =
      ∑ x ∈ (univ : Finset (Fin n)).offDiag, if i ∈ apexSet p x.1 x.2 then 1 else 0 := by
    intro i
    rw [← Finset.card_filter]
    congr 1
    ext x
    rw [mem_apexPairs_iff, Finset.mem_filter, Finset.mem_offDiag]
    simp only [Finset.mem_univ, true_and]
  have hR : ∀ x : Fin n × Fin n, #(apexSet p x.1 x.2 \ H) =
      ∑ i ∈ Hᶜ, if i ∈ apexSet p x.1 x.2 then 1 else 0 := by
    intro x
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_compl]
    tauto
  calc ∑ i ∈ Hᶜ, #(apexPairs p i)
      = ∑ i ∈ Hᶜ, ∑ x ∈ (univ : Finset (Fin n)).offDiag,
          if i ∈ apexSet p x.1 x.2 then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => hL i
    _ = ∑ x ∈ (univ : Finset (Fin n)).offDiag, ∑ i ∈ Hᶜ,
          if i ∈ apexSet p x.1 x.2 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2 \ H) :=
        Finset.sum_congr rfl fun x _ => (hR x).symm

/-- A pair with at most two apexes has at most one apex outside `H`, unless it has exactly two
apexes and neither is in `H`. -/
theorem card_apexSet_sdiff_le (p : Fin n → X) (H : Finset (Fin n)) (x : Fin n × Fin n)
    (h2 : #(apexSet p x.1 x.2) ≤ 2) :
    #(apexSet p x.1 x.2 \ H) ≤
      1 + if #(apexSet p x.1 x.2) = 2 ∧ Disjoint (apexSet p x.1 x.2) H then 1 else 0 := by
  have hle : #(apexSet p x.1 x.2 \ H) ≤ #(apexSet p x.1 x.2) :=
    Finset.card_le_card Finset.sdiff_subset
  split_ifs with h3
  · omega
  · by_contra hc
    apply h3
    have hs : apexSet p x.1 x.2 \ H = apexSet p x.1 x.2 :=
      Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
    exact ⟨by omega, Finset.sdiff_eq_self_iff_disjoint.1 hs⟩

/-- If every pair has at most two apexes then the isosceles triangles with apex outside `H`
number at most `n (n - 1) + 2 B₂'` (ordered count). -/
theorem sum_apexPairs_off_le (p : Fin n → X) (H : Finset (Fin n))
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∑ i ∈ Hᶜ, #(apexPairs p i) ≤ n * (n - 1) + #(twoApexPairsOff p H) := by
  rw [sum_apexPairs_off]
  calc ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2 \ H)
      ≤ ∑ x ∈ (univ : Finset (Fin n)).offDiag,
          (1 + if #(apexSet p x.1 x.2) = 2 ∧ Disjoint (apexSet p x.1 x.2) H then 1 else 0) :=
        Finset.sum_le_sum fun x hx =>
          card_apexSet_sdiff_le p H x (h x.1 x.2 (Finset.mem_offDiag.1 hx).2.2)
    _ = n * (n - 1) + #(twoApexPairsOff p H) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
          Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one, twoApexPairsOff, Finset.card_filter]

/-- **Counting reduction with a set `H` left out.** If every pair of points has at most two
apexes and `H` is not everything, some point outside `H` sees `K` distinct distances with
`4 (n-h)(n-1) ≤ n (n-1) + 2 B₂' + 6 (n-h) K`, where `h = #H` and `B₂'` counts the pairs with
exactly two apexes, neither in `H`. Equivalently `(n-h)(2(n-1) - 3K) ≤ C(n,2) + B₂'`. -/
theorem exists_vertex_off (p : Fin n → X) (H : Finset (Fin n)) (hH : (Hᶜ).Nonempty)
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∃ i, i ∉ H ∧ 4 * (n - #H) * (n - 1) ≤
      n * (n - 1) + #(twoApexPairsOff p H) + 6 * (n - #H) * #(distSet p i) := by
  obtain ⟨i, hiH, hi⟩ := Finset.exists_max_image Hᶜ (fun j => #(distSet p j)) hH
  refine ⟨i, Finset.mem_compl.1 hiH, ?_⟩
  have hc : #(Hᶜ) = n - #H := by rw [Finset.card_compl, Fintype.card_fin]
  have h1 : ∑ _j ∈ Hᶜ, 4 * (n - 1) ≤ ∑ j ∈ Hᶜ, (#(apexPairs p j) + 6 * #(distSet p j)) :=
    Finset.sum_le_sum fun j _ => vertex_bound p j
  have h2 : ∑ j ∈ Hᶜ, #(distSet p j) ≤ (n - #H) * #(distSet p i) := by
    have h := Finset.sum_le_card_nsmul Hᶜ (fun j => #(distSet p j)) #(distSet p i)
      fun j hj => hi j hj
    rwa [hc, smul_eq_mul] at h
  rw [Finset.sum_const, hc, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h3 := sum_apexPairs_off_le p H h
  calc 4 * (n - #H) * (n - 1) = (n - #H) * (4 * (n - 1)) := by ring
    _ ≤ (∑ j ∈ Hᶜ, #(apexPairs p j)) + 6 * ∑ j ∈ Hᶜ, #(distSet p j) := h1
    _ ≤ (n * (n - 1) + #(twoApexPairsOff p H)) + 6 * ((n - #H) * #(distSet p i)) :=
        Nat.add_le_add h3 (Nat.mul_le_mul_left 6 h2)
    _ = n * (n - 1) + #(twoApexPairsOff p H) + 6 * (n - #H) * #(distSet p i) := by ring

/-- The same, with the distance count written as in the statement of Erdős problem 982. -/
theorem exists_vertex_off' (p : Fin n → X) (H : Finset (Fin n)) (hH : (Hᶜ).Nonempty)
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∃ i, i ∉ H ∧ 4 * (n - #H) * (n - 1) ≤ n * (n - 1) + #(twoApexPairsOff p H) +
      6 * (n - #H) * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard := by
  obtain ⟨i, hiH, hi⟩ := exists_vertex_off p H hH h
  exact ⟨i, hiH, by rw [ncard_eq_card_distSet]; exact hi⟩

end Hub

end Erdos982
