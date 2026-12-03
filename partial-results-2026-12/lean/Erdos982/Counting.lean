import Mathlib

/-!
# Erdős problem 982: the counting reduction

Pure counting, valid for any points with a distance function. No geometry is used here.

* `four_card_le`: a set of `m` points split into `K` distance classes carries at least
  `4m - 6K` ordered equidistant pairs (`C(a,2) ≥ 2a - 3` for each class size `a`).
* `exists_vertex`: summing over apexes, some point sees `K` distances with
  `4 n (n-1) ≤ 2 Z + 6 n K`, where `Z` is the number of isosceles triangles counted by apex.
  This is Lemma 2 of Nivasch, Pach, Pinchasi and Zerbib (2013) in exact form.
* `exists_vertex_of_two_apex`: if every pair of points has at most two apexes, then
  `3 n (n-1) ≤ 2 B₂ + 6 n K`, i.e. `K ≥ (n-1)/2 - B₂/(3n)`, where `B₂` is the number of
  pairs with exactly two apexes.

Everything is stated with ordered pairs, so `apexPairs` counts each isosceles triangle twice and
`twoApexPairs` has cardinality `2 * B₂`.
-/

open Finset

namespace Erdos982

section Fiber

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Ordered pairs of distinct elements of `s` on which `f` takes the same value. -/
def eqPairs (s : Finset α) (f : α → β) : Finset (α × α) :=
  (s ×ˢ s).filter fun x => x.1 ≠ x.2 ∧ f x.1 = f x.2

/-- `m (m - 1) ≥ 4 m - 6` for natural numbers, i.e. `C(m,2) ≥ 2 m - 3`. -/
theorem four_mul_le (m : ℕ) : 4 * m ≤ m * m - m + 6 := by
  have h1 : m ≤ m * m := Nat.le_mul_self m
  have h2 : 5 * m ≤ m * m + 6 := by
    rcases Nat.lt_or_ge m 4 with h | h
    · interval_cases m <;> norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le k, Nat.zero_le (k * k)]
  omega

/-- `m (m - 1) ≥ 2 m - 2` for natural numbers, i.e. `C(m,2) ≥ m - 1`. -/
theorem two_mul_le (m : ℕ) : 2 * m ≤ m * m - m + 2 := by
  have h1 : m ≤ m * m := Nat.le_mul_self m
  have h2 : 3 * m ≤ m * m + 2 := by
    rcases Nat.lt_or_ge m 3 with h | h
    · interval_cases m <;> norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le k, Nat.zero_le (k * k)]
  omega

/-- Fibre count: if `c m ≤ m (m - 1) + d` for every class size `m`, then
`c #s ≤ #(eqPairs s f) + d #(s.image f)`. -/
theorem card_le_of_fiber (c d : ℕ) (hcd : ∀ m : ℕ, c * m ≤ m * m - m + d)
    (s : Finset α) (f : α → β) :
    c * #s ≤ #(eqPairs s f) + d * #(s.image f) := by
  have h1 : #s = ∑ b ∈ s.image f, #(s.filter fun a => f a = b) :=
    Finset.card_eq_sum_card_fiberwise fun a ha =>
      Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_coe.1 ha))
  have h2 : #(eqPairs s f) = ∑ b ∈ s.image f, #((eqPairs s f).filter fun x => f x.1 = b) :=
    Finset.card_eq_sum_card_fiberwise fun x hx => by
      have hx' : x ∈ eqPairs s f := Finset.mem_coe.1 hx
      rw [eqPairs, Finset.mem_filter, Finset.mem_product] at hx'
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem f hx'.1.1)
  have h3 : ∀ b, ((eqPairs s f).filter fun x => f x.1 = b) = (s.filter fun a => f a = b).offDiag := by
    intro b
    ext ⟨x, y⟩
    rw [eqPairs, Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
      Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hne, hxy⟩, hb⟩
      exact ⟨⟨hx, hb⟩, ⟨hy, hxy.symm.trans hb⟩, hne⟩
    · rintro ⟨⟨hx, hb⟩, ⟨hy, hb'⟩, hne⟩
      exact ⟨⟨⟨hx, hy⟩, hne, hb.trans hb'.symm⟩, hb⟩
  calc c * #s = ∑ b ∈ s.image f, c * #(s.filter fun a => f a = b) := by
        rw [← Finset.mul_sum, ← h1]
    _ ≤ ∑ b ∈ s.image f, (#((eqPairs s f).filter fun x => f x.1 = b) + d) := by
        apply Finset.sum_le_sum
        intro b _
        rw [h3 b, Finset.offDiag_card]
        exact hcd _
    _ = #(eqPairs s f) + d * #(s.image f) := by
        rw [Finset.sum_add_distrib, ← h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- A set of `#s` elements with `#(s.image f)` values of `f` has at least
`4 #s - 6 #(s.image f)` ordered pairs of distinct elements with equal values. -/
theorem four_card_le (s : Finset α) (f : α → β) :
    4 * #s ≤ #(eqPairs s f) + 6 * #(s.image f) :=
  card_le_of_fiber 4 6 four_mul_le s f

/-- The same with `C(m,2) ≥ m - 1`: at least `2 #s - 2 #(s.image f)` ordered pairs. -/
theorem two_card_le (s : Finset α) (f : α → β) :
    2 * #s ≤ #(eqPairs s f) + 2 * #(s.image f) :=
  card_le_of_fiber 2 2 two_mul_le s f

end Fiber

section Points

variable {X : Type*} [Dist X] {n : ℕ}

/-- The distinct distances from `p i` to the other points. -/
noncomputable def distSet (p : Fin n → X) (i : Fin n) : Finset ℝ :=
  (univ.erase i).image fun j => dist (p i) (p j)

/-- Ordered pairs `(j, k)` of distinct indices, both different from `i`, with
`dist (p i) (p j) = dist (p i) (p k)`. Each isosceles triangle with apex `i` is counted twice. -/
noncomputable def apexPairs (p : Fin n → X) (i : Fin n) : Finset (Fin n × Fin n) :=
  eqPairs (univ.erase i) fun j => dist (p i) (p j)

/-- The apexes of the pair `{j, k}`: indices `i ≠ j, k` with `p i` equidistant from `p j`, `p k`. -/
noncomputable def apexSet (p : Fin n → X) (j k : Fin n) : Finset (Fin n) :=
  univ.filter fun i => j ≠ i ∧ k ≠ i ∧ dist (p i) (p j) = dist (p i) (p k)

/-- Ordered pairs `(j, k)`, `j ≠ k`, with exactly two apexes. Its cardinality is `2 * B₂`. -/
noncomputable def twoApexPairs (p : Fin n → X) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n)).offDiag.filter fun x => #(apexSet p x.1 x.2) = 2

/-- `distSet` is the set used in the statement of Erdős problem 982. -/
theorem ncard_eq_card_distSet (p : Fin n → X) (i : Fin n) :
    {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard = #(distSet p i) := by
  have h : {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)} = ↑(distSet p i) := by
    ext d
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact Finset.mem_coe.2
        (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, rfl⟩)
    · intro hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hd)
      exact ⟨j, (Finset.mem_erase.1 hj).1, rfl⟩
  rw [h, Set.ncard_coe_finset]

/-- At one apex: `4 (n - 1) ≤ 2 Z_i + 6 K_i`. -/
theorem vertex_bound (p : Fin n → X) (i : Fin n) :
    4 * (n - 1) ≤ #(apexPairs p i) + 6 * #(distSet p i) := by
  have h := four_card_le (univ.erase i) fun j => dist (p i) (p j)
  have hc : #((univ : Finset (Fin n)).erase i) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hc] at h
  exact h

/-- At one apex: `2 (n - 1) ≤ 2 Z_i + 2 K_i`, i.e. `K_i ≥ n - 1 - Z_i`. -/
theorem vertex_bound_two (p : Fin n → X) (i : Fin n) :
    2 * (n - 1) ≤ #(apexPairs p i) + 2 * #(distSet p i) := by
  have h := two_card_le (univ.erase i) fun j => dist (p i) (p j)
  have hc : #((univ : Finset (Fin n)).erase i) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hc] at h
  exact h

/-- **Conjecture T implies Erdős 982 (pure counting).** If the point `p i` is the apex of at most
`⌊(n-1)/2⌋` isosceles triangles (`#(apexPairs p i) = 2 Z_i`), then it sees at least `⌊n/2⌋`
distinct distances. The conclusion is written exactly as in the statement of problem 982. -/
theorem ncard_ge_of_apexPairs_le (p : Fin n → X) (i : Fin n)
    (hT : #(apexPairs p i) ≤ 2 * ((n - 1) / 2)) :
    {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard ≥ n / 2 := by
  rw [ncard_eq_card_distSet]
  have h := vertex_bound_two p i
  omega

/-- **NPPZ Lemma 2, exact form.** Some point sees `K` distances with `4 n (n-1) ≤ 2 Z + 6 n K`. -/
theorem exists_vertex (hn : 0 < n) (p : Fin n → X) :
    ∃ i, 4 * n * (n - 1) ≤ (∑ j, #(apexPairs p j)) + 6 * n * #(distSet p i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image univ (fun j => #(distSet p j)) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have h1 : ∑ _j : Fin n, 4 * (n - 1) ≤ ∑ j, (#(apexPairs p j) + 6 * #(distSet p j)) :=
    Finset.sum_le_sum fun j _ => vertex_bound p j
  have h2 : ∑ j, #(distSet p j) ≤ n * #(distSet p i) := by
    have h := Finset.sum_le_card_nsmul univ (fun j => #(distSet p j)) #(distSet p i)
      fun j hj => hi j hj
    rwa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h1
  calc 4 * n * (n - 1) = n * (4 * (n - 1)) := by ring
    _ ≤ (∑ j, #(apexPairs p j)) + 6 * ∑ j, #(distSet p j) := h1
    _ ≤ (∑ j, #(apexPairs p j)) + 6 * (n * #(distSet p i)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 6 h2) _
    _ = (∑ j, #(apexPairs p j)) + 6 * n * #(distSet p i) := by rw [mul_assoc]

theorem mem_apexPairs_iff (p : Fin n → X) (i : Fin n) (x : Fin n × Fin n) :
    x ∈ apexPairs p i ↔ x.1 ≠ x.2 ∧ i ∈ apexSet p x.1 x.2 := by
  rw [apexPairs, eqPairs, apexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
    Finset.mem_erase, Finset.mem_filter]
  simp only [Finset.mem_univ, and_true, true_and]
  tauto

/-- Double counting: isosceles triangles by apex equal isosceles triangles by base. -/
theorem sum_apexPairs (p : Fin n → X) :
    ∑ i, #(apexPairs p i) = ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2) := by
  have hL : ∀ i, #(apexPairs p i) =
      ∑ x ∈ (univ : Finset (Fin n)).offDiag, if i ∈ apexSet p x.1 x.2 then 1 else 0 := by
    intro i
    rw [← Finset.card_filter]
    congr 1
    ext x
    rw [mem_apexPairs_iff, Finset.mem_filter, Finset.mem_offDiag]
    simp only [Finset.mem_univ, true_and]
  have hR : ∀ x : Fin n × Fin n, #(apexSet p x.1 x.2) =
      ∑ i, if i ∈ apexSet p x.1 x.2 then 1 else 0 := by
    intro x
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc ∑ i, #(apexPairs p i)
      = ∑ i, ∑ x ∈ (univ : Finset (Fin n)).offDiag, if i ∈ apexSet p x.1 x.2 then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => hL i
    _ = ∑ x ∈ (univ : Finset (Fin n)).offDiag, ∑ i, if i ∈ apexSet p x.1 x.2 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2) :=
        Finset.sum_congr rfl fun x _ => (hR x).symm

/-- If every pair has at most two apexes then `2 Z ≤ n (n - 1) + 2 B₂`. -/
theorem sum_apexPairs_le (p : Fin n → X) (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∑ i, #(apexPairs p i) ≤ n * (n - 1) + #(twoApexPairs p) := by
  rw [sum_apexPairs]
  have hterm : ∀ x ∈ (univ : Finset (Fin n)).offDiag,
      #(apexSet p x.1 x.2) ≤ 1 + if #(apexSet p x.1 x.2) = 2 then 1 else 0 := by
    intro x hx
    have h2 := h x.1 x.2 (Finset.mem_offDiag.1 hx).2.2
    split_ifs with h3 <;> omega
  calc ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2)
      ≤ ∑ x ∈ (univ : Finset (Fin n)).offDiag,
          (1 + if #(apexSet p x.1 x.2) = 2 then 1 else 0) := Finset.sum_le_sum hterm
    _ = n * (n - 1) + #(twoApexPairs p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
          Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one, twoApexPairs, Finset.card_filter]

/-- **Counting reduction.** If every pair of points has at most two apexes, some point sees `K`
distinct distances with `3 n (n-1) ≤ 2 B₂ + 6 n K`, i.e. `K ≥ (n-1)/2 - B₂/(3n)`. -/
theorem exists_vertex_of_two_apex (hn : 0 < n) (p : Fin n → X)
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∃ i, 3 * n * (n - 1) ≤ #(twoApexPairs p) + 6 * n * #(distSet p i) := by
  obtain ⟨i, hi⟩ := exists_vertex hn p
  have h2 := sum_apexPairs_le p h
  refine ⟨i, ?_⟩
  have e : 4 * n * (n - 1) = 3 * n * (n - 1) + n * (n - 1) := by ring
  omega

/-- The same, with the distance count written as in the statement of Erdős problem 982. -/
theorem exists_vertex_of_two_apex' (hn : 0 < n) (p : Fin n → X)
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∃ i, 3 * n * (n - 1) ≤ #(twoApexPairs p) +
      6 * n * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard := by
  obtain ⟨i, hi⟩ := exists_vertex_of_two_apex hn p h
  exact ⟨i, by rw [ncard_eq_card_distSet]; exact hi⟩

end Points

end Erdos982
