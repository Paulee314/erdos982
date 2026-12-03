import Mathlib

/-!
# Erdős problem 982: the counting step of Lemma 3 (centre at a vertex)

Seen from a vertex `c` of a convex polygon, the other `m = n - 1` vertices come in an angular order.
For a distance class `A` of `c` (size `a`) and another vertex `q`, the pairs of `A` mirrored across the
line `cq` number at most `min (#A before q) (#A after q)` (geometric step, separate file).
This file proves the counting bound, for any finite linearly ordered set `V ⊇ A`:

  `4 * ∑ q ∈ V, min #(A before q) #(A after q) ≤ #A * (2 * #V - #A)`,

i.e. `L_A ≤ a (2 m - a) / 4 = a (2 n - 2 - a) / 4`, the second term of Lemma 3.
-/

open Finset

namespace Erdos982

/-- `4 * ∑_{k < a} min k (a - 1 - k) ≤ a²`. -/
theorem four_mul_sum_min_range (a : ℕ) : 4 * ∑ k ∈ range a, min k (a - 1 - k) ≤ a * a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    match a, ih with
    | 0, _ => simp
    | 1, _ => simp
    | b + 2, ih =>
      have hb := ih b (by omega)
      have hsplit : ∑ k ∈ range (b + 2), min k (b + 2 - 1 - k)
          = ∑ k ∈ range b, (min k (b - 1 - k) + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have h0 : min 0 (b + 2 - 1 - 0) = 0 := by omega
        have hl : min (b + 1) (b + 2 - 1 - (b + 1)) = 0 := by omega
        rw [h0, hl, add_zero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have := Finset.mem_range.1 hk
        omega
      rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      nlinarith
  
/-- For `q ∉ A`, the elements of `A` before and after `q` are disjoint parts of `A`. -/
theorem two_mul_min_le_of_not_mem {α : Type*} [LinearOrder α] (A : Finset α) (q : α) :
    2 * min #(A.filter (· < q)) #(A.filter (q < ·)) ≤ #A := by
  have hdisj : Disjoint (A.filter (· < q)) (A.filter (q < ·)) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact lt_asymm h1 h2
  have hsub : A.filter (· < q) ∪ A.filter (q < ·) ⊆ A := by
    intro x hx; rcases Finset.mem_union.1 hx with h | h <;> exact (Finset.mem_filter.1 h).1
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h
  omega

/-- For `q ∈ A`: the elements after `q` number `#A - 1 - #(before q)`. -/
theorem card_after_eq {α : Type*} [LinearOrder α] (A : Finset α) {q : α} (hq : q ∈ A) :
    #(A.filter (q < ·)) = #A - 1 - #(A.filter (· < q)) := by
  have hpart : A = (A.filter (· < q) ∪ A.filter (q < ·)) ∪ {q} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hx
      rcases lt_trichotomy x q with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | rfl) <;> assumption
  have hdisj : Disjoint (A.filter (· < q)) (A.filter (q < ·)) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact lt_asymm h1 h2
  have hq' : q ∉ A.filter (· < q) ∪ A.filter (q < ·) := by
    simp [Finset.mem_union, Finset.mem_filter]
  have hc : #A = #(A.filter (· < q)) + #(A.filter (q < ·)) + 1 := by
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hq'),
      Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega

/-- The rank `q ↦ #(A before q)` maps `A` bijectively onto `range #A`. -/
theorem image_rank {α : Type*} [LinearOrder α] (A : Finset α) :
    A.image (fun q => #(A.filter (· < q))) = range #A ∧
      Set.InjOn (fun q => #(A.filter (· < q))) A := by
  have hinj : Set.InjOn (fun q => #(A.filter (· < q))) A := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hss : A.filter (· < x) ⊂ A.filter (· < y) := by
        refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, ?_, ?_⟩
        · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans h⟩
        · simp only [Finset.mem_filter]; exact ⟨hx, h⟩
        · simp
      exact absurd hxy (Nat.ne_of_lt (Finset.card_lt_card hss))
    · have hss : A.filter (· < y) ⊂ A.filter (· < x) := by
        refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨y, ?_, ?_⟩
        · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans h⟩
        · simp only [Finset.mem_filter]; exact ⟨hy, h⟩
        · simp
      exact absurd hxy.symm (Nat.ne_of_lt (Finset.card_lt_card hss))
  refine ⟨?_, hinj⟩
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
    apply Finset.mem_range.2
    have : q ∉ A.filter (· < q) := by simp
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨q, hq, this⟩)
  · rw [Finset.card_range, Finset.card_image_of_injOn hinj]

/-- **Counting step of Lemma 3.** For `A ⊆ V` in a linear order,
`4 ∑_{q ∈ V} min #(A before q) #(A after q) ≤ #A (2 #V - #A)`. -/
theorem lemma3_count {α : Type*} [LinearOrder α] (V A : Finset α) (hA : A ⊆ V) :
    4 * ∑ q ∈ V, min #(A.filter (· < q)) #(A.filter (q < ·)) ≤ #A * (2 * #V - #A) := by
  set f : α → ℕ := fun q => min #(A.filter (· < q)) #(A.filter (q < ·)) with hf
  rw [← Finset.sum_sdiff hA]
  -- vertices outside A
  have h1 : 4 * ∑ q ∈ V \ A, f q ≤ 2 * #A * #(V \ A) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ V \ A, 4 * f q ≤ ∑ _q ∈ V \ A, 2 * #A :=
          Finset.sum_le_sum fun q _ => by have := two_mul_min_le_of_not_mem A q; simp only [hf]; omega
      _ = 2 * #A * #(V \ A) := by rw [Finset.sum_const, smul_eq_mul]; ring
  -- vertices of A, through their ranks
  have h2 : ∑ q ∈ A, f q = ∑ k ∈ range #A, min k (#A - 1 - k) := by
    obtain ⟨himg, hinj⟩ := image_rank A
    rw [← himg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [hf, card_after_eq A hq]
  have h3 := four_mul_sum_min_range #A
  have hle : #A ≤ #V := Finset.card_le_card hA
  have hcard : #(V \ A) = #V - #A := by
    have := Finset.card_sdiff_add_card_eq_card hA
    omega
  rw [mul_add, h2]
  rw [hcard] at h1
  simp only [hf] at h1
  have key : 2 * #A * (#V - #A) + #A * #A = #A * (2 * #V - #A) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, show #A + d - #A = d by omega, show 2 * (#A + d) - #A = #A + 2 * d by omega]
    ring
  omega

end Erdos982
