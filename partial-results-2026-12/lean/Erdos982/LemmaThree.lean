import Mathlib
import Erdos982.LemmaThreeCount
import Erdos982.LemmaThreeLine

/-!
# Erdős problem 982: Lemma 3 (pencil at a vertex), class by class

**Angular order at a vertex.** For a counterclockwise convex polygon, the sign of `∡ (p q) (p c) (p x)`
depends only on the cyclic order of the indices `q, c, x`. Counting the other vertices from `c`
onwards (`rk c k`), `∡ q c x` is positive exactly when `x` comes before `q`. For a clockwise polygon
the same holds with the indices negated (`exists_rank`).

**Lemma 3, class form** (`lemma3_class`): for a vertex `c` and a distance `d`, with
`A` = the class of `c` at distance `d` (without `c`) and `a = #A`, the ordered pencil pairs at `c`
inside that class number at most `a (2 (n - 1) - a) / 2`, i.e. the unordered ones at most
`a (2 n - 2 - a) / 4`.
-/

open Finset EuclideanGeometry

namespace Erdos982

/-- Rank of `k` counted from the vertex after `c` (cyclically); `c` itself gets `n - 1`. -/
def rk {n : ℕ} (c k : Fin n) : ℕ :=
  if (c : ℕ) < k then (k : ℕ) - c - 1 else (k : ℕ) + n - c - 1

theorem rk_injective {n : ℕ} (c : Fin n) : Function.Injective (rk c) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  apply Fin.ext
  unfold rk at h
  split_ifs at h <;> omega

/-- Generalised counting step: the order is given by an injective rank `r`. -/
theorem lemma3_count_rank {α : Type*} [DecidableEq α] (r : α → ℕ) (hr : Function.Injective r)
    (V A : Finset α) (hA : A ⊆ V) :
    4 * ∑ q ∈ V, min #(A.filter fun x => r x < r q) #(A.filter fun x => r q < r x)
      ≤ #A * (2 * #V - #A) := by
  have key : ∀ t : ℕ, #((A.image r).filter (· < t)) = #(A.filter fun x => r x < t) := by
    intro t; rw [Finset.filter_image, Finset.card_image_of_injective _ hr]
  have key' : ∀ t : ℕ, #((A.image r).filter (t < ·)) = #(A.filter fun x => t < r x) := by
    intro t; rw [Finset.filter_image, Finset.card_image_of_injective _ hr]
  have e : ∑ q ∈ V, min #(A.filter fun x => r x < r q) #(A.filter fun x => r q < r x)
      = ∑ k ∈ V.image r, min #((A.image r).filter (· < k)) #((A.image r).filter (k < ·)) := by
    rw [Finset.sum_image (fun x _ y _ hxy => hr hxy)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [key, key']
  rw [e]
  have h := lemma3_count (V.image r) (A.image r) (Finset.image_subset_image hA)
  rwa [Finset.card_image_of_injective _ hr, Finset.card_image_of_injective _ hr] at h

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]
  {p : Fin n → P}

/-- **Angular order, counterclockwise case.** -/
theorem ccw_sign_of_rk (hp : IsCcwConvexPolygon p) (c q x : Fin n) (hq : q ≠ c) (hx : x ≠ c)
    (h : rk c x < rk c q) : (∡ (p q) (p c) (p x)).sign = 1 := by
  have hq' : (q : ℕ) ≠ c := fun e => hq (Fin.ext e)
  have hx' : (x : ℕ) ≠ c := fun e => hx (Fin.ext e)
  unfold rk at h
  by_cases hcx : (c : ℕ) < x <;> by_cases hcq : (c : ℕ) < q <;> simp only [hcx, hcq, if_true,
    if_false] at h
  · -- c < x < q
    have hxq : (x : ℕ) < q := by omega
    rw [oangle_rotate_sign, oangle_rotate_sign]
    exact hp (Fin.lt_def.2 hcx) (Fin.lt_def.2 hxq)
  · -- q < c < x
    exact hp (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 hcx)
  · -- x < c < q: impossible
    have := q.isLt
    omega
  · -- x < q < c
    have hxq : (x : ℕ) < q := by omega
    rw [oangle_rotate_sign]
    exact hp (Fin.lt_def.2 hxq) (Fin.lt_def.2 (by omega))

/-- **Angular order at a vertex.** Some injective rank of the vertices makes `∡ q c x` positive
whenever `x` comes before `q`. -/
theorem exists_rank (hp : IsConvexPolygon p) (c : Fin n) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      ∀ q x, q ≠ c → x ≠ c → r x < r q → (∡ (p q) (p c) (p x)).sign = 1 := by
  rcases hp with hp | hp
  · exact ⟨rk c, rk_injective c, fun q x hq hx h => ccw_sign_of_rk hp c q x hq hx h⟩
  · refine ⟨fun k => rk (-c) (-k), fun a b h => neg_injective (rk_injective (-c) h), ?_⟩
    intro q x hq hx h
    have := ccw_sign_of_rk hp (-c) (-q) (-x) (neg_injective.ne hq) (neg_injective.ne hx) h
    simpa only [neg_neg] using this

theorem sign_neg_one_of_rank {r : Fin n → ℕ} {c : Fin n}
    (hr : ∀ q x, q ≠ c → x ≠ c → r x < r q → (∡ (p q) (p c) (p x)).sign = 1)
    {q x : Fin n} (hq : q ≠ c) (hx : x ≠ c) (h : r q < r x) : (∡ (p q) (p c) (p x)).sign = -1 := by
  rw [oangle_rev (p x) (p c) (p q), Real.Angle.sign_neg, hr x q hx hq h]

/-- **Lemma 3, class form.** Ordered pencil pairs at the vertex `c` inside its class at distance `d`:
`2 * #pairs ≤ a (2 (n - 1) - a)` with `a` the size of the class (without `c`). -/
theorem lemma3_class (hp : IsConvexPolygon p) (hinj : Function.Injective p) (c : Fin n) (d : ℝ) :
    2 * #((pencilPairs p (p c)).filter fun x => dist (p c) (p x.1) = d)
      ≤ #((cls p (p c) d).erase c) * (2 * (n - 1) - #((cls p (p c) d).erase c)) := by
  obtain ⟨r, hr, hrank⟩ := exists_rank hp c
  set A := (cls p (p c) d).erase c with hAdef
  set W : Finset (Fin n) := univ.erase c with hWdef
  have hAW : A ⊆ W := Finset.erase_subset_erase c (Finset.subset_univ _)
  have hW : #W = n - 1 := by
    rw [hWdef, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  have hcount := lemma3_count_rank r hr W A hAW
  rw [hW] at hcount
  -- the class on each side of `cq` is the part of `A` before / after `q`
  have hline : ∀ q ∈ W, #(lineSet p c q d)
      ≤ 2 * min #(A.filter fun x => r x < r q) #(A.filter fun x => r q < r x) := by
    intro q hq
    have hqc : q ≠ c := Finset.ne_of_mem_erase hq
    have h1 := card_lineSet_le hp hinj hqc.symm d (s := 1) one_ne_zero
    have h2 := card_lineSet_le hp hinj hqc.symm d (s := -1) (by decide)
    have s1 : side p c q d 1 ⊆ A.filter fun x => r x < r q := by
      intro k hk
      obtain ⟨hkc, hks⟩ := Finset.mem_filter.1 hk
      have hk_c : k ≠ c := by
        rintro rfl; rw [oangle_self_right, Real.Angle.sign_zero] at hks; exact absurd hks (by decide)
      have hk_q : k ≠ q := by
        rintro rfl; rw [oangle_self_left_right, Real.Angle.sign_zero] at hks; exact absurd hks (by decide)
      refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hk_c, hkc⟩, ?_⟩
      rcases lt_trichotomy (r k) (r q) with h | h | h
      · exact h
      · exact absurd (hr h) hk_q
      · rw [sign_neg_one_of_rank hrank hqc hk_c h] at hks; exact absurd hks (by decide)
    have s2 : side p c q d (-1) ⊆ A.filter fun x => r q < r x := by
      intro k hk
      obtain ⟨hkc, hks⟩ := Finset.mem_filter.1 hk
      have hk_c : k ≠ c := by
        rintro rfl; rw [oangle_self_right, Real.Angle.sign_zero] at hks; exact absurd hks (by decide)
      have hk_q : k ≠ q := by
        rintro rfl; rw [oangle_self_left_right, Real.Angle.sign_zero] at hks; exact absurd hks (by decide)
      refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hk_c, hkc⟩, ?_⟩
      rcases lt_trichotomy (r k) (r q) with h | h | h
      · rw [hrank q k hqc hk_c h] at hks; exact absurd hks (by decide)
      · exact absurd (hr h) hk_q
      · exact h
    have h3 := Finset.card_le_card s1
    have h4 := Finset.card_le_card s2
    omega
  -- every pencil pair in the class is mirrored across some line `cq`, `q ≠ c`
  have hcover : ((pencilPairs p (p c)).filter fun x => dist (p c) (p x.1) = d)
      ⊆ W.biUnion fun q => lineSet p c q d := by
    intro x hx
    obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
    have h2 : #(apexSet p x.1 x.2) = 2 := (Finset.mem_filter.1 hxP).2.1
    obtain ⟨q, hq, hqc⟩ := Finset.exists_mem_ne (by omega : 1 < #(apexSet p x.1 x.2)) c
    exact Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨hqc, Finset.mem_univ q⟩,
      Finset.mem_filter.2 ⟨hxP, hxd, hq⟩⟩
  have hsum := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hs2 : ∑ q ∈ W, #(lineSet p c q d)
      ≤ ∑ q ∈ W, 2 * min #(A.filter fun x => r x < r q) #(A.filter fun x => r q < r x) :=
    Finset.sum_le_sum hline
  rw [← Finset.mul_sum] at hs2
  omega

end Erdos982
