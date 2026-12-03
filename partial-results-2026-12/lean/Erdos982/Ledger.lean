import Erdos982.Counting

/-!
# Erdős problem 982: the surplus ledger

Pure counting, like `Counting.lean`. For a point `p i` split the other `n - 1` points into classes by
their distance to `p i`. Write `s₁` for the number of classes of size one (`oneOffSet`) and
`L = ∑ (size - 2)` over the classes of size at least three (`surplus`; natural subtraction makes the
smaller classes contribute zero). Then, exactly,

* `ledger`: `(n - 1) + s₁ = 2 K + L`, where `K = #(distSet p i)`;
* `surplus_bound`: `n - 1 ≤ 2 K + L`;
* `exists_vertex_surplus`: for any set `H` of indices that is not everything, some `i ∉ H` has
  `(n - h)(n - 1) ≤ 2 (n - h) K_i + ∑_{j ∉ H} L_j`. So a bound `o(n²)` on the total surplus outside
  `H` gives a vertex with `n/2 - o(n)` distinct distances;
* `two_mul_card_distSet_ge`: if no three other points are equidistant from `p i` then
  `n - 1 ≤ 2 K` (Erdős's original observation).
-/

open Finset

namespace Erdos982

section Fiber

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- `m + [m = 1] = 2 + (m - 2)` for a positive natural number `m`. -/
theorem ledger_pointwise (m : ℕ) (hm : 1 ≤ m) : m + (if m = 1 then 1 else 0) = 2 + (m - 2) := by
  split_ifs with h <;> omega

/-- Fibre form of the ledger: the number of elements plus the number of fibres of size one equals
twice the number of fibres plus the total of `(size - 2)` over the fibres. -/
theorem card_add_singletons (s : Finset α) (f : α → β) :
    #s + #((s.image f).filter fun b => #(s.filter fun a => f a = b) = 1)
      = 2 * #(s.image f) + ∑ b ∈ s.image f, (#(s.filter fun a => f a = b) - 2) := by
  have h1 : #s = ∑ b ∈ s.image f, #(s.filter fun a => f a = b) :=
    Finset.card_eq_sum_card_fiberwise fun a ha =>
      Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_coe.1 ha))
  have h3 : ∀ b ∈ s.image f,
      #(s.filter fun a => f a = b) + (if #(s.filter fun a => f a = b) = 1 then 1 else 0)
        = 2 + (#(s.filter fun a => f a = b) - 2) := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 hb
    exact ledger_pointwise _ (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩⟩)
  calc #s + #((s.image f).filter fun b => #(s.filter fun a => f a = b) = 1)
      = ∑ b ∈ s.image f, #(s.filter fun a => f a = b)
          + ∑ b ∈ s.image f, (if #(s.filter fun a => f a = b) = 1 then 1 else 0) := by
        rw [← h1, Finset.card_filter]
    _ = ∑ b ∈ s.image f, (2 + (#(s.filter fun a => f a = b) - 2)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl h3
    _ = 2 * #(s.image f) + ∑ b ∈ s.image f, (#(s.filter fun a => f a = b) - 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]

end Fiber

section Points

variable {X : Type*} [Dist X] {n : ℕ}

/-- The distances from `p i` that occur exactly once. -/
noncomputable def oneOffSet (p : Fin n → X) (i : Fin n) : Finset ℝ :=
  (distSet p i).filter fun r => #((univ.erase i).filter fun j => dist (p i) (p j) = r) = 1

/-- The surplus at `p i`: over the distances `r` from `p i`, the number of points at distance `r`
minus two (zero when at most two points are at distance `r`). -/
noncomputable def surplus (p : Fin n → X) (i : Fin n) : ℕ :=
  ∑ r ∈ distSet p i, (#((univ.erase i).filter fun j => dist (p i) (p j) = r) - 2)

/-- **The ledger.** `(n - 1) + s₁ = 2 K + L` at every point. -/
theorem ledger (p : Fin n → X) (i : Fin n) :
    (n - 1) + #(oneOffSet p i) = 2 * #(distSet p i) + surplus p i := by
  have h := card_add_singletons (univ.erase i) fun j => dist (p i) (p j)
  have hc : #((univ : Finset (Fin n)).erase i) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hc] at h
  exact h

/-- `n - 1 ≤ 2 K + L`: a point with surplus `L` sees at least `(n - 1 - L)/2` distances. -/
theorem surplus_bound (p : Fin n → X) (i : Fin n) :
    n - 1 ≤ 2 * #(distSet p i) + surplus p i := by
  have h := ledger p i
  omega

/-- If no three other points are equidistant from `p i`, the surplus at `p i` is zero. -/
theorem surplus_eq_zero (p : Fin n → X) (i : Fin n)
    (h : ∀ r, #((univ.erase i).filter fun j => dist (p i) (p j) = r) ≤ 2) : surplus p i = 0 := by
  unfold surplus
  apply Finset.sum_eq_zero
  intro r _
  have := h r
  omega

/-- Erdős's observation: a point with no three other points equidistant from it sees at least
`(n - 1)/2` distinct distances. -/
theorem two_mul_card_distSet_ge (p : Fin n → X) (i : Fin n)
    (h : ∀ r, #((univ.erase i).filter fun j => dist (p i) (p j) = r) ≤ 2) :
    n - 1 ≤ 2 * #(distSet p i) := by
  have h1 := surplus_bound p i
  rw [surplus_eq_zero p i h] at h1
  exact h1

/-- **Surplus reduction with a set `H` left out.** If `H` is not everything, some point outside `H`
sees `K` distinct distances with `(n - h)(n - 1) ≤ 2 (n - h) K + ∑_{j ∉ H} L_j`, `h = #H`. -/
theorem exists_vertex_surplus (p : Fin n → X) (H : Finset (Fin n)) (hH : (Hᶜ).Nonempty) :
    ∃ i, i ∉ H ∧ (n - #H) * (n - 1) ≤
      2 * (n - #H) * #(distSet p i) + ∑ j ∈ Hᶜ, surplus p j := by
  obtain ⟨i, hiH, hi⟩ := Finset.exists_max_image Hᶜ (fun j => #(distSet p j)) hH
  refine ⟨i, Finset.mem_compl.1 hiH, ?_⟩
  have hc : #(Hᶜ) = n - #H := by rw [Finset.card_compl, Fintype.card_fin]
  have h1 : ∑ _j ∈ Hᶜ, (n - 1) ≤ ∑ j ∈ Hᶜ, (2 * #(distSet p j) + surplus p j) :=
    Finset.sum_le_sum fun j _ => surplus_bound p j
  have h2 : ∑ j ∈ Hᶜ, #(distSet p j) ≤ (n - #H) * #(distSet p i) := by
    have h := Finset.sum_le_card_nsmul Hᶜ (fun j => #(distSet p j)) #(distSet p i)
      fun j hj => hi j hj
    rwa [hc, smul_eq_mul] at h
  rw [Finset.sum_const, hc, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  calc (n - #H) * (n - 1) ≤ 2 * ∑ j ∈ Hᶜ, #(distSet p j) + ∑ j ∈ Hᶜ, surplus p j := h1
    _ ≤ 2 * ((n - #H) * #(distSet p i)) + ∑ j ∈ Hᶜ, surplus p j :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) _
    _ = 2 * (n - #H) * #(distSet p i) + ∑ j ∈ Hᶜ, surplus p j := by ring

end Points

end Erdos982
