import Mathlib
import Erdos982.Pencil
import Erdos982.PencilGeom

/-!
# Erdős problem 982: a non-vertex pencil is bounded by its two largest classes (Lemma 4, geometric form)

For a point `O` that is not a vertex, group the vertices into distance classes `cls p O d` (vertices at distance `d`
from `O`). Then the pencil at `O` satisfies `#(pencilPairs p O) ≤ (n/2)(a₁ + a₂)`, i.e. `L(O) ≤ (n/4)(a₁ + a₂)`,
where `a₁ ≥ a₂` are the two largest class sizes. This is the step Theorems A and B use for non-vertex centres.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable [Fact (Module.finrank ℝ V = 2)]

/-- The distance class of `O` at distance `d`. -/
noncomputable def cls (p : Fin n → P) (O : P) (d : ℝ) : Finset (Fin n) :=
  univ.filter fun k => dist O (p k) = d

/-- The distances from `O` to the vertices. -/
noncomputable def dists (p : Fin n → P) (O : P) : Finset ℝ := univ.image fun k => dist O (p k)

theorem classAt_eq_cls (p : Fin n → P) (O : P) (j : Fin n) :
    classAt p O j = cls p O (dist O (p j)) := by
  ext k
  simp only [classAt, cls, Finset.mem_filter, Finset.mem_univ, true_and]
  exact eq_comm

/-- Regroup a sum over vertices by distance classes. -/
theorem sum_classAt_regroup (p : Fin n → P) (O : P) (F : ℕ → ℝ) :
    ∑ j, F (#(classAt p O j)) = ∑ d ∈ dists p O, (#(cls p O d) : ℝ) * F (#(cls p O d)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n))) (t := dists p O)
      (g := fun k => dist O (p k)) (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_congr rfl (fun k hk => by
        rw [classAt_eq_cls, show dist O (p k) = d from (Finset.mem_filter.1 hk).2] :
        ∀ k ∈ univ.filter (fun k => dist O (p k) = d), F (#(classAt p O k)) = F (#(cls p O d)))]
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The class sizes add up to `n`. -/
theorem sum_cls_card (p : Fin n → P) (O : P) : ∑ d ∈ dists p O, (#(cls p O d) : ℝ) = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := dists p O)
    (f := fun k => dist O (p k))
    (fun k hk => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hk)))
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h2 : ∑ d ∈ dists p O, #(cls p O d) = n := h.symm
  exact_mod_cast h2

include V in
/-- **Lemma 4 (non-vertex centre), geometric form.** `#(pencilPairs p O) = 2 L(O) ≤ (n/2)(a₁ + a₂)`. -/
theorem pencil_le_top_two {p : Fin n → P} (hinj : Function.Injective p) {O : P} (hO : ∀ i, p i ≠ O)
    {d₁ d₂ : ℝ} (hd₁ : d₁ ∈ dists p O) (h21 : #(cls p O d₂) ≤ #(cls p O d₁))
    (hle : ∀ d ∈ dists p O, d ≠ d₁ → #(cls p O d) ≤ #(cls p O d₂)) :
    (#(pencilPairs p O) : ℝ) ≤ n / 2 * (#(cls p O d₁) + #(cls p O d₂)) := by
  have h1 := two_mul_card_pencilPairs_le_sum_min hinj hO
  have h1' : (2 * #(pencilPairs p O) : ℝ) ≤ ∑ j, ((min n (2 * (#(classAt p O j) - 1)) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2 : ∀ j, ((min n (2 * (#(classAt p O j) - 1)) : ℕ) : ℝ) ≤
      2 * min ((n : ℝ) / 2) (#(classAt p O j) : ℝ) := by
    intro j
    have ha : ((min n (2 * (#(classAt p O j) - 1)) : ℕ) : ℝ) ≤ n := by
      exact_mod_cast Nat.min_le_left _ _
    have hb : ((min n (2 * (#(classAt p O j) - 1)) : ℕ) : ℝ) ≤ 2 * (#(classAt p O j) : ℝ) := by
      have : min n (2 * (#(classAt p O j) - 1)) ≤ 2 * #(classAt p O j) :=
        (Nat.min_le_right _ _).trans (by omega)
      exact_mod_cast this
    rcases min_cases ((n : ℝ) / 2) (#(classAt p O j) : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith
  have h3 : (2 * #(pencilPairs p O) : ℝ) ≤ ∑ j, 2 * min ((n : ℝ) / 2) (#(classAt p O j) : ℝ) :=
    h1'.trans (Finset.sum_le_sum fun j _ => h2 j)
  have h6 := sum_classAt_regroup p O (fun a => 2 * min ((n : ℝ) / 2) (a : ℝ))
  rw [h6] at h3
  have h4 := lemma4_nonvertex (dists p O) (fun d => (#(cls p O d) : ℝ)) n hd₁
    (fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast h21)
    (fun d hd hne => by exact_mod_cast hle d hd hne)
    (le_of_eq (sum_cls_card p O))
  have h5 : ∑ d ∈ dists p O, (#(cls p O d) : ℝ) * (2 * min ((n : ℝ) / 2) (#(cls p O d) : ℝ)) =
      2 * ∑ d ∈ dists p O, (#(cls p O d) : ℝ) * min ((n : ℝ) / 2) (#(cls p O d) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  linarith

end Erdos982
