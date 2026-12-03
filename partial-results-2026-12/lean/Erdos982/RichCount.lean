import Mathlib
import Erdos982.RichCircles
import Erdos982.LemmaA

/-!
# From `m s ≤ n + m² − m` to an actual cap (statement audit, 20 Nov 2026)

`rich_circles` and `rich_rotation_centres` give `#C * s ≤ n + #C² − #C`, which by itself does not
bound `#C` (it holds again for large `#C`). Applying it to a subfamily of size `m₀` does: if
`n + m₀² < m₀ (s + 1)` then `#C < m₀`.

* `card_lt_of_subfamily` — the abstract subfamily step.
* `rich_circles_card_lt`, `few_rich_circles` — circles through `≥ ε n` vertices: fewer than `m₀`
  whenever `m₀ ε > 2` and `m₀² ≤ n`. With `m₀ = ⌊2/ε⌋ + 1` this is "at most `2/ε` rich circles"
  for `n ≥ (2/ε + 1)²`.
* `rich_rotation_centres_card_lt`, `few_rich_rotation_centres` — the same for centres of rotations
  by a fixed angle mapping `≥ ε n` vertices onto vertices (Lemma C, no hypotheses beyond
  convexity).
-/

open Finset

namespace Erdos982

/-- **Subfamily step.** If every subfamily `D ⊆ C` satisfies `#D * s ≤ n + #D * #D - #D`, and
`n + m₀² < m₀ s + m₀`, then `#C < m₀`. -/
theorem card_lt_of_subfamily {α : Type*} (C : Finset α) (n s m₀ : ℕ)
    (hfam : ∀ D ⊆ C, #D * s ≤ n + #D * #D - #D) (hm : n + m₀ * m₀ < m₀ * s + m₀) :
    #C < m₀ := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq h
  have h1 := hfam D hDC
  rw [hD] at h1
  have hB := Nat.le_mul_self m₀
  generalize m₀ * m₀ = B at *
  generalize m₀ * s = A at *
  omega

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

include V in
theorem rich_circles_card_lt (p : Fin n → P) (hinj : Function.Injective p) (C : Finset (P × ℝ))
    (s m₀ : ℕ) (hs : ∀ c ∈ C, s ≤ #(onCircle p c)) (hm : n + m₀ * m₀ < m₀ * s + m₀) :
    #C < m₀ :=
  card_lt_of_subfamily C n s m₀
    (fun D hD => rich_circles p hinj D s (fun c hc => hs c (hD hc))) hm

/-- The real-number step shared by both applications: `m₀ ε > 2`, `m₀² ≤ n` and
`s ≥ ε n` give `n + m₀² < m₀ s + m₀`. -/
theorem key_ineq {n m₀ s : ℕ} {ε : ℝ} (hm : 2 < m₀ * ε) (hn : m₀ * m₀ ≤ n)
    (hs : ε * n ≤ s) : n + m₀ * m₀ < m₀ * s + m₀ := by
  have hm0 : (0 : ℝ) < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hm; linarith
    · exact_mod_cast h
  have hn0 : (0 : ℝ) < n := by
    have : 1 ≤ m₀ := by exact_mod_cast hm0
    have : 1 ≤ n := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hn
    exact_mod_cast this
  have hnR : ((m₀ * m₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hnR
  have h1 : (m₀ : ℝ) * (ε * n) ≤ m₀ * s := mul_le_mul_of_nonneg_left hs hm0.le
  have h2 : 2 * (n : ℝ) < (m₀ * ε) * n := by nlinarith
  have : (n : ℝ) + m₀ * m₀ < m₀ * s + m₀ := by nlinarith
  exact_mod_cast this

include V in
/-- **Few rich circles, explicit.** Circles through at least `ε n` vertices number fewer than
`m₀` whenever `m₀ ε > 2` and `m₀² ≤ n`. -/
theorem few_rich_circles (p : Fin n → P) (hinj : Function.Injective p) (C : Finset (P × ℝ))
    {ε : ℝ} (m₀ : ℕ) (hm : 2 < m₀ * ε) (hn : m₀ * m₀ ≤ n)
    (hs : ∀ c ∈ C, ε * n ≤ #(onCircle p c)) : #C < m₀ := by
  apply rich_circles_card_lt p hinj C ⌈ε * n⌉₊ m₀ (fun c hc => Nat.ceil_le.2 (hs c hc))
  exact key_ineq hm hn (Nat.le_ceil _)

variable [Module.Oriented ℝ V (Fin 2)]

theorem rich_rotation_centres_card_lt (o : Orientation ℝ V (Fin 2)) {p : Fin n → P}
    (hp : IsConvexPolygon p) (hinj : Function.Injective p) {θ : Real.Angle} (hθ : θ ≠ 0)
    (C : Finset P) (t m₀ : ℕ) (ht : ∀ O ∈ C, t ≤ #(imgIdx p (rotAbout o θ O)))
    (hm : n + m₀ * m₀ < m₀ * t + m₀) : #C < m₀ :=
  card_lt_of_subfamily C n t m₀
    (fun D hD => rich_rotation_centres_convex o hp hinj hθ D t (fun O hO => ht O (hD hO))) hm

/-- **Few rich rotation centres, explicit (Lemma C).** For a fixed angle `θ ≠ 0`, centres of
rotations mapping at least `ε n` vertices onto vertices number fewer than `m₀` whenever
`m₀ ε > 2` and `m₀² ≤ n`. -/
theorem few_rich_rotation_centres (o : Orientation ℝ V (Fin 2)) {p : Fin n → P}
    (hp : IsConvexPolygon p) (hinj : Function.Injective p) {θ : Real.Angle} (hθ : θ ≠ 0)
    (C : Finset P) {ε : ℝ} (m₀ : ℕ) (hm : 2 < m₀ * ε) (hn : m₀ * m₀ ≤ n)
    (ht : ∀ O ∈ C, ε * n ≤ #(imgIdx p (rotAbout o θ O))) : #C < m₀ := by
  apply rich_rotation_centres_card_lt o hp hinj hθ C ⌈ε * n⌉₊ m₀
    (fun O hO => Nat.ceil_le.2 (ht O hO))
  exact key_ineq hm hn (Nat.le_ceil _)

end Erdos982
