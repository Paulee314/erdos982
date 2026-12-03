import Mathlib
import Erdos982.LemmaA

/-!
# The two apexes of a kite lie on opposite sides of its chord (21 Nov 2026)

If `a ≠ b` are both equidistant from `x ≠ y` (vertices of a convex polygon), then `a` and `b` lie
strictly on opposite sides of the line `xy` (`apexes_opposite_sides`, oriented-angle form
`apexes_opposite_sides_oangle`). This is the input of the "two circle systems" formulation: each pair
`{x, y}` has at most one apex on each side.

Proof. Put `u = y - x`, `A = a - x`, `B = b - x`. Both apexes lie on the perpendicular bisector, so
`⟪u, A⟫ = ⟪u, B⟫ = ‖u‖²/2`, and in the plane `A = r B + ((1 - r)/2) u` whenever
`ω u A = r · ω u B`. If the apexes were on the same side (or one on the line), then for the nearer
apex `0 ≤ r < 1` (`r = 1` would force `a = b`), so it is the positive combination
`((1-r)/2) x + ((1-r)/2) y + r b` of other vertices, which `LemmaA.no_combo` forbids.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

namespace OppSides

set_option quotPrecheck false in
local notation "ω" =>
  Orientation.areaForm (Module.Oriented.positiveOrientation : Orientation ℝ V (Fin 2))

/-- `no_combo` for either orientation. -/
theorem no_combo_convex {p : Fin n → P} (hp : IsConvexPolygon p) (O : P) {j m₁ m₂ m₃ m₄ : Fin n}
    (h12 : m₁ ≠ m₂) (h1 : m₁ ≠ j) (h2 : m₂ ≠ j) (h3 : m₃ ≠ j) (h4 : m₄ ≠ j)
    {l₁ l₂ l₃ l₄ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃) (hl₄ : 0 ≤ l₄)
    (h : l₁ • ((p m₁ -ᵥ O) - (p j -ᵥ O)) + l₂ • ((p m₂ -ᵥ O) - (p j -ᵥ O)) +
      l₃ • ((p m₃ -ᵥ O) - (p j -ᵥ O)) + l₄ • ((p m₄ -ᵥ O) - (p j -ᵥ O)) = 0) : False := by
  rcases hp with hp | hp
  · exact LemmaA.no_combo hp O h12 h1 h2 h3 h4 hl₁ hl₂ hl₃ hl₄ h
  · refine LemmaA.no_combo hp O (j := -j) (m₁ := -m₁) (m₂ := -m₂) (m₃ := -m₃) (m₄ := -m₄)
      (neg_injective.ne h12) (neg_injective.ne h1) (neg_injective.ne h2) (neg_injective.ne h3)
      (neg_injective.ne h4) hl₁ hl₂ hl₃ hl₄ ?_
    simpa only [neg_neg] using h

/-- Plane algebra: a point of the perpendicular bisector is determined by its signed height. -/
theorem vec_eq {u A B : V} (hu : u ≠ 0) (hA : inner ℝ u A = ‖u‖ ^ 2 / 2)
    (hB : inner ℝ u B = ‖u‖ ^ 2 / 2) {r : ℝ} (hr : ω u A = r * ω u B) :
    A = r • B + ((1 - r) / 2) • u := by
  set v := A - (r • B + ((1 - r) / 2) • u) with hv
  have hi : inner ℝ u v = 0 := by
    rw [hv, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hA, hB]
    ring
  have hw : ω u v = 0 := by
    rw [hv, map_sub, map_add, map_smul, map_smul, Orientation.areaForm_apply_self, hr,
      smul_eq_mul, smul_eq_mul]
    ring
  have h3 := (Module.Oriented.positiveOrientation : Orientation ℝ V (Fin 2)).inner_sq_add_areaForm_sq
    u v
  rw [hi, hw] at h3
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hvn : ‖v‖ = 0 := by
    by_contra hvn
    have : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hun) (pow_ne_zero 2 hvn)
    exact this (by linarith)
  have : v = 0 := norm_eq_zero.1 hvn
  rw [hv, sub_eq_zero] at this
  exact this

/-- The nearer of two same-side apexes would be a positive combination of other vertices. -/
theorem combo_false {p : Fin n → P} (hp : IsConvexPolygon p) {x y a b : Fin n} (hxy : x ≠ y)
    (hxa : x ≠ a) (hya : y ≠ a) (hba : b ≠ a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : p a -ᵥ p x = r • (p b -ᵥ p x) + ((1 - r) / 2) • (p y -ᵥ p x)) : False := by
  refine no_combo_convex hp (p x) (j := a) (m₁ := x) (m₂ := y) (m₃ := b) (m₄ := b) hxy hxa hya
    hba hba (l₁ := (1 - r) / 2) (l₂ := (1 - r) / 2) (l₃ := r) (l₄ := 0) (by linarith)
    (by linarith) hr0 le_rfl ?_
  rw [vsub_self, h]
  module

omit [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] in
theorem inner_of_dist {x y a : P} (ha : dist a x = dist a y) :
    inner ℝ (y -ᵥ x) (a -ᵥ x) = ‖y -ᵥ x‖ ^ 2 / 2 := by
  have e : a -ᵥ y = (a -ᵥ x) - (y -ᵥ x) := (vsub_sub_vsub_cancel_right _ _ _).symm
  have h1 : ‖a -ᵥ x‖ = ‖a -ᵥ y‖ := by
    rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V]; exact ha
  have h2 := norm_sub_sq_real (a -ᵥ x) (y -ᵥ x)
  rw [← e, ← h1] at h2
  rw [real_inner_comm]
  linarith

/-- **Opposite sides.** In a convex polygon, two distinct vertices `a`, `b` both equidistant from
the distinct vertices `x`, `y` lie strictly on opposite sides of the line `xy`. -/
theorem apexes_opposite_sides {p : Fin n → P} (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b)
    (ha : dist (p a) (p x) = dist (p a) (p y)) (hb : dist (p b) (p x) = dist (p b) (p y)) :
    ω (p y -ᵥ p x) (p a -ᵥ p x) * ω (p y -ᵥ p x) (p b -ᵥ p x) < 0 := by
  have hu : p y -ᵥ p x ≠ 0 := fun h => hxy (hinj (vsub_eq_zero_iff_eq.1 h)).symm
  have hA := inner_of_dist ha
  have hB := inner_of_dist hb
  -- an apex is neither endpoint
  have hne : ∀ {c : Fin n}, dist (p c) (p x) = dist (p c) (p y) → x ≠ c ∧ y ≠ c := by
    intro c hc
    constructor
    · rintro rfl
      rw [dist_self] at hc
      exact hxy (hinj (dist_eq_zero.1 hc.symm))
    · rintro rfl
      rw [dist_self] at hc
      exact hxy (hinj (dist_eq_zero.1 hc)).symm
  obtain ⟨hxa, hya⟩ := hne ha
  obtain ⟨hxb, hyb⟩ := hne hb
  by_contra hcon
  rw [not_lt] at hcon
  set αA := ω (p y -ᵥ p x) (p a -ᵥ p x) with hαA
  set αB := ω (p y -ᵥ p x) (p b -ᵥ p x) with hαB
  rcases eq_or_ne αB 0 with hB0 | hB0
  · -- `b` on the line `xy`: it is the midpoint
    have h := vec_eq hu hB hB (r := 0) (by rw [← hαB, hB0, mul_zero])
    exact combo_false hp hxy hxb hyb hab (le_refl 0) one_pos (by simpa using h)
  · set r := αA / αB with hr
    have hrA : αA = r * αB := by rw [hr]; field_simp
    have hr0 : 0 ≤ r := by
      have : r = αA * αB / (αB * αB) := by rw [hr]; field_simp
      rw [this]
      exact div_nonneg hcon (mul_self_nonneg _)
    rcases lt_trichotomy r 1 with h1 | h1 | h1
    · exact combo_false hp hxy hxa hya hab.symm hr0 h1 (vec_eq hu hA hB hrA)
    · have h := vec_eq hu hA hB hrA
      rw [h1, sub_self, zero_div, zero_smul, add_zero, one_smul] at h
      exact hab (hinj (vsub_left_cancel h))
    · have hA0 : αA ≠ 0 := by
        rw [hrA]; exact mul_ne_zero (by linarith) hB0
      have hrB : αB = r⁻¹ * αA := by rw [hrA]; field_simp
      exact combo_false hp hxy hxb hyb hab (inv_nonneg.2 hr0) (inv_lt_one_of_one_lt₀ h1)
        (vec_eq hu hB hA hrB)

/-- Oriented-angle form: `∡ y x a` and `∡ y x b` have opposite (nonzero) signs. -/
theorem apexes_opposite_sides_oangle {p : Fin n → P} (hp : IsConvexPolygon p)
    (hinj : Function.Injective p) {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b)
    (ha : dist (p a) (p x) = dist (p a) (p y)) (hb : dist (p b) (p x) = dist (p b) (p y)) :
    (∡ (p y) (p x) (p a)).sign = -(∡ (p y) (p x) (p b)).sign := by
  have h := apexes_opposite_sides hp hinj hxy hab ha hb
  rw [EuclideanGeometry.oangle, EuclideanGeometry.oangle, oangle_sign_eq_sign_areaForm,
    oangle_sign_eq_sign_areaForm]
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_eq_one_iff.2 h1, sign_eq_neg_one_iff.2 h2]; rfl
  · rw [sign_eq_neg_one_iff.2 h1, sign_eq_one_iff.2 h2]

end OppSides

end Erdos982
