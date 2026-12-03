import Mathlib

/-!
# Erdős problem 982: the reflection step of Lemma 3 (centre at a vertex)

If `c` and `q` are both equidistant from `x ≠ y`, then `x` and `y` lie strictly on opposite sides of
the line `cq` (when neither lies on it): the oriented angles `∡ q c x` and `∡ q c y` have opposite
signs.

* `oangle_sign_eq_sign_areaForm`: the sign of an oriented angle is the sign of the area form.
* `areaForm_eq_neg_of_inner_eq`: `‖X‖ = ‖Y‖`, `⟪u, X⟫ = ⟪u, Y⟫`, `X ≠ Y` give `ω u Y = -ω u X`.
* `oangle_sign_eq_neg_of_dist_eq`: `(∡ q c y).sign = -(∡ q c x).sign`.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

theorem oangle_sign_eq_sign_areaForm (o : Orientation ℝ V (Fin 2)) (x y : V) :
    (o.oangle x y).sign = SignType.sign (o.areaForm x y) := by
  have him : (o.kahler x y).im = o.areaForm x y := by simp [o.kahler_apply_apply]
  have hs : (o.oangle x y).sign = SignType.sign ((o.kahler x y).im / ‖o.kahler x y‖) := by
    rw [Orientation.oangle, Real.Angle.sign, Real.Angle.sin_coe, Complex.sin_arg]
  rw [hs, him]
  rcases (norm_nonneg (o.kahler x y)).eq_or_lt with h | h
  · have hk : o.kahler x y = 0 := norm_eq_zero.1 h.symm
    have h0 : o.areaForm x y = 0 := by rw [← him, hk, Complex.zero_im]
    simp [h0]
  · rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 h), mul_one]

theorem areaForm_eq_neg_of_inner_eq (o : Orientation ℝ V (Fin 2)) {u X Y : V} (hn : ‖X‖ = ‖Y‖)
    (hi : inner ℝ u X = inner ℝ u Y) (hXY : X ≠ Y) : o.areaForm u Y = -o.areaForm u X := by
  have h1 := o.inner_sq_add_areaForm_sq u X
  have h2 := o.inner_sq_add_areaForm_sq u Y
  rw [hi, hn] at h1
  have hsq : o.areaForm u X ^ 2 = o.areaForm u Y ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · -- equal area forms: then `u = 0`, and both vanish
    have hv1 : inner ℝ u (X - Y) = 0 := by rw [inner_sub_right, hi, sub_self]
    have hv2 : o.areaForm u (X - Y) = 0 := by rw [map_sub, h, sub_self]
    have h3 := o.inner_sq_add_areaForm_sq u (X - Y)
    rw [hv1, hv2] at h3
    have hv : X - Y ≠ 0 := sub_ne_zero.2 hXY
    have hvn : ‖X - Y‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hu : ‖u‖ = 0 := by
      by_contra hu
      have : ‖u‖ ^ 2 * ‖X - Y‖ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hvn)
      exact this (by linarith)
    have hu0 : u = 0 := norm_eq_zero.1 hu
    subst hu0
    simp
  · linarith

variable [Module.Oriented ℝ V (Fin 2)]

/-- **Reflection step.** If `c` and `q` are both equidistant from `x ≠ y`, the oriented angles
`∡ q c x` and `∡ q c y` have opposite signs: `x` and `y` are on opposite sides of the line `cq`. -/
theorem oangle_sign_eq_neg_of_dist_eq {c q x y : P} (hc : dist c x = dist c y)
    (hq : dist q x = dist q y) (hxy : x ≠ y) : (∡ q c y).sign = -(∡ q c x).sign := by
  have hX : ‖x -ᵥ c‖ = ‖y -ᵥ c‖ := by
    rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, dist_comm x, dist_comm y]; exact hc
  have hQ : ‖(x -ᵥ c) - (q -ᵥ c)‖ = ‖(y -ᵥ c) - (q -ᵥ c)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V,
      ← dist_eq_norm_vsub V, dist_comm x, dist_comm y]; exact hq
  have hi : inner ℝ (q -ᵥ c) (x -ᵥ c) = inner ℝ (q -ᵥ c) (y -ᵥ c) := by
    have e1 := norm_sub_sq_real (x -ᵥ c) (q -ᵥ c)
    have e2 := norm_sub_sq_real (y -ᵥ c) (q -ᵥ c)
    rw [hQ, hX] at e1
    rw [real_inner_comm (x -ᵥ c) (q -ᵥ c), real_inner_comm (y -ᵥ c) (q -ᵥ c)]
    linarith
  have hne : x -ᵥ c ≠ y -ᵥ c := fun h => hxy (vsub_left_cancel h)
  simp only [EuclideanGeometry.oangle]
  rw [oangle_sign_eq_sign_areaForm, oangle_sign_eq_sign_areaForm,
    areaForm_eq_neg_of_inner_eq _ hX hi hne, Left.sign_neg]

end Erdos982
