import Erdos982.Ledger

/-!
# Erdős problem 982: a stability zone around the circle

Points of the plane (as complex numbers) in the annulus `1 - ε ≤ ‖p‖ ≤ 1 + ε` with pairwise distances at
least `s`. If `8 ε (1 + ε) < s² (1 - ε)` then no point has three others at one distance, so every point
sees at least `(n - 1)/2` distinct distances. Convexity is not used. The tuned two-ring polygons show
that the constant `8` cannot be improved.

* `key_sq`: two vectors `(p₁, q₁)`, `(p₂, q₂)` of the same squared length `R` with `q₁ q₂ ≥ 0` (same side of
  the first axis) satisfy `|v₁ - v₂|⁴ ≤ 4 R (p₁ - p₂)²`.
* `stability_coord`: coordinate form. If `x`, `y` are equidistant from `a`, on the same side of the line
  through the origin and `a`, and all three lie in the annulus, then `(1 - ε) |x - y|² ≤ 8 ε (1 + ε)`.
* `no_three_equidistant`: the statement above for four complex numbers.
* `stability_zone`: for `p : Fin n → ℂ` in the annulus with separation `s`: `n - 1 ≤ 2 #(distSet p i)`.
-/

open Finset

namespace Erdos982

/-- Two plane vectors of the same squared length `R`, on the same side of the first axis. -/
theorem key_sq {p₁ q₁ p₂ q₂ R : ℝ} (h₁ : p₁ ^ 2 + q₁ ^ 2 = R) (h₂ : p₂ ^ 2 + q₂ ^ 2 = R)
    (hq : 0 ≤ q₁ * q₂) :
    ((p₁ - p₂) ^ 2 + (q₁ - q₂) ^ 2) ^ 2 ≤ 4 * R * (p₁ - p₂) ^ 2 := by
  have hM : (p₁ - p₂) ^ 2 + (q₁ - q₂) ^ 2 = 2 * (R - p₁ * p₂ - q₁ * q₂) := by
    linear_combination h₁ + h₂
  have hM0 : 0 ≤ R - p₁ * p₂ - q₁ * q₂ := by
    nlinarith [sq_nonneg (p₁ - p₂), sq_nonneg (q₁ - q₂)]
  have hqq : (q₁ * q₂) ^ 2 = (R - p₁ ^ 2) * (R - p₂ ^ 2) := by
    have e1 : q₁ ^ 2 = R - p₁ ^ 2 := by linarith
    have e2 : q₂ ^ 2 = R - p₂ ^ 2 := by linarith
    rw [mul_pow, e1, e2]
  have hid : (R - p₁ * p₂ - q₁ * q₂) * (R - p₁ * p₂ + q₁ * q₂) = R * (p₁ - p₂) ^ 2 := by
    linear_combination (-1 : ℝ) * hqq
  have hMY : 0 ≤ (R - p₁ * p₂ - q₁ * q₂) * (q₁ * q₂) := mul_nonneg hM0 hq
  rw [hM]
  nlinarith [hid, hMY]

/-- Coordinate form of the stability lemma. -/
theorem stability_coord {a₁ a₂ x₁ x₂ y₁ y₂ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (ha : (1 - ε) ^ 2 ≤ a₁ ^ 2 + a₂ ^ 2) (ha' : a₁ ^ 2 + a₂ ^ 2 ≤ (1 + ε) ^ 2)
    (hx : (1 - ε) ^ 2 ≤ x₁ ^ 2 + x₂ ^ 2) (hx' : x₁ ^ 2 + x₂ ^ 2 ≤ (1 + ε) ^ 2)
    (hy : (1 - ε) ^ 2 ≤ y₁ ^ 2 + y₂ ^ 2) (hy' : y₁ ^ 2 + y₂ ^ 2 ≤ (1 + ε) ^ 2)
    (heq : (x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2 = (y₁ - a₁) ^ 2 + (y₂ - a₂) ^ 2)
    (hside : 0 ≤ (a₁ * (x₂ - a₂) - a₂ * (x₁ - a₁)) * (a₁ * (y₂ - a₂) - a₂ * (y₁ - a₁))) :
    (1 - ε) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ≤ 8 * ε * (1 + ε) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hNpos : 0 < a₁ ^ 2 + a₂ ^ 2 := lt_of_lt_of_le (pow_pos h1ε 2) ha
  have hW0 : 0 ≤ (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by positivity
  have hD0 : 0 ≤ (x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2 := by positivity
  have hD : (x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2 ≤ 4 * (1 + ε) ^ 2 := by
    have e : (x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2
        = 2 * (x₁ ^ 2 + x₂ ^ 2) + 2 * (a₁ ^ 2 + a₂ ^ 2) - ((x₁ + a₁) ^ 2 + (x₂ + a₂) ^ 2) := by ring
    have h0 : 0 ≤ (x₁ + a₁) ^ 2 + (x₂ + a₂) ^ 2 := by positivity
    linarith
  have hS : ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2 ≤ (4 * ε) ^ 2 := by
    have e4 : (1 + ε) ^ 2 - (1 - ε) ^ 2 = 4 * ε := by ring
    have h1 : (x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2) ≤ 4 * ε := by linarith
    have h2 : -(4 * ε) ≤ (x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2) := by linarith
    exact sq_le_sq' h2 h1
  have hk := key_sq (p₁ := a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂)) (q₁ := a₁ * (x₂ - a₂) - a₂ * (x₁ - a₁))
    (p₂ := a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂)) (q₂ := a₁ * (y₂ - a₂) - a₂ * (y₁ - a₁))
    (R := (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2)) (by ring) (by rw [heq]; ring) hside
  have e1 : (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂))) ^ 2
      + (a₁ * (x₂ - a₂) - a₂ * (x₁ - a₁) - (a₁ * (y₂ - a₂) - a₂ * (y₁ - a₁))) ^ 2
      = (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := by ring
  have e2 : 4 * (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂))) ^ 2
      = ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2 := by
    have e3 : 2 * (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂)))
        = (x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2) := by
      linear_combination (-1 : ℝ) * heq
    rw [← e3]; ring
  rw [e1] at hk
  have hk2 : ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2
      ≤ (a₁ ^ 2 + a₂ ^ 2) * (((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2) := by
    calc ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2
        ≤ 4 * ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2))
            * (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂))) ^ 2 := hk
      _ = (a₁ ^ 2 + a₂ ^ 2) * (((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2)
            * (4 * (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂))) ^ 2)) := by ring
      _ = _ := by rw [e2]
  -- cancel one factor N
  have hk3 : (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2
      ≤ ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2 := by
    have h : (a₁ ^ 2 + a₂ ^ 2) * ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2)
        ≤ (a₁ ^ 2 + a₂ ^ 2) * (((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2) := by
      calc (a₁ ^ 2 + a₂ ^ 2) * ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2)
          = ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2 := by ring
        _ ≤ _ := hk2
    exact le_of_mul_le_mul_left h hNpos
  have h3 : (1 - ε) ^ 2 * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2
      ≤ (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h4 : ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2
      ≤ 4 * (1 + ε) ^ 2 * (4 * ε) ^ 2 :=
    calc ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2
        ≤ ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * (4 * ε) ^ 2 := mul_le_mul_of_nonneg_left hS hD0
      _ ≤ 4 * (1 + ε) ^ 2 * (4 * ε) ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
  have h5 : ((1 - ε) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2 ≤ (8 * ε * (1 + ε)) ^ 2 := by
    calc ((1 - ε) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2
        = (1 - ε) ^ 2 * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2 := by ring
      _ ≤ (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2 := h3
      _ ≤ ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2 := hk3
      _ ≤ 4 * (1 + ε) ^ 2 * (4 * ε) ^ 2 := h4
      _ = (8 * ε * (1 + ε)) ^ 2 := by ring
  have h6 : 0 ≤ 8 * ε * (1 + ε) := by positivity
  exact (abs_le_of_sq_le_sq' h5 h6).2

/-- Of three real numbers, two have a non-negative product. -/
theorem exists_mul_nonneg (u v w : ℝ) : 0 ≤ u * v ∨ 0 ≤ u * w ∨ 0 ≤ v * w := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
    rcases le_total 0 w with hw | hw
  · exact Or.inl (mul_nonneg hu hv)
  · exact Or.inl (mul_nonneg hu hv)
  · exact Or.inr (Or.inl (mul_nonneg hu hw))
  · exact Or.inr (Or.inr (by nlinarith [mul_nonneg (neg_nonneg.2 hv) (neg_nonneg.2 hw)]))
  · exact Or.inr (Or.inr (mul_nonneg hv hw))
  · exact Or.inr (Or.inl (by nlinarith [mul_nonneg (neg_nonneg.2 hu) (neg_nonneg.2 hw)]))
  · exact Or.inl (by nlinarith [mul_nonneg (neg_nonneg.2 hu) (neg_nonneg.2 hv)])
  · exact Or.inl (by nlinarith [mul_nonneg (neg_nonneg.2 hu) (neg_nonneg.2 hv)])

theorem sq_dist_complex (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

theorem sq_norm_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- In the annulus, two points equidistant from `a` on the same side of the line `0a` are close. -/
theorem dist_lt_of_same_side {a x y : ℂ} {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs0 : 0 ≤ s)
    (hs : 8 * ε * (1 + ε) < s ^ 2 * (1 - ε))
    (ha : 1 - ε ≤ ‖a‖ ∧ ‖a‖ ≤ 1 + ε) (hx : 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε) (hy : 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1 + ε)
    (heq : dist a x = dist a y)
    (hside : 0 ≤ (a.re * (x.im - a.im) - a.im * (x.re - a.re)) * (a.re * (y.im - a.im) - a.im * (y.re - a.re))) :
    dist x y < s := by
  have h1ε : 0 ≤ 1 - ε := by linarith
  have sqb : ∀ z : ℂ, 1 - ε ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + ε →
      (1 - ε) ^ 2 ≤ z.re ^ 2 + z.im ^ 2 ∧ z.re ^ 2 + z.im ^ 2 ≤ (1 + ε) ^ 2 := by
    intro z hz
    rw [← sq_norm_complex]
    exact ⟨pow_le_pow_left₀ h1ε hz.1 2, pow_le_pow_left₀ (norm_nonneg z) hz.2 2⟩
  have heq' : (x.re - a.re) ^ 2 + (x.im - a.im) ^ 2 = (y.re - a.re) ^ 2 + (y.im - a.im) ^ 2 := by
    have h := congrArg (fun t => t ^ 2) heq
    simp only [sq_dist_complex] at h
    linear_combination h
  have hmain := stability_coord hε0 hε1 (sqb a ha).1 (sqb a ha).2 (sqb x hx).1 (sqb x hx).2
    (sqb y hy).1 (sqb y hy).2 heq' hside
  rw [← sq_dist_complex] at hmain
  by_contra hcon
  push_neg at hcon
  have hsq : s ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ hs0 hcon 2
  nlinarith [mul_le_mul_of_nonneg_left hsq h1ε]

/-- **Stability zone, four points.** In the annulus `1 - ε ≤ ‖p‖ ≤ 1 + ε`, if `x`, `y`, `z` are pairwise
at least `s` apart and `8 ε (1 + ε) < s² (1 - ε)`, they are not all at the same distance from `a`. -/
theorem no_three_equidistant {a x y z : ℂ} {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs0 : 0 ≤ s)
    (hs : 8 * ε * (1 + ε) < s ^ 2 * (1 - ε))
    (ha : 1 - ε ≤ ‖a‖ ∧ ‖a‖ ≤ 1 + ε) (hx : 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε) (hy : 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1 + ε)
    (hz : 1 - ε ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + ε)
    (hxy : s ≤ dist x y) (hxz : s ≤ dist x z) (hyz : s ≤ dist y z) :
    ¬(dist a x = dist a y ∧ dist a y = dist a z) := by
  rintro ⟨h1, h2⟩
  rcases exists_mul_nonneg (a.re * (x.im - a.im) - a.im * (x.re - a.re))
    (a.re * (y.im - a.im) - a.im * (y.re - a.re)) (a.re * (z.im - a.im) - a.im * (z.re - a.re)) with h | h | h
  · exact absurd (dist_lt_of_same_side hε0 hε1 hs0 hs ha hx hy h1 h) (not_lt.2 hxy)
  · exact absurd (dist_lt_of_same_side hε0 hε1 hs0 hs ha hx hz (h1.trans h2) h) (not_lt.2 hxz)
  · exact absurd (dist_lt_of_same_side hε0 hε1 hs0 hs ha hy hz h2 h) (not_lt.2 hyz)

/-- **Stability zone.** Points `p : Fin n → ℂ` in the annulus `1 - ε ≤ ‖p i‖ ≤ 1 + ε`, pairwise at least
`s` apart, with `8 ε (1 + ε) < s² (1 - ε)`: every point sees at least `(n - 1)/2` distinct distances. -/
theorem stability_zone {n : ℕ} (p : Fin n → ℂ) {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs0 : 0 ≤ s)
    (hs : 8 * ε * (1 + ε) < s ^ 2 * (1 - ε))
    (hann : ∀ i, 1 - ε ≤ ‖p i‖ ∧ ‖p i‖ ≤ 1 + ε)
    (hsep : ∀ i j, i ≠ j → s ≤ dist (p i) (p j)) (i : Fin n) :
    n - 1 ≤ 2 * #(distSet p i) := by
  apply two_mul_card_distSet_ge
  intro r
  by_contra hcon
  push_neg at hcon
  obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ := Finset.two_lt_card_iff.1 hcon
  rw [Finset.mem_filter] at hj hk hl
  exact no_three_equidistant hε0 hε1 hs0 hs (hann i) (hann j) (hann k) (hann l)
    (hsep j k hjk) (hsep j l hjl) (hsep k l hkl) ⟨hj.2.trans hk.2.symm, hk.2.trans hl.2.symm⟩

end Erdos982
