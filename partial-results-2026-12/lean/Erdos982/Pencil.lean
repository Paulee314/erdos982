import Mathlib

/-!
# Erdős problem 982: arithmetic of the pencil lemmas

The pencil lemmas of the project note bound the load `L` of the mirror lines through one point `O`
in terms of the sizes `a i` of the distance classes of `O`:

* centre not a vertex (Lemma 2): `2 L ≤ ∑ a i * min (n/2) (a i)`;
* centre a vertex (Lemma 3): `L ≤ ∑ min (a i ^ 2 / 2) (a i * (2 n - a i) / 4)`.

Lemma 4 turns these into bounds by the two largest classes. This file proves that arithmetic step
for real class sizes: `i₁` is a largest class, `a i₂` bounds every other class, `∑ a i ≤ n`.

* `lemma4_nonvertex`: `∑ a i * min (n/2) (a i) ≤ (n/2) (a i₁ + a i₂)`, so `L ≤ (n/4)(a₁ + a₂)`.
* `lemma4_vertex`: `∑ min (a i ^ 2 / 2) (a i * (2 n - a i) / 4) ≤ (n/3) (a i₁ + a i₂)`.

The geometric Lemmas 2 and 3 themselves are NOT formalised here.
-/

open Finset

namespace Erdos982

variable {ι : Type*} [DecidableEq ι]

/-- Split off the largest class: if every other weight is at most `κ * a i₂ * a i`, then
`∑ w ≤ w i₁ + κ * a i₂ * (n - a i₁)`. -/
theorem sum_le_of_largest (s : Finset ι) (a w : ι → ℝ) (n κ : ℝ) {i₁ i₂ : ι} (h₁ : i₁ ∈ s)
    (hκ : 0 ≤ κ) (h2 : 0 ≤ a i₂) (hsum : ∑ i ∈ s, a i ≤ n)
    (hw : ∀ i ∈ s, i ≠ i₁ → w i ≤ κ * a i₂ * a i) :
    ∑ i ∈ s, w i ≤ w i₁ + κ * a i₂ * (n - a i₁) := by
  rw [← Finset.add_sum_erase s w h₁]
  have h3 : ∑ i ∈ s.erase i₁, w i ≤ κ * a i₂ * ∑ i ∈ s.erase i₁, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      hw i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have h5 : ∑ i ∈ s.erase i₁, a i = ∑ i ∈ s, a i - a i₁ := Finset.sum_erase_eq_sub h₁
  rw [h5] at h3
  have h4 : κ * a i₂ * (∑ i ∈ s, a i - a i₁) ≤ κ * a i₂ * (n - a i₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hκ h2)
  linarith

/-- **Lemma 4, centre not a vertex (arithmetic step).** -/
theorem lemma4_nonvertex (s : Finset ι) (a : ι → ℝ) (n : ℝ) {i₁ i₂ : ι} (h₁ : i₁ ∈ s)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h2 : 0 ≤ a i₂) (h21 : a i₂ ≤ a i₁)
    (hle : ∀ i ∈ s, i ≠ i₁ → a i ≤ a i₂) (hsum : ∑ i ∈ s, a i ≤ n) :
    ∑ i ∈ s, a i * min (n / 2) (a i) ≤ n / 2 * (a i₁ + a i₂) := by
  have hw : ∀ i ∈ s, i ≠ i₁ → a i * min (n / 2) (a i) ≤ 1 * a i₂ * a i := by
    intro i hi hne
    have h5 : min (n / 2) (a i) ≤ a i₂ := (min_le_right _ _).trans (hle i hi hne)
    have h6 := mul_le_mul_of_nonneg_left h5 (h0 i hi)
    linarith
  have h6 := sum_le_of_largest s a (fun i => a i * min (n / 2) (a i)) n 1 h₁ zero_le_one h2 hsum hw
  have h7 : a i₁ * min (n / 2) (a i₁) + 1 * a i₂ * (n - a i₁) ≤ n / 2 * (a i₁ + a i₂) := by
    rcases le_total (a i₁) (n / 2) with h | h
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h21)]
    · rw [min_eq_left h]
      nlinarith [mul_nonneg h2 (sub_nonneg.2 h)]
  exact h6.trans h7

/-- **Lemma 4, centre a vertex (arithmetic step).** -/
theorem lemma4_vertex (s : Finset ι) (a : ι → ℝ) (n : ℝ) {i₁ i₂ : ι} (h₁ : i₁ ∈ s)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h2 : 0 ≤ a i₂) (h21 : a i₂ ≤ a i₁)
    (hle : ∀ i ∈ s, i ≠ i₁ → a i ≤ a i₂) (hsum : ∑ i ∈ s, a i ≤ n) :
    ∑ i ∈ s, min (a i ^ 2 / 2) (a i * (2 * n - a i) / 4) ≤ n / 3 * (a i₁ + a i₂) := by
  have hn : 0 ≤ n :=
    (h0 i₁ h₁).trans ((Finset.single_le_sum (fun i hi => h0 i hi) h₁).trans hsum)
  have hw : ∀ i ∈ s, i ≠ i₁ →
      min (a i ^ 2 / 2) (a i * (2 * n - a i) / 4) ≤ 1 / 2 * a i₂ * a i := by
    intro i hi hne
    have h5 := mul_le_mul_of_nonneg_left (hle i hi hne) (h0 i hi)
    have h6 : a i ^ 2 / 2 ≤ 1 / 2 * a i₂ * a i := by nlinarith
    exact (min_le_left _ _).trans h6
  have h6 := sum_le_of_largest s a (fun i => min (a i ^ 2 / 2) (a i * (2 * n - a i) / 4)) n (1 / 2)
    h₁ (by norm_num) h2 hsum hw
  have h7 : min (a i₁ ^ 2 / 2) (a i₁ * (2 * n - a i₁) / 4) + 1 / 2 * a i₂ * (n - a i₁)
      ≤ n / 3 * (a i₁ + a i₂) := by
    rcases le_total (a i₁) (2 * n / 3) with h | h
    · have h8 := min_le_left (a i₁ ^ 2 / 2) (a i₁ * (2 * n - a i₁) / 4)
      nlinarith [mul_nonneg (sub_nonneg.2 h21) (sub_nonneg.2 h), mul_nonneg h2 hn]
    · have h8 := min_le_right (a i₁ ^ 2 / 2) (a i₁ * (2 * n - a i₁) / 4)
      nlinarith [mul_nonneg (h0 i₁ h₁) (sub_nonneg.2 h), mul_nonneg h2 (sub_nonneg.2 h),
        mul_nonneg h2 hn]
  exact h6.trans h7

end Erdos982
