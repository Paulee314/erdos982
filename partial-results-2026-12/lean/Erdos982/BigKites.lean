import Mathlib
import Erdos982.TheoremBMixed

/-!
# Erdős problem 982: the BIG kites of the rich-circle split

For a finite set `R` of circles (centre, radius), a kite pair `{x, y}` is BIG (for `R`) when both
`x` and `y` lie on a common circle of `R`. Then the circle's centre is equidistant from `x` and `y`,
so the kite's mirror line passes through it. Splitting the centres into vertices and non-vertices
and applying `theoremB_mixed`:

* `big_kites`: ordered BIG kite pairs `≤ 2 (n/3)(n + 4 m² - 2 m)` with `m = #R`, i.e. BIG kites
  `≤ (n/3)(n + 4 m² - 2 m)`.

With `R` the rich circles (each through `≥ ε n` vertices), `rich_circles` bounds `m` by a constant
depending only on `ε` (for `n` large), so BIG `≤ n²/3 + O_ε(n)`.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]
  {p : Fin n → P}

open Classical in
/-- **BIG kites.** Ordered kite pairs with both endpoints on a common circle of `R`:
at most `2 (n/3)(n + 4 m² - 2 m)`, `m = #R`. -/
theorem big_kites (hp : IsConvexPolygon p) (hinj : Function.Injective p) (R : Finset (P × ℝ)) :
    (#((twoApexPairs p).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ) ≤
      2 * ((n : ℝ) / 3) * (n + 4 * ((#R : ℝ) * #R) - 2 * #R) := by
  set Z : Finset P := R.image Prod.fst with hZ
  set C₁ : Finset P := Z.filter (fun O => ∀ i, p i ≠ O) with hC₁
  set C₂ : Finset (Fin n) := univ.filter (fun c => p c ∈ Z) with hC₂
  have hC : ∀ O ∈ C₁, ∀ i, p i ≠ O := fun O hO => (Finset.mem_filter.1 hO).2
  have hmain := theoremB_mixed hp hinj C₁ hC C₂
  -- BIG pairs are among the pairs whose mirror line meets a centre
  have hsub : ((twoApexPairs p).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) ⊆
      ((twoApexPairs p).filter fun x => (∃ O ∈ C₁, dist O (p x.1) = dist O (p x.2)) ∨
        ∃ c ∈ C₂, dist (p c) (p x.1) = dist (p c) (p x.2)) := by
    intro x hx
    obtain ⟨hx1, c, hc, h1, h2⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hx1, ?_⟩
    have heq : dist c.1 (p x.1) = dist c.1 (p x.2) := by
      have h1' := (Finset.mem_filter.1 h1).2
      have h2' := (Finset.mem_filter.1 h2).2
      rw [dist_comm, h1', dist_comm, h2']
    have hcZ : c.1 ∈ Z := Finset.mem_image_of_mem _ hc
    by_cases hv : ∀ i, p i ≠ c.1
    · exact Or.inl ⟨c.1, Finset.mem_filter.2 ⟨hcZ, hv⟩, heq⟩
    · push Not at hv
      obtain ⟨i, hi⟩ := hv
      refine Or.inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hi]; exact hcZ⟩, ?_⟩
      rw [hi]; exact heq
  -- at most `#R` centres
  have hk : #C₁ + #C₂ ≤ #R := by
    have hsplit : #C₁ + #(Z.filter fun O => ¬∀ i, p i ≠ O) = #Z :=
      Finset.card_filter_add_card_filter_not (s := Z) (fun O => ∀ i, p i ≠ O)
    have hC₂le : #C₂ ≤ #(Z.filter fun O => ¬∀ i, p i ≠ O) := by
      apply Finset.card_le_card_of_injOn (fun c => p c)
      · intro c hc
        have hc' := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hc', fun h => h c rfl⟩)
      · intro a _ b _ h
        exact hinj h
    have hZR : #Z ≤ #R := Finset.card_image_le
    omega
  -- the bound is monotone in the number of centres
  have hmono : (n : ℝ) + 4 * (((#C₁ + #C₂ : ℕ) : ℝ) * ((#C₁ + #C₂ : ℕ) : ℝ)) - 2 * ((#C₁ + #C₂ : ℕ) : ℝ)
      ≤ n + 4 * ((#R : ℝ) * #R) - 2 * #R := by
    have hkR : ((#C₁ + #C₂ : ℕ) : ℝ) ≤ #R := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ ((#C₁ + #C₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos #R with h0 | hpos
    · have : #C₁ + #C₂ = 0 := by omega
      rw [this, h0]
    · have hR1 : (1 : ℝ) ≤ #R := by exact_mod_cast hpos
      nlinarith [mul_nonneg (sub_nonneg.2 hkR)
        (show (0 : ℝ) ≤ 4 * #R + 4 * ((#C₁ + #C₂ : ℕ) : ℝ) - 2 by linarith)]
  have hcard := Finset.card_le_card hsub
  have hcardR : (#((twoApexPairs p).filter fun x => ∃ c ∈ R, x.1 ∈ onCircle p c ∧ x.2 ∈ onCircle p c) : ℝ)
      ≤ #((twoApexPairs p).filter fun x => (∃ O ∈ C₁, dist O (p x.1) = dist O (p x.2)) ∨
        ∃ c ∈ C₂, dist (p c) (p x.1) = dist (p c) (p x.2)) := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) ≤ 2 * ((n : ℝ) / 3) := by positivity
  calc _ ≤ _ := hcardR
    _ ≤ _ := hmain
    _ ≤ 2 * ((n : ℝ) / 3) * (n + 4 * ((#R : ℝ) * #R) - 2 * #R) :=
        mul_le_mul_of_nonneg_left hmono hn0

end Erdos982
