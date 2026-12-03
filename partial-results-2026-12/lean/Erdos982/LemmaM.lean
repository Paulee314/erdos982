import Mathlib
import Erdos982.RichCircles

/-!
# Lemma M: medium circles carry few incidences (20 Nov 2026)

Fable (job 20261120-233418-6548ce), checked by Claude. No convexity is used.

* `family_incidences_le`: if sets `A i ⊆ U` (`i ∈ I`) each have `≥ K` elements, pairwise meet in `≤ 2`
  elements, and `4 |U| ≤ K²`, then `∑ |A i| ≤ 2 |U|`.
* `medium_circles`: the same for distinct circles through vertices of an injective `p : Fin n → P`:
  circles with `≥ K ≥ 2√n` vertices have at most `2n` vertex–circle incidences in total.

Proof: with `d(x)` the number of sets containing `x`, `S = ∑ d`, `∑ d(d-1) ≤ 2m(m-1)`, Cauchy–Schwarz
`S² ≤ |U| ∑ d²`, and `mK ≤ S`; then `S² ≤ |U|(S + 2S²/K²) ≤ |U| S + S²/2`.
Consequence: pairs on circles with between `2√n` and `εn` vertices number at most `εn²`.
-/

open Finset

namespace Erdos982

section Comb
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem family_incidences_le (U : Finset α) (I : Finset ι) (A : ι → Finset α) (K : ℕ)
    (hA : ∀ i ∈ I, A i ⊆ U) (hs : ∀ i ∈ I, K ≤ #(A i))
    (h2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(A i ∩ A j) ≤ 2) (hK : 4 * #U ≤ K * K) :
    ∑ i ∈ I, #(A i) ≤ 2 * #U := by
  set S := ∑ i ∈ I, #(A i) with hS
  set N := #U
  set m := #I
  -- S = ∑ d, ∑ (d² - d) ≤ 2(m² - m)
  have hSd : S = ∑ x ∈ U, mult I A x := sum_card_eq_sum_mult U I A hA
  have hoff : ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) ≤ 2 * (m * m - m) := by
    calc ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) ≤ ∑ _p ∈ I.offDiag, 2 :=
          Finset.sum_le_sum fun p hp => by
            obtain ⟨ha, hb', hc⟩ := Finset.mem_offDiag.1 hp
            exact h2 p.1 ha p.2 hb' hc
      _ = 2 * (m * m - m) := by rw [Finset.sum_const, Finset.offDiag_card, smul_eq_mul, mul_comm]
  rw [sum_inter_eq_sum_mult U I A hA] at hoff
  -- ∑ d² ≤ S + 2 m²
  have hQ : ∑ x ∈ U, mult I A x * mult I A x ≤ S + 2 * (m * m) := by
    have e : ∑ x ∈ U, mult I A x * mult I A x =
        ∑ x ∈ U, (mult I A x * mult I A x - mult I A x) + ∑ x ∈ U, mult I A x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := Nat.le_mul_self (mult I A x)
      omega
    rw [e, ← hSd]
    have : 2 * (m * m - m) ≤ 2 * (m * m) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
    omega
  -- Cauchy–Schwarz
  have hCS : S * S ≤ N * (S + 2 * (m * m)) := by
    have h := sq_sum_le_card_mul_sum_sq (s := U) (f := fun x => mult I A x)
    rw [← hSd] at h
    have h' : S * S ≤ N * ∑ x ∈ U, mult I A x * mult I A x := by
      simpa [sq] using h
    exact h'.trans (Nat.mul_le_mul_left N hQ)
  have hmK : m * K ≤ S := by
    have := Finset.card_nsmul_le_sum I (fun i => #(A i)) K hs
    simpa [smul_eq_mul] using this
  -- real-number finish
  have hCS' : (S : ℝ) * S ≤ N * (S + 2 * (m * m)) := by exact_mod_cast hCS
  have hmK' : (m : ℝ) * K ≤ S := by exact_mod_cast hmK
  have hK' : 4 * (N : ℝ) ≤ K * K := by exact_mod_cast hK
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  -- (mK)² ≤ S², so 2N m² K² ≤ 2N S²
  have hsq : ((m : ℝ) * K) * (m * K) ≤ S * S := mul_self_le_mul_self (by positivity) hmK'
  -- S²K² ≤ N S K² + 2N m² K² ≤ N S K² + 2N S² ≤ N S K² + S²K²/2
  have key : (S : ℝ) * S * (K * K) ≤ 2 * N * S * (K * K) := by
    have a1 : (S : ℝ) * S * (K * K) ≤ N * S * (K * K) + 2 * N * ((m * K) * (m * K)) := by
      nlinarith [mul_le_mul_of_nonneg_right hCS' (mul_self_nonneg (K : ℝ))]
    have a2 : 2 * (N : ℝ) * ((m * K) * (m * K)) ≤ 2 * N * (S * S) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have a3 : 2 * (N : ℝ) * (S * S) * 2 ≤ (K * K) * (S * S) := by
      nlinarith [mul_le_mul_of_nonneg_right hK' (mul_self_nonneg (S : ℝ))]
    nlinarith
  have goal : (S : ℝ) ≤ 2 * N := by
    rcases eq_or_lt_of_le hS0 with h0 | hpos
    · rw [← h0]; positivity
    rcases eq_or_lt_of_le hK0 with hk | hkpos
    · -- K = 0 forces N = 0, and then S ≤ 0 by Cauchy–Schwarz
      rw [← hk] at hK'
      have hN : (N : ℝ) = 0 := by linarith
      rw [hN] at hCS'
      nlinarith
    · have hKK : (0 : ℝ) < K * K := mul_pos hkpos hkpos
      have : (S : ℝ) * S ≤ 2 * N * S := le_of_mul_le_mul_right (by nlinarith) hKK
      nlinarith
  exact_mod_cast goal

end Comb

section Geom
variable {V P : Type*} {n : ℕ}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable [Fact (Module.finrank ℝ V = 2)]

include V in
/-- **Lemma M.** Distinct circles each through at least `K` vertices, with `4n ≤ K²`, have at most
`2n` vertex–circle incidences in total. -/
theorem medium_circles (p : Fin n → P) (hinj : Function.Injective p) (C : Finset (P × ℝ)) (K : ℕ)
    (hs : ∀ c ∈ C, K ≤ #(onCircle p c)) (hK : 4 * n ≤ K * K) :
    ∑ c ∈ C, #(onCircle p c) ≤ 2 * n := by
  classical
  have := family_incidences_le (univ : Finset (Fin n)) C (onCircle p) K
    (fun _ _ => Finset.subset_univ _) hs
    (fun c _ d _ hcd => card_onCircle_inter_le p hinj hcd) (by simpa using hK)
  simpa using this

end Geom

end Erdos982
