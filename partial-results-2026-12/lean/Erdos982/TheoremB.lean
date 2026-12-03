import Mathlib
import Erdos982.RichCircles
import Erdos982.PencilClasses

/-!
# Erdős problem 982: Theorem B for centres that are not vertices

If `C` is a set of `k` points, none of them a vertex, the kite pairs whose mirror line passes through a point of `C`
number at most `(n/4)(n + 4k² − 2k)` (unordered; the statement counts ordered pairs, so `n/2`).

Proof: union bound over the pencils at the points of `C`; each pencil is at most `(n/2)(a₁ + a₂)` (ordered) by
`pencil_le_top_two`; the `2k` top-two classes are circles, any two of them distinct, so the second Bonferroni
inequality bounds their total size by `n + (2k)² − 2k`.  (Fable's Theorem B has `n + 4k(k−1)`: same-centre classes are
disjoint, which we do not use; the leading term is the same.)
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable [Fact (Module.finrank ℝ V = 2)]

theorem cls_eq_onCircle (p : Fin n → P) (O : P) (d : ℝ) : cls p O d = onCircle p (O, d) := by
  ext k
  simp only [cls, onCircle, Finset.mem_filter, Finset.mem_univ, true_and, dist_comm]

/-- The two largest distance classes of `O` (the second may be empty), with distinct radii. -/
theorem exists_top_two (p : Fin n → P) (O : P) (hn : 0 < n) :
    ∃ d₁ d₂ : ℝ, d₁ ∈ dists p O ∧ d₂ ≠ d₁ ∧ #(cls p O d₂) ≤ #(cls p O d₁) ∧
      ∀ d ∈ dists p O, d ≠ d₁ → #(cls p O d) ≤ #(cls p O d₂) := by
  have hne : (dists p O).Nonempty :=
    ⟨_, Finset.mem_image_of_mem (fun k => dist O (p k)) (Finset.mem_univ ⟨0, hn⟩)⟩
  obtain ⟨d₁, hd₁, hmax⟩ := Finset.exists_max_image (dists p O) (fun d => #(cls p O d)) hne
  by_cases h2 : ((dists p O).erase d₁).Nonempty
  · obtain ⟨d₂, hd₂, hmax2⟩ :=
      Finset.exists_max_image ((dists p O).erase d₁) (fun d => #(cls p O d)) h2
    exact ⟨d₁, d₂, hd₁, Finset.ne_of_mem_erase hd₂, hmax d₂ (Finset.mem_of_mem_erase hd₂),
      fun d hd hne' => hmax2 d (Finset.mem_erase.2 ⟨hne', hd⟩)⟩
  · have hempty : cls p O (d₁ + 1) = ∅ := by
      ext k
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hk
      apply h2
      refine ⟨d₁ + 1, Finset.mem_erase.2 ⟨(lt_add_one d₁).ne', ?_⟩⟩
      rw [← hk]
      exact Finset.mem_image_of_mem (fun k => dist O (p k)) (Finset.mem_univ k)
    refine ⟨d₁, d₁ + 1, hd₁, (lt_add_one d₁).ne', ?_, ?_⟩
    · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · intro d hd hne'
      exact absurd ⟨d, Finset.mem_erase.2 ⟨hne', hd⟩⟩ h2

include V in
open Classical in
/-- **Theorem B, non-vertex centres.** Ordered kite pairs whose mirror line meets `C` (no point of `C` a vertex):
at most `(n/2)(n + 4k² − 2k)` with `k = #C`, i.e. at most `(n/4)(n + 4k² − 2k)` kites. -/
theorem theoremB_nonvertex {p : Fin n → P} (hinj : Function.Injective p) (C : Finset P)
    (hC : ∀ O ∈ C, ∀ i, p i ≠ O) :
    (#((twoApexPairs p).filter fun x => ∃ O ∈ C, dist O (p x.1) = dist O (p x.2)) : ℝ) ≤
      n / 2 * (n + 4 * #C * #C - 2 * #C) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [twoApexPairs]
  choose f₁ f₂ hf₁ hne hle21 hle using fun O => exists_top_two p O hn
  -- union bound over the pencils
  have hsub : ((twoApexPairs p).filter fun x => ∃ O ∈ C, dist O (p x.1) = dist O (p x.2)) ⊆
      C.biUnion (pencilPairs p) := by
    intro x hx
    obtain ⟨hx1, O, hO, hd⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_biUnion.2 ⟨O, hO, ?_⟩
    rw [twoApexPairs, Finset.mem_filter] at hx1
    exact Finset.mem_filter.2 ⟨hx1.1, hx1.2, hd⟩
  have h1 : (#((twoApexPairs p).filter fun x => ∃ O ∈ C, dist O (p x.1) = dist O (p x.2)) : ℝ) ≤
      ∑ O ∈ C, (#(pencilPairs p O) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- each pencil
  have h2 : ∀ O ∈ C, (#(pencilPairs p O) : ℝ) ≤ n / 2 * (#(cls p O (f₁ O)) + #(cls p O (f₂ O))) :=
    fun O hO => pencil_le_top_two hinj (hC O hO) (hf₁ O) (hle21 O) (hle O)
  -- the 2k top-two classes: second Bonferroni inequality
  let A : P × Bool → Finset (Fin n) := fun x => cls p x.1 (if x.2 then f₁ x.1 else f₂ x.1)
  let I : Finset (P × Bool) := C ×ˢ univ
  have hb := bonferroni (univ : Finset (Fin n)) I A (fun _ _ => Finset.subset_univ _)
  have hint : ∑ q ∈ I.offDiag, #(A q.1 ∩ A q.2) ≤ 2 * (#I * #I - #I) := by
    calc ∑ q ∈ I.offDiag, #(A q.1 ∩ A q.2) ≤ ∑ _q ∈ I.offDiag, 2 := by
          apply Finset.sum_le_sum
          rintro ⟨⟨O, b⟩, ⟨O', b'⟩⟩ hq
          obtain ⟨-, -, hne'⟩ := Finset.mem_offDiag.1 hq
          show #(cls p O (if b then f₁ O else f₂ O) ∩ cls p O' (if b' then f₁ O' else f₂ O')) ≤ 2
          rw [cls_eq_onCircle, cls_eq_onCircle]
          apply card_onCircle_inter_le p hinj
          intro heq
          apply hne'
          have hO : O = O' := congrArg Prod.fst heq
          subst hO
          have hr := congrArg Prod.snd heq
          cases b <;> cases b' <;> (try simp at hr) <;>
            first | rfl | exact absurd hr (hne O) | exact absurd hr.symm (hne O)
      _ = 2 * (#I * #I - #I) := by rw [Finset.sum_const, Finset.offDiag_card, smul_eq_mul, mul_comm]
  have hI : #I = 2 * #C := by simp [I, Finset.card_product, mul_comm]
  have hsumI : ∑ x ∈ I, #(A x) = ∑ O ∈ C, (#(cls p O (f₁ O)) + #(cls p O (f₂ O))) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [Fintype.sum_bool]
    simp [A]
  have hII : #I * #I = 4 * (#C * #C) := by rw [hI]; ring
  have h4 := Nat.le_mul_self #I
  rw [hsumI, Finset.card_univ, Fintype.card_fin] at hb
  have hSnat : (∑ O ∈ C, (#(cls p O (f₁ O)) + #(cls p O (f₂ O)))) + 2 * #C ≤ n + 4 * (#C * #C) := by
    omega
  have hS : (∑ O ∈ C, ((#(cls p O (f₁ O)) : ℝ) + #(cls p O (f₂ O)))) + 2 * #C ≤ n + 4 * (#C * #C) := by
    exact_mod_cast hSnat
  have h3 : ∑ O ∈ C, (#(pencilPairs p O) : ℝ) ≤
      n / 2 * ∑ O ∈ C, ((#(cls p O (f₁ O)) : ℝ) + #(cls p O (f₂ O))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h2
  have hn0 : (0 : ℝ) ≤ n / 2 := by positivity
  calc _ ≤ ∑ O ∈ C, (#(pencilPairs p O) : ℝ) := h1
    _ ≤ n / 2 * ∑ O ∈ C, ((#(cls p O (f₁ O)) : ℝ) + #(cls p O (f₂ O))) := h3
    _ ≤ n / 2 * (n + 4 * #C * #C - 2 * #C) := mul_le_mul_of_nonneg_left (by nlinarith) hn0

end Erdos982
