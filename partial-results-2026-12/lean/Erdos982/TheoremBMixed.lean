import Mathlib
import Erdos982.TheoremBVertex

/-!
# Erdős problem 982: Theorem B with mixed centres

`C₁` is a set of points that are not vertices, `C₂` a set of vertices, `k = #C₁ + #C₂`.
The kite pairs whose mirror line passes through a point of `C₁` or a vertex of `C₂` number at most
`(n/3)(n + 4k² - 2k)` (unordered; the statement counts ordered pairs, so `2 (n/3)`).

Proof: union bound over all `k` pencils; a non-vertex pencil is at most `(n/2)(a₁ + a₂)` and a
vertex pencil at most `2((n - 1)/3)(a₁ + a₂)` (ordered), both `≤ 2 (n/3)(a₁ + a₂)`; the `2k`
top-two classes lie on `2k` pairwise different circles (a vertex is never a non-vertex centre), so
one second-Bonferroni step bounds their total size by `n + (2k)² - 2k`.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]
  {p : Fin n → P}

open Classical in
/-- **Theorem B, mixed centres.** -/
theorem theoremB_mixed (hp : IsConvexPolygon p) (hinj : Function.Injective p) (C₁ : Finset P)
    (hC : ∀ O ∈ C₁, ∀ i, p i ≠ O) (C₂ : Finset (Fin n)) :
    (#((twoApexPairs p).filter fun x => (∃ O ∈ C₁, dist O (p x.1) = dist O (p x.2)) ∨
        ∃ c ∈ C₂, dist (p c) (p x.1) = dist (p c) (p x.2)) : ℝ) ≤
      2 * ((n : ℝ) / 3) * (n + 4 * (((#C₁ + #C₂ : ℕ) : ℝ) * ((#C₁ + #C₂ : ℕ) : ℝ))
        - 2 * ((#C₁ + #C₂ : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [twoApexPairs]
  choose f₁ f₂ hf₁ hne hle21 hle using fun O => exists_top_two p O hn
  choose g₁ g₂ hg₁ hgne hgle21 hgle using fun c => exists_top_two_vertex p c
  -- union bound over all pencils
  have hsub : ((twoApexPairs p).filter fun x => (∃ O ∈ C₁, dist O (p x.1) = dist O (p x.2)) ∨
        ∃ c ∈ C₂, dist (p c) (p x.1) = dist (p c) (p x.2)) ⊆
      C₁.biUnion (pencilPairs p) ∪ C₂.biUnion (fun c => pencilPairs p (p c)) := by
    intro x hx
    obtain ⟨hx1, h⟩ := Finset.mem_filter.1 hx
    rw [twoApexPairs, Finset.mem_filter] at hx1
    rcases h with ⟨O, hO, hd⟩ | ⟨c, hc, hd⟩
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨O, hO, Finset.mem_filter.2 ⟨hx1.1, hx1.2, hd⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨hx1.1, hx1.2, hd⟩⟩)
  have h1 : (#((twoApexPairs p).filter fun x => (∃ O ∈ C₁, dist O (p x.1) = dist O (p x.2)) ∨
        ∃ c ∈ C₂, dist (p c) (p x.1) = dist (p c) (p x.2)) : ℝ) ≤
      ∑ O ∈ C₁, (#(pencilPairs p O) : ℝ) + ∑ c ∈ C₂, (#(pencilPairs p (p c)) : ℝ) := by
    have h0 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h' := Finset.card_biUnion_le (s := C₁) (t := pencilPairs p)
    have h'' := Finset.card_biUnion_le (s := C₂) (t := fun c => pencilPairs p (p c))
    exact_mod_cast h0.trans (add_le_add h' h'')
  -- each pencil, with the common factor `2 (n/3)`
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2₁ : ∀ O ∈ C₁, (#(pencilPairs p O) : ℝ) ≤
      2 * ((n : ℝ) / 3) * (#(cls p O (f₁ O)) + #(cls p O (f₂ O))) := fun O hO =>
    (pencil_le_top_two hinj (hC O hO) (hf₁ O) (hle21 O) (hle O)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2₂ : ∀ c ∈ C₂, (#(pencilPairs p (p c)) : ℝ) ≤
      2 * ((n : ℝ) / 3) * (#((cls p (p c) (g₁ c)).erase c) + #((cls p (p c) (g₂ c)).erase c)) :=
    fun c _ => (pencil_vertex_le hp hinj c (hg₁ c) (hgle21 c) (hgle c)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  -- the 2k top-two classes and their circles
  let A : (P ⊕ Fin n) × Bool → Finset (Fin n) := fun x =>
    Sum.elim (fun O => cls p O (if x.2 then f₁ O else f₂ O))
      (fun c => (cls p (p c) (if x.2 then g₁ c else g₂ c)).erase c) x.1
  let circ : (P ⊕ Fin n) × Bool → P × ℝ := fun x =>
    Sum.elim (fun O => (O, if x.2 then f₁ O else f₂ O))
      (fun c => (p c, if x.2 then g₁ c else g₂ c)) x.1
  let I : Finset ((P ⊕ Fin n) × Bool) := (C₁.disjSum C₂) ×ˢ univ
  have hAsub : ∀ x, A x ⊆ onCircle p (circ x) := by
    rintro ⟨O | c, b⟩
    · show cls p O (if b then f₁ O else f₂ O) ⊆ onCircle p (O, if b then f₁ O else f₂ O)
      rw [cls_eq_onCircle]
    · show (cls p (p c) (if b then g₁ c else g₂ c)).erase c ⊆
        onCircle p (p c, if b then g₁ c else g₂ c)
      rw [cls_eq_onCircle]
      exact Finset.erase_subset _ _
  have hcirc : ∀ x ∈ I, ∀ y ∈ I, circ x = circ y → x = y := by
    rintro ⟨O | c, b⟩ hx ⟨O' | c', b'⟩ hy h
    · have hO : O = O' := congrArg Prod.fst h
      subst hO
      have hr : (if b then f₁ O else f₂ O) = (if b' then f₁ O else f₂ O) := congrArg Prod.snd h
      cases b <;> cases b' <;> simp at hr ⊢ <;>
        first | exact hne O hr | exact hne O hr.symm
    · exfalso
      have hO : O ∈ C₁ := by simpa [I] using hx
      exact hC O hO c' (congrArg Prod.fst h).symm
    · exfalso
      have hO' : O' ∈ C₁ := by simpa [I] using hy
      exact hC O' hO' c (congrArg Prod.fst h)
    · have hc : c = c' := hinj (congrArg Prod.fst h)
      subst hc
      have hr : (if b then g₁ c else g₂ c) = (if b' then g₁ c else g₂ c) := congrArg Prod.snd h
      cases b <;> cases b' <;> simp at hr ⊢ <;>
        first | exact hgne c hr | exact hgne c hr.symm
  have hb := bonferroni (univ : Finset (Fin n)) I A (fun _ _ => Finset.subset_univ _)
  have hint : ∑ q ∈ I.offDiag, #(A q.1 ∩ A q.2) ≤ 2 * (#I * #I - #I) := by
    calc ∑ q ∈ I.offDiag, #(A q.1 ∩ A q.2) ≤ ∑ _q ∈ I.offDiag, 2 := by
          apply Finset.sum_le_sum
          intro q hq
          obtain ⟨hq1, hq2, hne'⟩ := Finset.mem_offDiag.1 hq
          exact le_trans (Finset.card_le_card (Finset.inter_subset_inter (hAsub q.1) (hAsub q.2)))
            (card_onCircle_inter_le p hinj (fun h => hne' (hcirc q.1 hq1 q.2 hq2 h)))
      _ = 2 * (#I * #I - #I) := by rw [Finset.sum_const, Finset.offDiag_card, smul_eq_mul, mul_comm]
  have hI : #I = 2 * (#C₁ + #C₂) := by
    simp [I, Finset.card_product, Finset.card_disjSum, mul_comm]
  have hsumI : ∑ x ∈ I, #(A x) =
      ∑ O ∈ C₁, (#(cls p O (f₁ O)) + #(cls p O (f₂ O))) +
      ∑ c ∈ C₂, (#((cls p (p c) (g₁ c)).erase c) + #((cls p (p c) (g₂ c)).erase c)) := by
    rw [Finset.sum_product, Finset.sum_disjSum]
    congr 1
  have hII : #I * #I = 4 * ((#C₁ + #C₂) * (#C₁ + #C₂)) := by rw [hI]; ring
  have h4 := Nat.le_mul_self #I
  rw [hsumI, Finset.card_univ, Fintype.card_fin] at hb
  have hSnat : ∑ O ∈ C₁, (#(cls p O (f₁ O)) + #(cls p O (f₂ O))) +
      ∑ c ∈ C₂, (#((cls p (p c) (g₁ c)).erase c) + #((cls p (p c) (g₂ c)).erase c)) +
      2 * (#C₁ + #C₂) ≤ n + 4 * ((#C₁ + #C₂) * (#C₁ + #C₂)) := by
    omega
  have hS : ∑ O ∈ C₁, ((#(cls p O (f₁ O)) : ℝ) + #(cls p O (f₂ O))) +
      ∑ c ∈ C₂, ((#((cls p (p c) (g₁ c)).erase c) : ℝ) + #((cls p (p c) (g₂ c)).erase c)) +
      2 * ((#C₁ + #C₂ : ℕ) : ℝ) ≤
        n + 4 * (((#C₁ + #C₂ : ℕ) : ℝ) * ((#C₁ + #C₂ : ℕ) : ℝ)) := by
    exact_mod_cast hSnat
  have h3₁ : ∑ O ∈ C₁, (#(pencilPairs p O) : ℝ) ≤ 2 * ((n : ℝ) / 3) *
      ∑ O ∈ C₁, ((#(cls p O (f₁ O)) : ℝ) + #(cls p O (f₂ O))) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum h2₁
  have h3₂ : ∑ c ∈ C₂, (#(pencilPairs p (p c)) : ℝ) ≤ 2 * ((n : ℝ) / 3) *
      ∑ c ∈ C₂, ((#((cls p (p c) (g₁ c)).erase c) : ℝ) + #((cls p (p c) (g₂ c)).erase c)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum h2₂
  have hk0 : (0 : ℝ) ≤ 2 * ((n : ℝ) / 3) := by positivity
  have hfin := mul_le_mul_of_nonneg_left (show
      ∑ O ∈ C₁, ((#(cls p O (f₁ O)) : ℝ) + #(cls p O (f₂ O))) +
      ∑ c ∈ C₂, ((#((cls p (p c) (g₁ c)).erase c) : ℝ) + #((cls p (p c) (g₂ c)).erase c)) ≤
        n + 4 * (((#C₁ + #C₂ : ℕ) : ℝ) * ((#C₁ + #C₂ : ℕ) : ℝ)) - 2 * ((#C₁ + #C₂ : ℕ) : ℝ)
      by linarith) hk0
  rw [mul_add] at hfin
  linarith

end Erdos982
