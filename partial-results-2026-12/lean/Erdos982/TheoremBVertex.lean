import Mathlib
import Erdos982.LemmaThree
import Erdos982.TheoremB

/-!
# Erdős problem 982: Lemma 4 and Theorem B for centres at vertices

* `card_pencil_filter_le_sq`: the ordered pencil pairs at a vertex `c` inside a class `A` (without
  `c`) number at most `a²` (both endpoints lie in `A`).
* `card_pencil_eq_sum`, `sum_vcls_card`: regroup the pencil at `c` by distance classes; the class
  sizes without `c` add up to `n - 1`.
* `pencil_vertex_le`: **Lemma 4, vertex centre, geometric form.**
  `#(pencilPairs p (p c)) = 2 L(c) ≤ 2 ((n - 1)/3) (a₁ + a₂)`, i.e. `L(c) ≤ ((n - 1)/3)(a₁ + a₂)`.
* `theoremB_vertex`: **Theorem B, vertex centres.** Ordered kite pairs whose mirror line passes
  through one of `k` chosen vertices: at most `2 ((n - 1)/3)(n + 4k² - 2k)`, i.e. kites at most
  `((n - 1)/3)(n + 4k² - 2k)`.
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]
  {p : Fin n → P}

/-- No pencil pair at a vertex `c` has `c` as an endpoint. -/
theorem pencil_endpoints_ne (hinj : Function.Injective p) {c : Fin n} {x : Fin n × Fin n}
    (hx : x ∈ pencilPairs p (p c)) : x.1 ≠ c ∧ x.2 ≠ c := by
  have h := Finset.mem_filter.1 hx
  have hne := (Finset.mem_offDiag.1 h.1).2.2
  have hd := h.2.2
  constructor
  · intro h1
    apply hne
    rw [h1] at hd ⊢
    rw [dist_self] at hd
    exact hinj (dist_eq_zero.1 hd.symm)
  · intro h2
    apply hne
    rw [h2] at hd ⊢
    rw [dist_self] at hd
    exact (hinj (dist_eq_zero.1 hd)).symm

/-- First term of the min: at most `a²` ordered pairs inside the class. -/
theorem card_pencil_filter_le_sq (hinj : Function.Injective p) (c : Fin n) (d : ℝ) :
    #((pencilPairs p (p c)).filter fun x => dist (p c) (p x.1) = d)
      ≤ #((cls p (p c) d).erase c) * #((cls p (p c) d).erase c) := by
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
  obtain ⟨h1, h2⟩ := pencil_endpoints_ne hinj hxP
  have heq := (Finset.mem_filter.1 hxP).2.2
  refine Finset.mem_product.2 ⟨?_, ?_⟩
  · simp only [cls, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, hxd⟩
  · simp only [cls, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h2, heq.symm.trans hxd⟩

/-- Regroup the pencil at `c` by the distance of the first endpoint. -/
theorem card_pencil_eq_sum (c : Fin n) :
    #(pencilPairs p (p c))
      = ∑ d ∈ dists p (p c), #((pencilPairs p (p c)).filter fun x => dist (p c) (p x.1) = d) :=
  Finset.card_eq_sum_card_fiberwise (s := pencilPairs p (p c)) (t := dists p (p c))
    (f := fun x => dist (p c) (p x.1))
    (fun x _ => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ x.1)))

/-- The class sizes without `c` add up to `n - 1`. -/
theorem sum_vcls_card (c : Fin n) :
    ∑ d ∈ dists p (p c), #((cls p (p c) d).erase c) = n - 1 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)).erase c)
    (t := dists p (p c)) (f := fun k => dist (p c) (p k))
    (fun k _ => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  ext k
  simp only [cls, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]

/-- Per class, real form: `#pairs ≤ 2 min (a²/2) (a (2 (n-1) - a)/4)`. -/
theorem pencil_class_real (hp : IsConvexPolygon p) (hinj : Function.Injective p) (c : Fin n)
    (d : ℝ) :
    (#((pencilPairs p (p c)).filter fun x => dist (p c) (p x.1) = d) : ℝ)
      ≤ 2 * min ((#((cls p (p c) d).erase c) : ℝ) ^ 2 / 2)
          ((#((cls p (p c) d).erase c) : ℝ) * (2 * ((n : ℝ) - 1) - #((cls p (p c) d).erase c)) / 4) := by
  have hsq := card_pencil_filter_le_sq hinj c d
  have h3 := lemma3_class hp hinj c d
  set a := #((cls p (p c) d).erase c) with ha_def
  set F := #((pencilPairs p (p c)).filter fun x => dist (p c) (p x.1) = d) with hF_def
  have ha : a ≤ n - 1 := by
    have := Finset.card_le_card (Finset.erase_subset_erase c (Finset.subset_univ (cls p (p c) d)))
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hn : 1 ≤ n := c.pos
  have hX : (F : ℝ) ≤ 2 * ((a : ℝ) ^ 2 / 2) := by
    have : (F : ℝ) ≤ a * a := by exact_mod_cast hsq
    nlinarith
  have hY : (F : ℝ) ≤ 2 * ((a : ℝ) * (2 * ((n : ℝ) - 1) - a) / 4) := by
    have hA2 : a ≤ 2 * (n - 1) := by omega
    have h3' : ((2 * F : ℕ) : ℝ) ≤ ((a * (2 * (n - 1) - a) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast [Nat.cast_sub hA2, Nat.cast_sub hn] at h3'
    linarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_min hX hY

/-- **Lemma 4, vertex centre, geometric form.** `2 L(c) ≤ 2 ((n - 1)/3)(a₁ + a₂)`. -/
theorem pencil_vertex_le (hp : IsConvexPolygon p) (hinj : Function.Injective p) (c : Fin n)
    {d₁ d₂ : ℝ} (hd₁ : d₁ ∈ dists p (p c))
    (h21 : #((cls p (p c) d₂).erase c) ≤ #((cls p (p c) d₁).erase c))
    (hle : ∀ d ∈ dists p (p c), d ≠ d₁ →
      #((cls p (p c) d).erase c) ≤ #((cls p (p c) d₂).erase c)) :
    (#(pencilPairs p (p c)) : ℝ)
      ≤ 2 * (((n : ℝ) - 1) / 3) * (#((cls p (p c) d₁).erase c) + #((cls p (p c) d₂).erase c)) := by
  have hn : 1 ≤ n := c.pos
  have hsumR : ∑ d ∈ dists p (p c), (#((cls p (p c) d).erase c) : ℝ) ≤ (n : ℝ) - 1 := by
    have h := sum_vcls_card (p := p) c
    have h' : ((∑ d ∈ dists p (p c), #((cls p (p c) d).erase c) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [h]
    push_cast [Nat.cast_sub hn] at h'
    linarith
  have h4 := lemma4_vertex (dists p (p c)) (fun d => (#((cls p (p c) d).erase c) : ℝ))
    ((n : ℝ) - 1) hd₁ (fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast h21)
    (fun d hd hne => by exact_mod_cast hle d hd hne) hsumR
  beta_reduce at h4
  have hF := Finset.sum_le_sum fun d (_ : d ∈ dists p (p c)) => pencil_class_real hp hinj c d
  rw [← Finset.mul_sum] at hF
  have hcast : (#(pencilPairs p (p c)) : ℝ)
      = ∑ d ∈ dists p (p c),
          (#((pencilPairs p (p c)).filter fun x => dist (p c) (p x.1) = d) : ℝ) := by
    rw [card_pencil_eq_sum c, Nat.cast_sum]
  linarith

/-- The two largest classes of the vertex `c` (sizes without `c`), with distinct radii. -/
theorem exists_top_two_vertex (p : Fin n → P) (c : Fin n) :
    ∃ d₁ d₂ : ℝ, d₁ ∈ dists p (p c) ∧ d₂ ≠ d₁ ∧
      #((cls p (p c) d₂).erase c) ≤ #((cls p (p c) d₁).erase c) ∧
      ∀ d ∈ dists p (p c), d ≠ d₁ → #((cls p (p c) d).erase c) ≤ #((cls p (p c) d₂).erase c) := by
  have hne : (dists p (p c)).Nonempty :=
    ⟨_, Finset.mem_image_of_mem (fun k => dist (p c) (p k)) (Finset.mem_univ c)⟩
  obtain ⟨d₁, hd₁, hmax⟩ :=
    Finset.exists_max_image (dists p (p c)) (fun d => #((cls p (p c) d).erase c)) hne
  by_cases h2 : ((dists p (p c)).erase d₁).Nonempty
  · obtain ⟨d₂, hd₂, hmax2⟩ :=
      Finset.exists_max_image ((dists p (p c)).erase d₁) (fun d => #((cls p (p c) d).erase c)) h2
    exact ⟨d₁, d₂, hd₁, Finset.ne_of_mem_erase hd₂, hmax d₂ (Finset.mem_of_mem_erase hd₂),
      fun d hd hne' => hmax2 d (Finset.mem_erase.2 ⟨hne', hd⟩)⟩
  · have hempty : cls p (p c) (d₁ + 1) = ∅ := by
      ext k
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hk
      apply h2
      refine ⟨d₁ + 1, Finset.mem_erase.2 ⟨(lt_add_one d₁).ne', ?_⟩⟩
      rw [← hk]
      exact Finset.mem_image_of_mem (fun k => dist (p c) (p k)) (Finset.mem_univ k)
    refine ⟨d₁, d₁ + 1, hd₁, (lt_add_one d₁).ne', ?_, ?_⟩
    · rw [hempty, Finset.erase_empty, Finset.card_empty]; exact Nat.zero_le _
    · intro d hd hne'
      exact absurd ⟨d, Finset.mem_erase.2 ⟨hne', hd⟩⟩ h2

open Classical in
/-- **Theorem B, vertex centres.** Ordered kite pairs whose mirror line passes through one of the
vertices in `C`: at most `2 ((n - 1)/3)(n + 4k² - 2k)` with `k = #C`, i.e. at most
`((n - 1)/3)(n + 4k² - 2k)` kites. -/
theorem theoremB_vertex (hp : IsConvexPolygon p) (hinj : Function.Injective p) (C : Finset (Fin n)) :
    (#((twoApexPairs p).filter fun x => ∃ c ∈ C, dist (p c) (p x.1) = dist (p c) (p x.2)) : ℝ) ≤
      2 * (((n : ℝ) - 1) / 3) * (n + 4 * #C * #C - 2 * #C) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Finset.eq_empty_of_isEmpty C]
  choose f₁ f₂ hf₁ hne hle21 hle using fun c => exists_top_two_vertex p c
  -- union bound over the pencils
  have hsub : ((twoApexPairs p).filter fun x => ∃ c ∈ C, dist (p c) (p x.1) = dist (p c) (p x.2)) ⊆
      C.biUnion fun c => pencilPairs p (p c) := by
    intro x hx
    obtain ⟨hx1, c, hc, hd⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_biUnion.2 ⟨c, hc, ?_⟩
    rw [twoApexPairs, Finset.mem_filter] at hx1
    exact Finset.mem_filter.2 ⟨hx1.1, hx1.2, hd⟩
  have h1 : (#((twoApexPairs p).filter fun x => ∃ c ∈ C, dist (p c) (p x.1) = dist (p c) (p x.2)) : ℝ)
      ≤ ∑ c ∈ C, (#(pencilPairs p (p c)) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- each pencil
  have h2 : ∀ c ∈ C, (#(pencilPairs p (p c)) : ℝ) ≤ 2 * (((n : ℝ) - 1) / 3) *
      (#((cls p (p c) (f₁ c)).erase c) + #((cls p (p c) (f₂ c)).erase c)) :=
    fun c _ => pencil_vertex_le hp hinj c (hf₁ c) (hle21 c) (hle c)
  -- the 2k top-two classes: second Bonferroni inequality
  let A : Fin n × Bool → Finset (Fin n) :=
    fun x => (cls p (p x.1) (if x.2 then f₁ x.1 else f₂ x.1)).erase x.1
  let I : Finset (Fin n × Bool) := C ×ˢ univ
  have hb := bonferroni (univ : Finset (Fin n)) I A (fun _ _ => Finset.subset_univ _)
  have hint : ∑ q ∈ I.offDiag, #(A q.1 ∩ A q.2) ≤ 2 * (#I * #I - #I) := by
    calc ∑ q ∈ I.offDiag, #(A q.1 ∩ A q.2) ≤ ∑ _q ∈ I.offDiag, 2 := by
          apply Finset.sum_le_sum
          rintro ⟨⟨c, b⟩, ⟨c', b'⟩⟩ hq
          obtain ⟨-, -, hne'⟩ := Finset.mem_offDiag.1 hq
          show #((cls p (p c) (if b then f₁ c else f₂ c)).erase c ∩
            (cls p (p c') (if b' then f₁ c' else f₂ c')).erase c') ≤ 2
          refine le_trans (Finset.card_le_card (Finset.inter_subset_inter
            (Finset.erase_subset _ _) (Finset.erase_subset _ _))) ?_
          rw [cls_eq_onCircle, cls_eq_onCircle]
          apply card_onCircle_inter_le p hinj
          intro heq
          apply hne'
          have hc : c = c' := hinj (congrArg Prod.fst heq)
          subst hc
          have hr := congrArg Prod.snd heq
          cases b <;> cases b' <;> (try simp at hr) <;>
            first | rfl | exact absurd hr (hne c) | exact absurd hr.symm (hne c)
      _ = 2 * (#I * #I - #I) := by rw [Finset.sum_const, Finset.offDiag_card, smul_eq_mul, mul_comm]
  have hI : #I = 2 * #C := by simp [I, Finset.card_product, mul_comm]
  have hsumI : ∑ x ∈ I, #(A x) =
      ∑ c ∈ C, (#((cls p (p c) (f₁ c)).erase c) + #((cls p (p c) (f₂ c)).erase c)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_bool]
    simp [A]
  have hII : #I * #I = 4 * (#C * #C) := by rw [hI]; ring
  have h4 := Nat.le_mul_self #I
  rw [hsumI, Finset.card_univ, Fintype.card_fin] at hb
  have hSnat : (∑ c ∈ C, (#((cls p (p c) (f₁ c)).erase c) + #((cls p (p c) (f₂ c)).erase c)))
      + 2 * #C ≤ n + 4 * (#C * #C) := by
    omega
  have hS : (∑ c ∈ C, ((#((cls p (p c) (f₁ c)).erase c) : ℝ) + #((cls p (p c) (f₂ c)).erase c)))
      + 2 * #C ≤ n + 4 * (#C * #C) := by
    exact_mod_cast hSnat
  have h3 : ∑ c ∈ C, (#(pencilPairs p (p c)) : ℝ) ≤ 2 * (((n : ℝ) - 1) / 3) *
      ∑ c ∈ C, ((#((cls p (p c) (f₁ c)).erase c) : ℝ) + #((cls p (p c) (f₂ c)).erase c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ 2 * (((n : ℝ) - 1) / 3) := by linarith
  calc _ ≤ ∑ c ∈ C, (#(pencilPairs p (p c)) : ℝ) := h1
    _ ≤ 2 * (((n : ℝ) - 1) / 3) *
        ∑ c ∈ C, ((#((cls p (p c) (f₁ c)).erase c) : ℝ) + #((cls p (p c) (f₂ c)).erase c)) := h3
    _ ≤ 2 * (((n : ℝ) - 1) / 3) * (n + 4 * #C * #C - 2 * #C) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hk0

end Erdos982
