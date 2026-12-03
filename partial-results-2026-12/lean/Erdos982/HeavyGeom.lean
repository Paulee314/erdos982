import Mathlib
import Erdos982.LemmaA
import Erdos982.LemmaD

/-!
# Reflections in lines through two points (heavy-axis theorem, geometric part; 21 Nov 2026)

`refl a b` is the reflection in the line `ab`, built by hand: its linear part is
`R u v = (2⟪u,v⟫/‖u‖²) u − v` with `u = b − a`. We prove only what the heavy-axis count needs:

* `kite_refl`: if `x ≠ y` are both equidistant from `a ≠ b`, then `refl a b x = y`;
* `refl_refl`, `dist_refl`, `refl_eq_self_iff` (fixed points are the points of the line);
* `IsDirect`: maps whose differences transform by a map preserving inner products and signed areas;
  `IsDirect.eq`: two direct maps agreeing at two distinct points are equal; compositions of two
  reflections (`isDirect_comp`) and the identity are direct;
* `exists_fixed`: two non-parallel lines meet (the meeting point is fixed by both reflections);
  `comp_translation`: for parallel lines the composition is a translation;
* `axis_eq`: in a convex polygon the reflection in the line through two vertices determines them.
-/

set_option linter.unusedSectionVars false

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

namespace Heavy

set_option quotPrecheck false in
local notation "o₀" => (Module.Oriented.positiveOrientation : Orientation ℝ V (Fin 2))

set_option quotPrecheck false in
local notation "ω" => Orientation.areaForm o₀

/-- Linear part of the reflection in a line with direction `u`. -/
noncomputable def R (u v : V) : V := ((2 * inner ℝ u v) / ‖u‖ ^ 2) • u - v

variable {u : V}

theorem R_sub (u v w : V) : R u (v - w) = R u v - R u w := by
  simp only [R, inner_sub_right, mul_sub, sub_div, sub_smul]; abel

theorem norm_sq_ne (hu : u ≠ 0) : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)

theorem inner_R (hu : u ≠ 0) (v : V) : inner ℝ u (R u v) = inner ℝ u v := by
  have h2 := norm_sq_ne hu
  simp only [R, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem area_R (u v : V) : ω u (R u v) = -ω u v := by
  simp only [R, map_sub, map_smul, Orientation.areaForm_apply_self, smul_zero, zero_sub]

/-- A vector is determined by its inner product and signed area against a nonzero vector. -/
theorem ext_of_inner_area {w a b : V} (hw : w ≠ 0) (hi : inner ℝ w a = inner ℝ w b)
    (ho : ω w a = ω w b) : a = b := by
  have h3 := Orientation.inner_sq_add_areaForm_sq o₀ w (a - b)
  rw [inner_sub_right, hi, sub_self, map_sub, ho, sub_self] at h3
  have h4 : ‖w‖ ^ 2 * ‖a - b‖ ^ 2 = 0 := by rw [← h3]; ring
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h (norm_sq_ne hw)
  · exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h))

theorem R_R (hu : u ≠ 0) (v : V) : R u (R u v) = v :=
  ext_of_inner_area hu (by rw [inner_R hu, inner_R hu]) (by rw [area_R, area_R, neg_neg])

theorem inner_R_R (hu : u ≠ 0) (v w : V) : inner ℝ (R u v) (R u w) = inner ℝ v w := by
  have h1 := Orientation.inner_mul_inner_add_areaForm_mul_areaForm o₀ u (R u v) (R u w)
  have h2 := Orientation.inner_mul_inner_add_areaForm_mul_areaForm o₀ u v w
  rw [inner_R hu, inner_R hu, area_R, area_R, neg_mul_neg, h2] at h1
  exact (mul_left_cancel₀ (norm_sq_ne hu) h1).symm

theorem area_R_R (hu : u ≠ 0) (v w : V) : ω (R u v) (R u w) = -ω v w := by
  have h1 := Orientation.inner_mul_areaForm_sub o₀ u (R u v) (R u w)
  have h2 := Orientation.inner_mul_areaForm_sub o₀ u v w
  rw [inner_R hu, inner_R hu, area_R, area_R] at h1
  have : ‖u‖ ^ 2 * ω (R u v) (R u w) = ‖u‖ ^ 2 * (-ω v w) := by
    rw [← h1]; linear_combination (-1 : ℝ) * h2
  exact mul_left_cancel₀ (norm_sq_ne hu) this

theorem norm_R (hu : u ≠ 0) (v : V) : ‖R u v‖ = ‖v‖ := by
  have h := inner_R_R hu v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem R_eq_self (hu : u ≠ 0) {w : V} (h : ω u w = 0) : R u w = w :=
  ext_of_inner_area hu (inner_R hu w) (by rw [area_R, h, neg_zero])

theorem R_smul_dir (hu : u ≠ 0) {k : ℝ} (hk : k ≠ 0) (v : V) : R (k • u) v = R u v := by
  have h2 := norm_sq_ne hu
  simp only [R, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 1
  congr 1
  field_simp

/-- Reflection in the line through `a` and `b`. -/
noncomputable def refl (a b z : P) : P := R (b -ᵥ a) (z -ᵥ a) +ᵥ a

theorem refl_vsub (a b z x : P) : refl a b z -ᵥ refl a b x = R (b -ᵥ a) (z -ᵥ x) := by
  unfold refl
  rw [vadd_vsub_vadd_cancel_right, ← R_sub, vsub_sub_vsub_cancel_right]

theorem refl_refl {a b : P} (hab : a ≠ b) (z : P) : refl a b (refl a b z) = z := by
  have hu : b -ᵥ a ≠ 0 := vsub_ne_zero.2 hab.symm
  unfold refl
  rw [vadd_vsub, R_R hu, vsub_vadd]

theorem refl_injective {a b : P} (hab : a ≠ b) : Function.Injective (refl a b) := fun z w h => by
  rw [← refl_refl hab z, h, refl_refl hab]

theorem dist_refl {a b : P} (hab : a ≠ b) (z x : P) : dist (refl a b z) (refl a b x) = dist z x := by
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, refl_vsub, norm_R (vsub_ne_zero.2 hab.symm)]

theorem refl_eq_self_iff {a b : P} (hab : a ≠ b) (z : P) :
    refl a b z = z ↔ ω (b -ᵥ a) (z -ᵥ a) = 0 := by
  have hu : b -ᵥ a ≠ 0 := vsub_ne_zero.2 hab.symm
  unfold refl
  rw [eq_comm, eq_vadd_iff_vsub_eq]
  constructor
  · intro h
    have := area_R (b -ᵥ a) (z -ᵥ a)
    rw [← h] at this
    linarith
  · intro h
    exact (R_eq_self hu h).symm

/-- **Kites are mirror images.** If `x ≠ y` are both equidistant from `a ≠ b`, then the reflection
in the line `ab` maps `x` to `y`. -/
theorem kite_refl {a b x y : P} (hab : a ≠ b) (hxy : x ≠ y) (ha : dist a x = dist a y)
    (hb : dist b x = dist b y) : refl a b x = y := by
  have hu : b -ᵥ a ≠ 0 := vsub_ne_zero.2 hab.symm
  have hX : ‖x -ᵥ a‖ = ‖y -ᵥ a‖ := by
    rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, dist_comm x, dist_comm y]; exact ha
  have hXu : ‖(x -ᵥ a) - (b -ᵥ a)‖ = ‖(y -ᵥ a) - (b -ᵥ a)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V,
      ← dist_eq_norm_vsub V, dist_comm x, dist_comm y]; exact hb
  have hi : inner ℝ (b -ᵥ a) (x -ᵥ a) = inner ℝ (b -ᵥ a) (y -ᵥ a) := by
    have e1 := norm_sub_sq_real (x -ᵥ a) (b -ᵥ a)
    have e2 := norm_sub_sq_real (y -ᵥ a) (b -ᵥ a)
    rw [hXu, hX] at e1
    rw [real_inner_comm (x -ᵥ a) (b -ᵥ a), real_inner_comm (y -ᵥ a) (b -ᵥ a)]
    linarith
  have hne : x -ᵥ a ≠ y -ᵥ a := fun h => hxy (vsub_left_cancel h)
  have hω := areaForm_eq_neg_of_inner_eq o₀ hX hi hne
  have key : R (b -ᵥ a) (x -ᵥ a) = y -ᵥ a :=
    ext_of_inner_area hu (by rw [inner_R hu, hi]) (by rw [area_R, hω])
  unfold refl
  rw [key, vsub_vadd]

/-- Direct isometries: differences transform by a map preserving inner products and areas. -/
def IsDirect (f : P → P) : Prop :=
  ∃ L : V → V, (∀ v w, inner ℝ (L v) (L w) = inner ℝ v w) ∧ (∀ v w, ω (L v) (L w) = ω v w) ∧
    ∀ x z, f z -ᵥ f x = L (z -ᵥ x)

/-- Two direct maps agreeing at two distinct points are equal. -/
theorem IsDirect.eq {f g : P → P} (hf : IsDirect f) (hg : IsDirect g) {x y : P} (hxy : x ≠ y)
    (h1 : f x = g x) (h2 : f y = g y) : f = g := by
  obtain ⟨L, hLi, hLo, hL⟩ := hf
  obtain ⟨M, hMi, hMo, hM⟩ := hg
  have hw0 : y -ᵥ x ≠ 0 := vsub_ne_zero.2 hxy.symm
  have hLM : L (y -ᵥ x) = M (y -ᵥ x) := by rw [← hL, ← hM, h1, h2]
  have hw : L (y -ᵥ x) ≠ 0 := by
    intro h0
    have := hLi (y -ᵥ x) (y -ᵥ x)
    rw [h0, inner_zero_left] at this
    exact hw0 ((inner_self_eq_zero (𝕜 := ℝ)).1 this.symm)
  funext z
  have e : L (z -ᵥ x) = M (z -ᵥ x) := by
    apply ext_of_inner_area hw
    · rw [hLi, hLM, hMi]
    · rw [hLo, hLM, hMo]
  have hz1 := hL x z
  have hz2 := hM x z
  rw [e, ← hz2, h1] at hz1
  exact vsub_left_cancel hz1

theorem isDirect_id : IsDirect (fun z : P => z) :=
  ⟨fun v => v, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem isDirect_comp {a b a' b' : P} (hab : a ≠ b) (hab' : a' ≠ b') :
    IsDirect (fun z => refl a' b' (refl a b z)) := by
  have hu : b -ᵥ a ≠ 0 := vsub_ne_zero.2 hab.symm
  have hu' : b' -ᵥ a' ≠ 0 := vsub_ne_zero.2 hab'.symm
  refine ⟨fun v => R (b' -ᵥ a') (R (b -ᵥ a) v), fun v w => ?_, fun v w => ?_, fun x z => ?_⟩
  · rw [inner_R_R hu', inner_R_R hu]
  · rw [area_R_R hu', area_R_R hu, neg_neg]
  · dsimp only
    rw [refl_vsub, refl_vsub]

/-- If the composition of two reflections is the identity, the reflections are equal. -/
theorem refl_eq_of_comp_id {a b a' b' : P} (hab : a ≠ b)
    (h : (fun z => refl a' b' (refl a b z)) = fun z => z) : refl a' b' = refl a b := by
  funext z
  have := congrFun h (refl a b z)
  simp only [refl_refl hab] at this
  exact this

/-- Two non-parallel lines meet. -/
theorem exists_fixed {a b a' b' : P} (hpar : ω (b -ᵥ a) (b' -ᵥ a') ≠ 0) :
    ∃ O : P, ω (b -ᵥ a) (O -ᵥ a) = 0 ∧ ω (b' -ᵥ a') (O -ᵥ a') = 0 := by
  refine ⟨(ω (a' -ᵥ a) (b' -ᵥ a') / ω (b -ᵥ a) (b' -ᵥ a')) • (b -ᵥ a) +ᵥ a, ?_, ?_⟩
  · rw [vadd_vsub, map_smul, Orientation.areaForm_apply_self, smul_zero]
  · have e : ((ω (a' -ᵥ a) (b' -ᵥ a') / ω (b -ᵥ a) (b' -ᵥ a')) • (b -ᵥ a) +ᵥ a) -ᵥ a' =
        (ω (a' -ᵥ a) (b' -ᵥ a') / ω (b -ᵥ a) (b' -ᵥ a')) • (b -ᵥ a) - (a' -ᵥ a) := by
      rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev a' a, sub_eq_add_neg]
    rw [e, map_sub, map_smul, smul_eq_mul, Orientation.areaForm_swap o₀ (b' -ᵥ a') (b -ᵥ a),
      Orientation.areaForm_swap o₀ (b' -ᵥ a') (a' -ᵥ a)]
    field_simp
    ring

/-- For parallel lines the composition of the two reflections is a translation. -/
theorem comp_translation {a b a' b' : P} (hab : a ≠ b) (hab' : a' ≠ b')
    (hpar : ω (b -ᵥ a) (b' -ᵥ a') = 0) (z : P) :
    refl a' b' (refl a b z) = (refl a' b' (refl a b a) -ᵥ a) +ᵥ z := by
  have hu : b -ᵥ a ≠ 0 := vsub_ne_zero.2 hab.symm
  have hk := LemmaA.eq_smul_of_ω_eq_zero hu hpar
  set k := inner ℝ (b -ᵥ a) (b' -ᵥ a') / ‖b -ᵥ a‖ ^ 2 with hkdef
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hk
    exact (vsub_ne_zero.2 hab'.symm) hk
  have e : refl a' b' (refl a b z) -ᵥ refl a' b' (refl a b a) = z -ᵥ a := by
    rw [refl_vsub, refl_vsub, hk, R_smul_dir hu hk0, R_R hu]
  rw [← vsub_vadd (refl a' b' (refl a b z)) (refl a' b' (refl a b a)), e, eq_vadd_iff_vsub_eq,
    vadd_vsub_assoc, add_comm, vsub_add_vsub_cancel]

theorem collinear_of_area_zero {a b c : P} (hab : a ≠ b) (h : ω (b -ᵥ a) (c -ᵥ a) = 0) :
    Collinear ℝ ({a, b, c} : Set P) := by
  have hu : b -ᵥ a ≠ 0 := vsub_ne_zero.2 hab.symm
  have hc := LemmaA.eq_smul_of_ω_eq_zero hu h
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  refine ⟨b -ᵥ a, fun q hq => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with h1 | h1 | h1
  · exact ⟨0, by rw [h1, zero_smul, zero_vadd]⟩
  · exact ⟨1, by rw [h1, one_smul, vsub_vadd]⟩
  · exact ⟨inner ℝ (b -ᵥ a) (c -ᵥ a) / ‖b -ᵥ a‖ ^ 2, by rw [h1, ← hc, vsub_vadd]⟩

theorem mem_of_refl_eq {p : Fin n → P} (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    {a b c : Fin n} (hab : a ≠ b) (h : refl (p a) (p b) (p c) = p c) : c = a ∨ c = b := by
  by_contra hc
  rw [not_or] at hc
  have hab' : p a ≠ p b := hinj.ne hab
  rw [refl_eq_self_iff hab'] at h
  exact hp.not_collinear hab (Ne.symm hc.2) (Ne.symm hc.1) (collinear_of_area_zero hab' h)

/-- In a convex polygon, the reflection in the line through two vertices determines them. -/
theorem axis_eq {p : Fin n → P} (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    {a b a' b' : Fin n} (hab : a < b) (hab' : a' < b')
    (h : refl (p a) (p b) = refl (p a') (p b')) : a = a' ∧ b = b' := by
  have hpa : p a' ≠ p b' := hinj.ne (ne_of_lt hab')
  have h1 : refl (p a) (p b) (p a') = p a' := by
    rw [h]; exact (refl_eq_self_iff hpa _).2 (by rw [vsub_self, map_zero])
  have h2 : refl (p a) (p b) (p b') = p b' := by
    rw [h]; exact (refl_eq_self_iff hpa _).2 (Orientation.areaForm_apply_self _ _)
  rcases mem_of_refl_eq hp hinj (ne_of_lt hab) h1 with e1 | e1 <;>
    rcases mem_of_refl_eq hp hinj (ne_of_lt hab) h2 with e2 | e2
  · exact absurd (e1.trans e2.symm) (ne_of_lt hab')
  · exact ⟨e1.symm, e2.symm⟩
  · rw [e1, e2] at hab'; exact absurd hab (lt_asymm hab')
  · exact absurd (e1.trans e2.symm) (ne_of_lt hab')

end Heavy

end Erdos982
