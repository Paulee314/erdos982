import Mathlib
import Erdos982.RichCircles

/-!
# Erdős problem 982: rotations of a convex polygon (Lemma C, 20 Nov 2026)

* `TranslationRigid p` — **Lemma A as a hypothesis**: every nonzero translation maps at most two vertices of `p` to
  vertices. (True for strictly convex polygons: three equal parallel chords would force three collinear vertices.
  Its formal proof needs convex-position infrastructure and is the next formalisation target.)
* `imgIdx p f` — the vertices that are images of vertices under `f`.
* `card_imgIdx_inter_le` — **Lemma C, abstract form**: if `f = g ∘ (translation by w ≠ 0)` with `g` injective, the
  image sets of `f` and `g` share at most two vertices.
* `rotAbout o θ O` — rotation by `θ` about the point `O`; `rotAbout_eq`: rotations by the same angle about `O` and
  `O'` differ by the translation `(rotation (-θ) u - u)` with `u = O -ᵥ O'`, nonzero when `θ ≠ 0` and `O ≠ O'`.
* `rich_rotation_centres` — **Lemma C, counting form**: for a fixed angle `θ ≠ 0`, if each of the centres in `C`
  has a rotation by `θ` mapping at least `t` vertices to vertices, then `#C * t ≤ n + #C² − #C` (as for rich
  circles): such centres number about `2n/t` at most.
-/

open Finset

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

open Classical in
/-- Lemma A as a property of the vertex map. -/
def TranslationRigid (p : Fin n → P) : Prop :=
  ∀ w : V, w ≠ 0 → #(univ.filter fun i => ∃ j, p j = w +ᵥ p i) ≤ 2

open Classical in
/-- Indices of vertices that are images of vertices under `f`. -/
noncomputable def imgIdx (p : Fin n → P) (f : P → P) : Finset (Fin n) :=
  univ.filter fun k => ∃ i, f (p i) = p k

/-- **Lemma C, abstract form.** -/
theorem card_imgIdx_inter_le (p : Fin n → P) (hinj : Function.Injective p) (hT : TranslationRigid p)
    {f g : P → P} (hg : Function.Injective g) {w : V} (hw : w ≠ 0) (hfg : ∀ x, f x = g (w +ᵥ x)) :
    #(imgIdx p f ∩ imgIdx p g) ≤ 2 := by
  classical
  refine le_trans ?_ (hT w hw)
  let φ : Fin n → Fin n := fun k => if h : ∃ i, f (p i) = p k then h.choose else k
  have hφ : ∀ k, (∃ i, f (p i) = p k) → f (p (φ k)) = p k := by
    intro k h
    simp only [φ, dif_pos h]
    exact h.choose_spec
  apply Finset.card_le_card_of_injOn φ
  · intro k hk
    have hk' := Finset.mem_coe.1 hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_inter.1 hk'
    have e1 : ∃ i, f (p i) = p k := (Finset.mem_filter.1 hk1).2
    obtain ⟨j, hj⟩ : ∃ j, g (p j) = p k := (Finset.mem_filter.1 hk2).2
    have h1 := hφ k e1
    rw [hfg] at h1
    have h2 : w +ᵥ p (φ k) = p j := hg (h1.trans hj.symm)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, h2.symm⟩)
  · intro k hk k' hk' h
    have e1 : ∃ i, f (p i) = p k :=
      (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hk)).1).2
    have e2 : ∃ i, f (p i) = p k' :=
      (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hk')).1).2
    have h1 := hφ k e1
    have h2 := hφ k' e2
    rw [h] at h1
    exact hinj (h1.symm.trans h2)

variable [Fact (Module.finrank ℝ V = 2)]

/-- Rotation by `θ` about the point `O`. -/
noncomputable def rotAbout (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (O : P) (x : P) : P :=
  o.rotation θ (x -ᵥ O) +ᵥ O

theorem rotAbout_injective (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (O : P) :
    Function.Injective (rotAbout o θ O) := by
  intro x y h
  simp only [rotAbout] at h
  have h1 := vadd_right_cancel O h
  have h2 := (o.rotation θ).injective h1
  exact vsub_left_cancel h2

/-- Rotations by the same angle about `O` and `O'` differ by a translation. -/
theorem rotAbout_eq (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (O O' x : P) :
    rotAbout o θ O x = rotAbout o θ O' ((o.rotation (-θ) (O -ᵥ O') - (O -ᵥ O')) +ᵥ x) := by
  simp only [rotAbout]
  have h1 : ((o.rotation (-θ) (O -ᵥ O') - (O -ᵥ O')) +ᵥ x) -ᵥ O' =
      o.rotation (-θ) (O -ᵥ O') + (x -ᵥ O) := by
    rw [vadd_vsub_assoc, ← vsub_add_vsub_cancel x O O']
    abel
  have h2 : o.rotation θ (o.rotation (-θ) (O -ᵥ O')) = O -ᵥ O' := by
    rw [o.rotation_rotation, add_neg_cancel, o.rotation_zero]
    rfl
  rw [h1, map_add, h2, add_comm, add_vadd, vsub_vadd]

theorem rotAbout_shift_ne_zero (o : Orientation ℝ V (Fin 2)) {θ : Real.Angle} (hθ : θ ≠ 0) {O O' : P}
    (hO : O ≠ O') : o.rotation (-θ) (O -ᵥ O') - (O -ᵥ O') ≠ 0 := by
  intro h
  have h' : o.rotation (-θ) (O -ᵥ O') = O -ᵥ O' := sub_eq_zero.1 h
  rcases (o.rotation_eq_self_iff (O -ᵥ O') (-θ)).1 h' with h0 | h0
  · exact hO (vsub_eq_zero_iff_eq.1 h0)
  · exact hθ (neg_eq_zero.1 h0)

/-- **Lemma C, counting form.** For a fixed angle `θ ≠ 0`, centres whose rotation by `θ` maps at least `t`
vertices to vertices satisfy `#C * t ≤ n + #C * #C - #C`. -/
theorem rich_rotation_centres (o : Orientation ℝ V (Fin 2)) (p : Fin n → P) (hinj : Function.Injective p)
    (hT : TranslationRigid p) {θ : Real.Angle} (hθ : θ ≠ 0) (C : Finset P) (t : ℕ)
    (ht : ∀ O ∈ C, t ≤ #(imgIdx p (rotAbout o θ O))) :
    #C * t ≤ n + #C * #C - #C := by
  classical
  have h := card_family_le (univ : Finset (Fin n)) C (fun O => imgIdx p (rotAbout o θ O)) t
    (fun _ _ => Finset.subset_univ _) ht
    (fun O _ O' _ hne => card_imgIdx_inter_le p hinj hT (rotAbout_injective o θ O')
      (rotAbout_shift_ne_zero o hθ hne) (fun x => rotAbout_eq o θ O O' x))
  rwa [Finset.card_univ, Fintype.card_fin] at h

end Erdos982
