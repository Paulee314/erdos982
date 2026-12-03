import Mathlib
import Erdos982.Geometry
import Erdos982.LemmaThreeGeom
import Erdos982.RotationRigid

/-!
# Non-vacuity check (statement audit, 20 Nov 2026)

A theorem whose hypotheses can never hold is true but empty. Here a concrete convex pentagon in
`ℂ` (a two-dimensional real inner product space) is shown to satisfy every hypothesis used by the
main theorems at once: `IsConvexPolygon` (the formal-conjectures definition), injectivity, and
`TranslationRigid` (Lemma A, which `RotationRigid.lean` takes as a hypothesis).

Vertices: (0,0), (−1,2), (1,3), (3,2), (2,0). With `∡ a b c = oangle (a - b) (c - b)` the
definition's "Ccw" orientation is the clockwise listing, which is the order used here.
The finite checks are done on integer coordinates by `decide`.
-/

open EuclideanGeometry ComplexConjugate

namespace Erdos982.NonVacuity

instance factC : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

noncomputable instance orientedC : Module.Oriented ℝ ℂ (Fin 2) := ⟨Complex.orientation⟩

/-- Integer coordinates of the pentagon. -/
def px : Fin 5 → ℤ := ![0, -1, 1, 3, 2]
def py : Fin 5 → ℤ := ![0, 2, 3, 2, 0]

/-- The pentagon (0,0), (−1,2), (1,3), (3,2), (2,0). -/
noncomputable def pent (i : Fin 5) : ℂ := ⟨(px i : ℝ), (py i : ℝ)⟩

@[simp] theorem pent_re (i : Fin 5) : (pent i).re = px i := rfl
@[simp] theorem pent_im (i : Fin 5) : (pent i).im = py i := rfl

theorem sign_oangle (a b c : ℂ) :
    (∡ a b c).sign = SignType.sign ((conj (a - b) * (c - b)).im) := by
  show (Complex.orientation.oangle (a -ᵥ b) (c -ᵥ b)).sign = _
  rw [oangle_sign_eq_sign_areaForm, Complex.areaForm, vsub_eq_sub, vsub_eq_sub]

theorem cross_pos : ∀ i j k : Fin 5, i < j → j < k →
    0 < (px i - px j) * (py k - py j) - (py i - py j) * (px k - px j) := by
  decide

theorem im_eq (i j k : Fin 5) : (conj (pent i - pent j) * (pent k - pent j)).im =
    (((px i - px j) * (py k - py j) - (py i - py j) * (px k - px j) : ℤ) : ℝ) := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    pent_re, pent_im]
  push_cast
  ring

theorem pent_ccw : IsCcwConvexPolygon pent := by
  intro i j k hij hjk
  have key : 0 < (conj (pent i - pent j) * (pent k - pent j)).im := by
    rw [im_eq]
    exact_mod_cast cross_pos i j k hij hjk
  rw [sign_oangle, sign_pos key]

theorem pent_convex : IsConvexPolygon pent := Or.inl pent_ccw

theorem coords_inj : ∀ i j : Fin 5, px i = px j → py i = py j → i = j := by decide

theorem pent_inj : Function.Injective pent := by
  intro i j h
  apply coords_inj
  · have := congrArg Complex.re h
    simp only [pent_re] at this
    exact_mod_cast this
  · have := congrArg Complex.im h
    simp only [pent_im] at this
    exact_mod_cast this

theorem coords_diff : ∀ a b c d : Fin 5, a ≠ b → px b - px a = px d - px c →
    py b - py a = py d - py c → a = c := by
  decide

/-- The 20 vectors between distinct vertices are pairwise distinct. -/
theorem pent_diff (a b c d : Fin 5) (hab : a ≠ b) (h : pent b - pent a = pent d - pent c) :
    a = c := by
  apply coords_diff a b c d hab
  · have := congrArg Complex.re h
    simp only [Complex.sub_re, pent_re] at this
    exact_mod_cast this
  · have := congrArg Complex.im h
    simp only [Complex.sub_im, pent_im] at this
    exact_mod_cast this

theorem pent_rigid : TranslationRigid pent := by
  classical
  intro w hw
  refine le_trans (Finset.card_le_one.2 ?_) (by norm_num)
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨ja, hja⟩ := ha
  obtain ⟨jb, hjb⟩ := hb
  have hne : a ≠ ja := by
    intro h
    subst h
    apply hw
    rw [vadd_eq_add] at hja
    linear_combination -hja
  apply pent_diff a ja b jb hne
  rw [hja, hjb, vadd_eq_add, vadd_eq_add]
  ring

/-- The hypotheses of Theorem B, big kites and Lemma C hold together for a genuine convex
polygon, so those theorems are not vacuous. -/
theorem hypotheses_satisfiable :
    IsConvexPolygon pent ∧ Function.Injective pent ∧ TranslationRigid pent :=
  ⟨pent_convex, pent_inj, pent_rigid⟩

end Erdos982.NonVacuity
