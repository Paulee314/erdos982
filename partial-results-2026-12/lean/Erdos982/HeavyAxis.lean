import Mathlib
import Erdos982.HeavyGeom

/-!
# The heavy-axis theorem (21 Nov 2026)

Fable round 4 (job 20261120-011043-009429), checked by Claude; formalised here.

Axes are ordered vertex pairs `ℓ = (a, b)`, `a < b` (the line through two apexes). The mirror set
`mirror p ℓ` is the set of vertices whose reflection in the line `ab` is again a vertex; every kite
on the axis contributes both of its endpoints (`card_kites_le_mirror`).

**Theorem (`heavy_axes`).** Let `A` be a set of axes of a convex `n`-gon, each with
`#mirror ≥ K`, such that at most `Q` axes of `A` pass through any one point of the plane. Then for
every `t ≥ 3`, with `h = #A`:

  `t (t - 1) K² h² ≤ t (t - 1) (n² h + n h² t) + 3 n⁵ Q`.

Proof: (1) `pair_count` (Cauchy–Schwarz on the mirror sets): `K² h² ≤ n² h + n h² t + n² N`, where
`N` counts ordered pairs of axes whose mirror sets share at least `t` vertices. (2) For such a pair the
composition of the two reflections maps ≥ `t` vertices onto vertices (`overlap_le`); the lines are not
parallel, since then the composition is a translation and Lemma A allows only 2
(`card_goodIdx_le_two_of_parallel`). (3) These compositions are determined by two points, so by
`rich_maps_le` (Lemma D's count) there are at most `3n³ / (t (t - 1))` of them. (4) The pairs giving one
composition all have their first line through the common fixed point (`fiber_card_le`), so number at
most `Q`.

**Instantiation (paper form).** Axes with load ≥ `λn` kites have `K = 2λn` (ordered kites); if no point
is `ε`-rich (axes through it carry < `εn²` kites) then `Q ≤ εn/λ` (`card_through_le`); with
`t = λ²n` this gives `3λ²h² ≤ h + 3εn²/λ⁵ + O(1/n)`, so `h ≤ 1/(3λ²) + λ^{-7/2} √ε · n` and these axes
carry at most `h · n/2 = O(√ε λ^{-7/2} n² + n/λ²)` kites.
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

section Count

/-- **Pair count.** Sets `Vs i ⊆ Fin n` (`i ∈ A`) of size `≥ K`: with `N` the number of ordered pairs
sharing at least `t` elements, `K² h² ≤ n² h + n h² t + n² N`. -/
theorem pair_count {ι : Type*} [DecidableEq ι] (A : Finset ι) (Vs : ι → Finset (Fin n)) (K t : ℕ)
    (hK : ∀ i ∈ A, K ≤ #(Vs i)) :
    K * K * (#A * #A) ≤ n * n * #A + n * (#A * #A) * t +
      n * n * #(A.offDiag.filter fun e => t ≤ #(Vs e.1 ∩ Vs e.2)) := by
  classical
  have hU : ∀ i ∈ A, Vs i ⊆ univ := fun _ _ => subset_univ _
  have hSd := sum_card_eq_sum_mult (univ : Finset (Fin n)) A Vs hU
  have hoff := sum_inter_eq_sum_mult (univ : Finset (Fin n)) A Vs hU
  have hcardle : ∀ s : Finset (Fin n), #s ≤ n := fun s => by
    calc #s ≤ #(univ : Finset (Fin n)) := card_le_card (subset_univ _)
      _ = n := by simp
  have hsplit : ∑ e ∈ A.offDiag, #(Vs e.1 ∩ Vs e.2) ≤
      #(A.offDiag.filter fun e => t ≤ #(Vs e.1 ∩ Vs e.2)) * n + #A * #A * t := by
    rw [← sum_filter_add_sum_filter_not A.offDiag (fun e => t ≤ #(Vs e.1 ∩ Vs e.2))]
    refine add_le_add ?_ ?_
    · have := sum_le_card_nsmul (A.offDiag.filter fun e => t ≤ #(Vs e.1 ∩ Vs e.2))
        (fun e => #(Vs e.1 ∩ Vs e.2)) n (fun e _ => hcardle _)
      rwa [smul_eq_mul] at this
    · calc ∑ e ∈ A.offDiag.filter (fun e => ¬ t ≤ #(Vs e.1 ∩ Vs e.2)), #(Vs e.1 ∩ Vs e.2)
          ≤ ∑ e ∈ A.offDiag.filter (fun e => ¬ t ≤ #(Vs e.1 ∩ Vs e.2)), t :=
            sum_le_sum fun e he => by rw [mem_filter] at he; omega
        _ = #(A.offDiag.filter (fun e => ¬ t ≤ #(Vs e.1 ∩ Vs e.2))) * t := by
            rw [sum_const, smul_eq_mul]
        _ ≤ #A * #A * t := by
            apply Nat.mul_le_mul_right
            calc _ ≤ #A.offDiag := card_filter_le _ _
              _ ≤ #A * #A := by rw [offDiag_card]; exact Nat.sub_le _ _
  have hQ : ∑ x ∈ (univ : Finset (Fin n)), mult A Vs x * mult A Vs x =
      ∑ e ∈ A.offDiag, #(Vs e.1 ∩ Vs e.2) + ∑ i ∈ A, #(Vs i) := by
    rw [hoff, hSd, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := Nat.le_mul_self (mult A Vs x)
    omega
  have hCS : (∑ i ∈ A, #(Vs i)) * (∑ i ∈ A, #(Vs i)) ≤
      n * ∑ x ∈ (univ : Finset (Fin n)), mult A Vs x * mult A Vs x := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun x => mult A Vs x)
    rw [← hSd, card_univ, Fintype.card_fin] at h
    simpa [sq] using h
  have hKS : K * #A ≤ ∑ i ∈ A, #(Vs i) := by
    have := card_nsmul_le_sum A (fun i => #(Vs i)) K hK
    rwa [smul_eq_mul, mul_comm] at this
  have hSn : ∑ i ∈ A, #(Vs i) ≤ n * #A := by
    have := sum_le_card_nsmul A (fun i => #(Vs i)) n (fun i _ => hcardle _)
    rwa [smul_eq_mul, mul_comm] at this
  calc K * K * (#A * #A) = (K * #A) * (K * #A) := by ring
    _ ≤ (∑ i ∈ A, #(Vs i)) * (∑ i ∈ A, #(Vs i)) := Nat.mul_le_mul hKS hKS
    _ ≤ n * (∑ e ∈ A.offDiag, #(Vs e.1 ∩ Vs e.2) + ∑ i ∈ A, #(Vs i)) := by rw [← hQ]; exact hCS
    _ ≤ n * (#(A.offDiag.filter fun e => t ≤ #(Vs e.1 ∩ Vs e.2)) * n + #A * #A * t + n * #A) :=
        Nat.mul_le_mul_left n (add_le_add hsplit hSn)
    _ = n * n * #A + n * (#A * #A) * t +
        n * n * #(A.offDiag.filter fun e => t ≤ #(Vs e.1 ∩ Vs e.2)) := by ring

end Count

variable {p : Fin n → P}

open Classical in
/-- Vertices whose reflection in the line through `p ℓ.1`, `p ℓ.2` is a vertex. -/
noncomputable def mirror (p : Fin n → P) (ℓ : Fin n × Fin n) : Finset (Fin n) :=
  goodIdx p (refl (p ℓ.1) (p ℓ.2))

/-- Composition of the reflections in the two lines of a pair of axes. -/
noncomputable def compE (p : Fin n → P) (e : (Fin n × Fin n) × (Fin n × Fin n)) : P → P :=
  fun z => refl (p e.2.1) (p e.2.2) (refl (p e.1.1) (p e.1.2) z)

/-- The point `O` lies on the line of the axis `ℓ`. -/
def onLine (p : Fin n → P) (ℓ : Fin n × Fin n) (O : P) : Prop :=
  ω (p ℓ.2 -ᵥ p ℓ.1) (O -ᵥ p ℓ.1) = 0

open Classical in
/-- Ordered pairs of distinct axes of `A` whose mirror sets share at least `t` vertices. -/
noncomputable def richPairs (p : Fin n → P) (A : Finset (Fin n × Fin n)) (t : ℕ) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  A.offDiag.filter fun e => t ≤ #(mirror p e.1 ∩ mirror p e.2)

open Classical in
/-- Ordered kite pairs `(x, y)` on the axis `ℓ`: both endpoints equidistant from both apexes. -/
noncomputable def kites (p : Fin n → P) (ℓ : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n)).offDiag.filter fun x =>
    dist (p ℓ.1) (p x.1) = dist (p ℓ.1) (p x.2) ∧ dist (p ℓ.2) (p x.1) = dist (p ℓ.2) (p x.2)

theorem mem_goodIdx {f : P → P} {i : Fin n} : i ∈ goodIdx p f ↔ ∃ j, f (p i) = p j := by
  classical
  simp [goodIdx]

/-- Each kite on an axis puts its first endpoint in the mirror set. -/
theorem card_kites_le_mirror (hinj : Function.Injective p) (ℓ : Fin n × Fin n) (h : ℓ.1 ≠ ℓ.2) :
    #(kites p ℓ) ≤ #(mirror p ℓ) := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    rw [mem_coe, kites, mem_filter, mem_offDiag] at hx
    rw [mem_coe, mirror, mem_goodIdx]
    exact ⟨x.2, kite_refl (hinj.ne h) (hinj.ne hx.1.2.2) hx.2.1 hx.2.2⟩
  · intro x hx y hy hxy
    rw [mem_coe, kites, mem_filter, mem_offDiag] at hx hy
    have e1 := kite_refl (hinj.ne h) (hinj.ne hx.1.2.2) hx.2.1 hx.2.2
    have e2 := kite_refl (hinj.ne h) (hinj.ne hy.1.2.2) hy.2.1 hy.2.2
    have hxy' : x.1 = y.1 := hxy
    rw [hxy'] at e1
    exact Prod.ext hxy' (hinj (e1.symm.trans e2))

open Classical in
/-- From non-richness of a point to the cap `Q`: if every axis of `A` carries `≥ L` ordered kites and
the axes of `A` through `O` carry `≤ E` in total, at most `E / L` of them pass through `O`. -/
theorem card_through_le (A : Finset (Fin n × Fin n)) (L E : ℕ)
    (hL : ∀ ℓ ∈ A, L ≤ #(kites p ℓ)) (O : P)
    (hE : ∑ ℓ ∈ A.filter (fun ℓ => onLine p ℓ O), #(kites p ℓ) ≤ E) :
    #(A.filter fun ℓ => onLine p ℓ O) * L ≤ E := by
  have := card_nsmul_le_sum (A.filter fun ℓ => onLine p ℓ O) (fun ℓ => #(kites p ℓ)) L
    (fun ℓ hℓ => hL ℓ (mem_filter.1 hℓ).1)
  rw [smul_eq_mul] at this
  exact this.trans hE

/-- The composition maps every vertex of the overlap (after the first reflection) onto a vertex. -/
theorem overlap_le (hinj : Function.Injective p) (e : (Fin n × Fin n) × (Fin n × Fin n))
    (h1 : e.1.1 ≠ e.1.2) : #(mirror p e.1 ∩ mirror p e.2) ≤ #(goodIdx p (compE p e)) := by
  classical
  have hab : p e.1.1 ≠ p e.1.2 := hinj.ne h1
  let c : Fin n → Fin n := fun w =>
    if h : ∃ j, refl (p e.1.1) (p e.1.2) (p w) = p j then h.choose else w
  have hc : ∀ w, (∃ j, refl (p e.1.1) (p e.1.2) (p w) = p j) →
      refl (p e.1.1) (p e.1.2) (p w) = p (c w) := by
    intro w h
    simp only [c, dif_pos h]
    exact h.choose_spec
  apply card_le_card_of_injOn c
  · intro w hw
    simp only [mem_coe, mem_inter, mirror, mem_goodIdx] at hw
    obtain ⟨h1', k, hk⟩ := hw
    rw [mem_coe, mem_goodIdx]
    refine ⟨k, ?_⟩
    simp only [compE]
    rw [← hc w h1', refl_refl hab, hk]
  · intro w hw w' hw' hww
    simp only [mem_coe, mem_inter, mirror, mem_goodIdx] at hw hw'
    have := (hc w hw.1).trans ((congrArg p hww).trans (hc w' hw'.1).symm)
    exact hinj (refl_injective hab this)

/-- For parallel distinct axes the composition is a nonzero translation: at most 2 vertices go to
vertices (Lemma A). -/
theorem card_goodIdx_le_two_of_parallel (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) (h1 : e.1.1 < e.1.2) (h2 : e.2.1 < e.2.2)
    (hne : e.1 ≠ e.2) (hpar : ω (p e.1.2 -ᵥ p e.1.1) (p e.2.2 -ᵥ p e.2.1) = 0) :
    #(goodIdx p (compE p e)) ≤ 2 := by
  classical
  have hab := hinj.ne (ne_of_lt h1)
  have hab' := hinj.ne (ne_of_lt h2)
  have htr : ∀ z, compE p e z = (compE p e (p e.1.1) -ᵥ p e.1.1) +ᵥ z :=
    fun z => comp_translation hab hab' hpar z
  have hc : compE p e (p e.1.1) -ᵥ p e.1.1 ≠ 0 := by
    intro h0
    have hid : (fun z => refl (p e.2.1) (p e.2.2) (refl (p e.1.1) (p e.1.2) z)) = fun z => z := by
      funext z
      have := htr z
      rw [h0, zero_vadd] at this
      exact this
    obtain ⟨ea, eb⟩ := axis_eq hp hinj h2 h1 (refl_eq_of_comp_id hab hid)
    exact hne (Prod.ext ea.symm eb.symm)
  refine le_trans (card_le_card ?_) (translationRigid_of_convex hp _ hc)
  intro i hi
  rw [mem_goodIdx] at hi
  obtain ⟨j, hj⟩ := hi
  rw [mem_filter]
  exact ⟨mem_univ _, j, by rw [← hj, htr]⟩

open Classical in
/-- **Fibres.** Pairs of axes giving one composition share their first line's point: at most `Q`. -/
theorem fiber_card_le (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    (A : Finset (Fin n × Fin n)) (hA : ∀ ℓ ∈ A, ℓ.1 < ℓ.2) (t : ℕ) (ht : 3 ≤ t) (Q : ℕ)
    (hQ : ∀ O : P, #(A.filter fun ℓ => onLine p ℓ O) ≤ Q) (f : P → P) :
    #((richPairs p A t).filter fun e => compE p e = f) ≤ Q := by
  classical
  have hrich : ∀ e ∈ richPairs p A t, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2 ∧
      ∃ O, onLine p e.1 O ∧ onLine p e.2 O := by
    intro e he
    rw [richPairs, mem_filter, mem_offDiag] at he
    obtain ⟨⟨h1, h2, hne⟩, hov⟩ := he
    refine ⟨h1, h2, hne, ?_⟩
    have hnp : ω (p e.1.2 -ᵥ p e.1.1) (p e.2.2 -ᵥ p e.2.1) ≠ 0 := by
      intro hpar
      have a1 := card_goodIdx_le_two_of_parallel hp hinj e (hA _ h1) (hA _ h2) hne hpar
      have a2 := overlap_le hinj e (ne_of_lt (hA _ h1))
      omega
    exact exists_fixed hnp
  have hfix : ∀ e ∈ richPairs p A t, ∀ O', onLine p e.1 O' → onLine p e.2 O' →
      compE p e O' = O' := by
    intro e he O' h1 h2
    obtain ⟨ha, hb, -, -⟩ := hrich e he
    have hab := hinj.ne (ne_of_lt (hA _ ha))
    have hab' := hinj.ne (ne_of_lt (hA _ hb))
    simp only [compE]
    rw [(refl_eq_self_iff hab O').2 h1, (refl_eq_self_iff hab' O').2 h2]
  by_cases hemp : ((richPairs p A t).filter fun e => compE p e = f) = ∅
  · rw [hemp, card_empty]; exact Nat.zero_le _
  obtain ⟨e0, he0⟩ := nonempty_iff_ne_empty.2 hemp
  rw [mem_filter] at he0
  obtain ⟨-, -, -, O, hO1, hO2⟩ := hrich e0 he0.1
  refine le_trans ?_ (hQ O)
  apply card_le_card_of_injOn (fun e => e.1)
  · intro e he
    rw [mem_coe, mem_filter] at he
    obtain ⟨ha, hb, hne, O', h1, h2⟩ := hrich e he.1
    rw [mem_coe, mem_filter]
    refine ⟨ha, ?_⟩
    by_cases hOO : O' = O
    · rw [← hOO]; exact h1
    · exfalso
      have hab := hinj.ne (ne_of_lt (hA _ ha))
      have hab' := hinj.ne (ne_of_lt (hA _ hb))
      have hid : (fun z => refl (p e.2.1) (p e.2.2) (refl (p e.1.1) (p e.1.2) z)) = fun z => z :=
        IsDirect.eq (isDirect_comp hab hab') isDirect_id hOO (hfix e he.1 O' h1 h2)
          (by
            have h3 : compE p e O = O := by rw [he.2, ← he0.2]; exact hfix e0 he0.1 O hO1 hO2
            exact h3)
      obtain ⟨ea, eb⟩ := axis_eq hp hinj (hA _ hb) (hA _ ha) (refl_eq_of_comp_id hab hid)
      exact hne (Prod.ext ea.symm eb.symm)
  · rintro ⟨l1, l2⟩ he ⟨l1', l2'⟩ he' hee
    rw [mem_coe, mem_filter] at he he'
    simp only at hee
    subst hee
    obtain ⟨ha, hb, -, -⟩ := hrich _ he.1
    obtain ⟨-, hb', -, -⟩ := hrich _ he'.1
    have hab := hinj.ne (ne_of_lt (hA _ ha))
    have hcomp : compE p (l1, l2) = compE p (l1, l2') := he.2.trans he'.2.symm
    have hr : refl (p l2.1) (p l2.2) = refl (p l2'.1) (p l2'.2) := by
      funext z
      have := congrFun hcomp (refl (p l1.1) (p l1.2) z)
      simp only [compE, refl_refl hab] at this
      exact this
    obtain ⟨ea, eb⟩ := axis_eq hp hinj (hA _ hb) (hA _ hb') hr
    exact Prod.ext rfl (Prod.ext ea eb)

open Classical in
/-- **Heavy-axis theorem**, counting form. -/
theorem heavy_axes (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    (A : Finset (Fin n × Fin n)) (hA : ∀ ℓ ∈ A, ℓ.1 < ℓ.2) (K t Q : ℕ) (ht : 3 ≤ t)
    (hK : ∀ ℓ ∈ A, K ≤ #(mirror p ℓ)) (hQ : ∀ O : P, #(A.filter fun ℓ => onLine p ℓ O) ≤ Q) :
    t * (t - 1) * (K * K * (#A * #A)) ≤
      t * (t - 1) * (n * n * #A + n * (#A * #A) * t) + n * n * (Q * (3 * n ^ 3)) := by
  classical
  have hcount : K * K * (#A * #A) ≤ n * n * #A + n * (#A * #A) * t + n * n * #(richPairs p A t) :=
    pair_count A (mirror p) K t hK
  have hFrich : ∀ f ∈ (richPairs p A t).image (compE p), t ≤ #(goodIdx p f) := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.1 hf
    rw [richPairs, mem_filter, mem_offDiag] at he
    exact he.2.trans (overlap_le hinj e (ne_of_lt (hA _ he.1.1)))
  have hF : #((richPairs p A t).image (compE p)) * (t * (t - 1)) ≤ 3 * n ^ 3 := by
    refine rich_maps_le p hp hinj _ t ?_ ?_ hFrich
    · intro f hf x y
      obtain ⟨e, he, rfl⟩ := mem_image.1 hf
      rw [richPairs, mem_filter, mem_offDiag] at he
      have hab := hinj.ne (ne_of_lt (hA _ he.1.1))
      have hab' := hinj.ne (ne_of_lt (hA _ he.1.2.1))
      simp only [compE]
      rw [dist_refl hab', dist_refl hab]
    · intro f hf g hg x y hxy h1 h2
      obtain ⟨e, he, rfl⟩ := mem_image.1 hf
      obtain ⟨e', he', rfl⟩ := mem_image.1 hg
      rw [richPairs, mem_filter, mem_offDiag] at he he'
      exact IsDirect.eq (isDirect_comp (hinj.ne (ne_of_lt (hA _ he.1.1)))
          (hinj.ne (ne_of_lt (hA _ he.1.2.1))))
        (isDirect_comp (hinj.ne (ne_of_lt (hA _ he'.1.1))) (hinj.ne (ne_of_lt (hA _ he'.1.2.1))))
        hxy h1 h2
  have hRP : #(richPairs p A t) ≤ Q * #((richPairs p A t).image (compE p)) :=
    card_le_mul_card_image _ Q fun f _ => by
      convert fiber_card_le hp hinj A hA t ht Q hQ f
  have hmain : n * n * #(richPairs p A t) * (t * (t - 1)) ≤ n * n * (Q * (3 * n ^ 3)) := by
    calc n * n * #(richPairs p A t) * (t * (t - 1))
        ≤ n * n * (Q * #((richPairs p A t).image (compE p))) * (t * (t - 1)) := by gcongr
      _ = n * n * (Q * (#((richPairs p A t).image (compE p)) * (t * (t - 1)))) := by ring
      _ ≤ n * n * (Q * (3 * n ^ 3)) := by gcongr
  calc t * (t - 1) * (K * K * (#A * #A))
      ≤ t * (t - 1) * (n * n * #A + n * (#A * #A) * t + n * n * #(richPairs p A t)) :=
        Nat.mul_le_mul_left _ hcount
    _ = t * (t - 1) * (n * n * #A + n * (#A * #A) * t) +
        n * n * #(richPairs p A t) * (t * (t - 1)) := by ring
    _ ≤ t * (t - 1) * (n * n * #A + n * (#A * #A) * t) + n * n * (Q * (3 * n ^ 3)) :=
        Nat.add_le_add_left hmain _

end Heavy

end Erdos982
