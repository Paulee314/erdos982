import Mathlib
import Erdos982.Geometry
import Erdos982.RotationRigid

/-!
# Lemma D: few rich rotations (21 Nov 2026)

Fable (job 20261120-011043-009429), checked by Claude; constant slightly relaxed (`3n³`).

* `card_quads_le`: in a convex polygon, the number of ordered pairs of ordered pairs of distinct
  vertices at equal distance is at most `3 n³` (distance classes + Cauchy–Schwarz + the isosceles
  count `∑ |apexPairs| ≤ 2 n (n - 1)`, which uses "at most two apexes per pair").
* `rich_maps_le`: a family of isometries, any two of which agree on two distinct points only if
  they are equal, each mapping at least `t` vertices to vertices: `#F · t (t - 1) ≤ 3 n³`.
* `lemmaD`: the same for rotations about arbitrary centres by arbitrary angles
  (`rotAbout o θ O`): at most `3 n³ / (t (t - 1))` of them map `≥ t` vertices to vertices.
-/

open Finset

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

section Quads
variable (p : Fin n → P)

open Classical in
/-- Ordered pairs of distinct indices at distance `d`. -/
noncomputable def pairsAt (d : ℝ) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n)).offDiag.filter fun x => dist (p x.1) (p x.2) = d

open Classical in
/-- Ordered pairs of ordered pairs of distinct indices at equal distance. -/
noncomputable def quads : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  ((univ : Finset (Fin n)).offDiag ×ˢ (univ : Finset (Fin n)).offDiag).filter
    fun z => dist (p z.1.1) (p z.1.2) = dist (p z.2.1) (p z.2.2)

open Classical in
/-- Distances realised by distinct indices. -/
noncomputable def dvals : Finset ℝ :=
  (univ : Finset (Fin n)).offDiag.image fun x => dist (p x.1) (p x.2)

open Classical in
/-- Vertices at distance `d` from `v` (other than `v`). -/
noncomputable def ringAt (v : Fin n) (d : ℝ) : Finset (Fin n) :=
  univ.filter fun u => u ≠ v ∧ dist (p v) (p u) = d

open Classical in
/-- Ordered pairs of vertices other than `v` equidistant from `v` (including `u = w`). -/
noncomputable def eqAll (v : Fin n) : Finset (Fin n × Fin n) :=
  ((univ.erase v) ×ˢ (univ.erase v)).filter fun x => dist (p v) (p x.1) = dist (p v) (p x.2)

theorem mem_pairsAt {d : ℝ} {x : Fin n × Fin n} :
    x ∈ pairsAt p d ↔ x.1 ≠ x.2 ∧ dist (p x.1) (p x.2) = d := by
  classical
  simp [pairsAt]

theorem mem_quads {z : (Fin n × Fin n) × (Fin n × Fin n)} :
    z ∈ quads p ↔ z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧
      dist (p z.1.1) (p z.1.2) = dist (p z.2.1) (p z.2.2) := by
  classical
  simp [quads]
  tauto

theorem mem_ringAt {v u : Fin n} {d : ℝ} : u ∈ ringAt p v d ↔ u ≠ v ∧ dist (p v) (p u) = d := by
  classical
  simp [ringAt]

theorem mem_eqAll {v : Fin n} {x : Fin n × Fin n} :
    x ∈ eqAll p v ↔ x.1 ≠ v ∧ x.2 ≠ v ∧ dist (p v) (p x.1) = dist (p v) (p x.2) := by
  classical
  simp [eqAll]
  tauto

theorem card_quads_eq : #(quads p) = ∑ d ∈ dvals p, #(pairsAt p d) * #(pairsAt p d) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun z => dist (p z.1.1) (p z.1.2)) (t := dvals p)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [← card_product]
    congr 1
    ext z
    rw [mem_filter, mem_quads, mem_product, mem_pairsAt, mem_pairsAt]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3.symm.trans h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      exact ⟨⟨h1, h2, h4.trans h5.symm⟩, h4⟩
  · intro z hz
    rw [mem_coe, mem_quads] at hz
    exact mem_coe.2 (mem_image.2 ⟨z.1, by simp [hz.1], rfl⟩)

theorem card_pairsAt_eq (d : ℝ) : #(pairsAt p d) = ∑ v, #(ringAt p v d) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : (pairsAt p d).filter (fun x => x.1 = v) = (ringAt p v d).image (fun u => (v, u)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_pairsAt, mem_image, mem_ringAt, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hab, hd⟩, rfl⟩
      exact ⟨b, ⟨Ne.symm hab, hd⟩, rfl, rfl⟩
    · rintro ⟨u, ⟨hu, hd⟩, rfl, rfl⟩
      exact ⟨⟨Ne.symm hu, hd⟩, rfl⟩
  rw [h, card_image_of_injective _ (Prod.mk_right_injective v)]

theorem card_eqAll_eq (v : Fin n) : #(eqAll p v) = ∑ d ∈ dvals p, #(ringAt p v d) * #(ringAt p v d) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun x => dist (p v) (p x.1)) (t := dvals p)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [← card_product]
    congr 1
    ext x
    rw [mem_filter, mem_eqAll, mem_product, mem_ringAt, mem_ringAt]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3.symm.trans h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      exact ⟨⟨h1, h2, h4.trans h5.symm⟩, h4⟩
  · intro x hx
    rw [mem_coe, mem_eqAll] at hx
    exact mem_coe.2 (mem_image.2 ⟨(v, x.1), by simp [Ne.symm hx.1], rfl⟩)

theorem card_eqAll_le (v : Fin n) : #(eqAll p v) ≤ #(apexPairs p v) + n := by
  classical
  rw [← card_filter_add_card_filter_not (s := eqAll p v) (fun x : Fin n × Fin n => x.1 = x.2)]
  have h1 : #((eqAll p v).filter fun x => x.1 = x.2) ≤ n := by
    calc #((eqAll p v).filter fun x => x.1 = x.2) ≤ #(univ : Finset (Fin n)) := by
          apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
          intro x hx y hy hxy
          have hx' := (mem_filter.1 hx).2
          have hy' := (mem_filter.1 hy).2
          exact Prod.ext hxy (by rw [← hx', ← hy']; exact hxy)
      _ = n := by simp
  have h2 : (eqAll p v).filter (fun x => ¬ x.1 = x.2) = apexPairs p v := by
    ext x
    rw [mem_filter, mem_eqAll, mem_apexPairs_iff, apexSet, mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h4, h1, h2, h3⟩
    · rintro ⟨h4, h1, h2, h3⟩
      exact ⟨⟨h1, h2, h3⟩, h4⟩
  rw [h2]
  omega

variable [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

/-- **Equal-distance quadruples.** In a convex polygon, `#quads ≤ 3 n³`. -/
theorem card_quads_le (hp : IsConvexPolygon p) (hinj : Function.Injective p) :
    #(quads p) ≤ 3 * n ^ 3 := by
  classical
  -- isosceles count
  have hiso : ∑ v, #(apexPairs p v) ≤ 2 * (n * n) := by
    have h := sum_apexPairs_le p (fun j k hjk => card_apexSet_le_two hp hinj hjk)
    have h2 : #(twoApexPairs p) ≤ n * n := by
      calc #(twoApexPairs p) ≤ #((univ : Finset (Fin n)).offDiag) := card_filter_le _ _
        _ ≤ n * n := by rw [offDiag_card]; simp
    have h3 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  -- Cauchy–Schwarz per distance
  have hcs : ∀ d, #(pairsAt p d) * #(pairsAt p d) ≤ n * ∑ v, #(ringAt p v d) * #(ringAt p v d) := by
    intro d
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun v => #(ringAt p v d))
    rw [← card_pairsAt_eq, card_univ, Fintype.card_fin] at h
    simpa [sq] using h
  calc #(quads p) = ∑ d ∈ dvals p, #(pairsAt p d) * #(pairsAt p d) := card_quads_eq p
    _ ≤ ∑ d ∈ dvals p, n * ∑ v, #(ringAt p v d) * #(ringAt p v d) := sum_le_sum fun d _ => hcs d
    _ = n * ∑ v, ∑ d ∈ dvals p, #(ringAt p v d) * #(ringAt p v d) := by
        rw [← mul_sum, sum_comm]
    _ = n * ∑ v, #(eqAll p v) := by
        congr 1
        exact sum_congr rfl fun v _ => (card_eqAll_eq p v).symm
    _ ≤ n * ∑ v, (#(apexPairs p v) + n) := Nat.mul_le_mul_left n (sum_le_sum fun v _ => card_eqAll_le p v)
    _ ≤ n * (2 * (n * n) + n * n) := by
        apply Nat.mul_le_mul_left n
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        omega
    _ = 3 * n ^ 3 := by ring

end Quads

section Maps
variable [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

open Classical in
/-- Vertices that `f` maps onto vertices. -/
noncomputable def goodIdx (p : Fin n → P) (f : P → P) : Finset (Fin n) :=
  univ.filter fun i => ∃ j, f (p i) = p j

/-- **Rich maps.** Isometries determined by the images of any two distinct points, each mapping at
least `t` vertices onto vertices: `#F · t (t - 1) ≤ 3 n³`. -/
theorem rich_maps_le (p : Fin n → P) (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    (F : Finset (P → P)) (t : ℕ)
    (hiso : ∀ f ∈ F, ∀ x y, dist (f x) (f y) = dist x y)
    (hdet : ∀ f ∈ F, ∀ g ∈ F, ∀ x y, x ≠ y → f x = g x → f y = g y → f = g)
    (hrich : ∀ f ∈ F, t ≤ #(goodIdx p f)) :
    #F * (t * (t - 1)) ≤ 3 * n ^ 3 := by
  classical
  -- a chosen image index
  let c : (P → P) → Fin n → Fin n := fun f i =>
    if h : ∃ j, f (p i) = p j then h.choose else i
  have hc : ∀ f i, i ∈ goodIdx p f → f (p i) = p (c f i) := by
    intro f i hi
    have h : ∃ j, f (p i) = p j := by simpa [goodIdx] using hi
    simp only [c, dif_pos h]
    exact h.choose_spec
  let S := F.sigma fun f => (goodIdx p f).offDiag
  have hS : #F * (t * (t - 1)) ≤ #S := by
    rw [card_sigma]
    calc #F * (t * (t - 1)) = ∑ _f ∈ F, t * (t - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ F, #((goodIdx p f).offDiag) := by
          refine sum_le_sum fun f hf => ?_
          rw [offDiag_card]
          have := hrich f hf
          calc t * (t - 1) ≤ #(goodIdx p f) * (t - 1) := Nat.mul_le_mul_right _ this
            _ ≤ #(goodIdx p f) * (#(goodIdx p f) - 1) :=
                Nat.mul_le_mul_left _ (Nat.sub_le_sub_right this 1)
            _ = #(goodIdx p f) * #(goodIdx p f) - #(goodIdx p f) := by
                rw [Nat.mul_sub_one]
  have hmap : #S ≤ #(quads p) := by
    apply card_le_card_of_injOn (fun s => (s.2, (c s.1 s.2.1, c s.1 s.2.2)))
    · intro s hs
      rw [mem_coe, mem_sigma, mem_offDiag] at hs
      obtain ⟨hf, hi, hj, hij⟩ := hs
      have e1 := hc s.1 s.2.1 hi
      have e2 := hc s.1 s.2.2 hj
      have hd : dist (p (c s.1 s.2.1)) (p (c s.1 s.2.2)) = dist (p s.2.1) (p s.2.2) := by
        rw [← e1, ← e2, hiso s.1 hf]
      rw [mem_coe, mem_quads]
      refine ⟨hij, ?_, hd.symm⟩
      intro heq
      apply hij
      apply hinj
      have heq' : c s.1 s.2.1 = c s.1 s.2.2 := heq
      have : dist (p s.2.1) (p s.2.2) = 0 := by rw [← hd, heq', dist_self]
      exact dist_eq_zero.1 this
    · rintro ⟨f, i, j⟩ hs ⟨g, i', j'⟩ ht h
      rw [mem_coe, mem_sigma, mem_offDiag] at hs ht
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
      have hfg : f = g := by
        apply hdet f hs.1 g ht.1 (p i) (p j) (fun e => hs.2.2.2 (hinj e))
        · rw [hc f i hs.2.1, hc g i ht.2.1, h1]
        · rw [hc f j hs.2.2.1, hc g j ht.2.2.1, h2]
      subst hfg
      rfl
  exact hS.trans (hmap.trans (card_quads_le p hp hinj))

omit [Module.Oriented ℝ V (Fin 2)] in
theorem rotAbout_dist (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (O x y : P) :
    dist (rotAbout o θ O x) (rotAbout o θ O y) = dist x y := by
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, rotAbout, rotAbout, vadd_vsub_vadd_cancel_right,
    ← map_sub, vsub_sub_vsub_cancel_right, LinearIsometryEquiv.norm_map]

omit [Module.Oriented ℝ V (Fin 2)] in
theorem rotAbout_eq_at (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (O x z : P) :
    rotAbout o θ O z = o.rotation θ (z -ᵥ x) +ᵥ rotAbout o θ O x := by
  simp only [rotAbout]
  rw [vadd_vadd, ← map_add, vsub_add_vsub_cancel]

theorem rotAbout_det (o : Orientation ℝ V (Fin 2)) {θ θ' : Real.Angle} {O O' x y : P} (hxy : x ≠ y)
    (hx : rotAbout o θ O x = rotAbout o θ' O' x) (hy : rotAbout o θ O y = rotAbout o θ' O' y) :
    rotAbout o θ O = rotAbout o θ' O' := by
  have hv : y -ᵥ x ≠ 0 := fun h => hxy (vsub_eq_zero_iff_eq.1 h).symm
  have h1 : o.rotation θ (y -ᵥ x) = o.rotation θ' (y -ᵥ x) := by
    have a := rotAbout_eq_at o θ O x y
    have b := rotAbout_eq_at o θ' O' x y
    rw [a, b, hx] at hy
    exact vadd_right_cancel _ hy
  have hθ : θ = θ' := by
    have h2 : o.rotation (-θ' + θ) (y -ᵥ x) = y -ᵥ x := by
      rw [← o.rotation_rotation, h1, o.rotation_rotation, neg_add_cancel, o.rotation_zero]
      rfl
    rcases (o.rotation_eq_self_iff _ _).1 h2 with h | h
    · exact absurd h hv
    · have := congrArg (fun a => θ' + a) h
      simp only [add_zero] at this
      rw [← this]; abel
  subst hθ
  funext z
  rw [rotAbout_eq_at o θ O x z, rotAbout_eq_at o θ O' x z, hx]

/-- **Lemma D.** Rotations (about any centres, by any angles) each mapping at least `t` vertices of a
convex polygon onto vertices number at most `3 n³ / (t (t - 1))`. -/
theorem lemmaD (o : Orientation ℝ V (Fin 2)) (p : Fin n → P) (hp : IsConvexPolygon p)
    (hinj : Function.Injective p) (F : Finset (P → P)) (t : ℕ)
    (hrot : ∀ f ∈ F, ∃ θ O, f = rotAbout o θ O) (hrich : ∀ f ∈ F, t ≤ #(goodIdx p f)) :
    #F * (t * (t - 1)) ≤ 3 * n ^ 3 := by
  refine rich_maps_le p hp hinj F t ?_ ?_ hrich
  · intro f hf x y
    obtain ⟨θ, O, rfl⟩ := hrot f hf
    exact rotAbout_dist o θ O x y
  · intro f hf g hg x y hxy h1 h2
    obtain ⟨θ, O, rfl⟩ := hrot f hf
    obtain ⟨θ', O', rfl⟩ := hrot g hg
    exact rotAbout_det o hxy h1 h2

end Maps

end Erdos982
