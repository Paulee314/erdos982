import Mathlib
import Erdos982.Geometry
import Erdos982.LemmaThreeGeom
import Erdos982.RotationRigid

/-!
# Lemma A: a translation moves at most two vertices of a convex polygon onto vertices

`translationRigid_of_convex : IsConvexPolygon p → TranslationRigid p` discharges the hypothesis of
`RotationRigid.lean` (statement audit, 20 Nov 2026).

Proof. Signed areas `T p i j k = ω (p i - p j) (p k - p j)` are positive on increasing triples, so
nonzero on distinct triples, and each vertex `j` has a neighbour `k` such that all other vertices
lie strictly on one side of the line `jk` (`exists_support`). Hence no vertex is a positive
combination of two or more other vertices (`no_combo`).

Suppose `a, b, c` are distinct and `a + w, b + w, c + w` are vertices (`w ≠ 0`). Offsets
`f(x) = ω w x` are constant along `w`. Two equal offsets put three vertices on a line
(`same_offset`). Otherwise order them `f a < f b < f c`; the line through `b` parallel to `w` meets
the parallelogram `a, a+w, c+w, c` in `[q, q+w]`, `q = a + t (c - a)`, and `b = q + s w`. Each of
the seven positions of `s` (`< -1, = -1, (-1,0), 0, (0,1), 1, > 1`) makes `b` or `b + w` a positive
combination of other vertices (`core`).
-/

open Finset EuclideanGeometry

namespace Erdos982

variable {V P : Type*} {n : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

namespace LemmaA

set_option quotPrecheck false in
local notation "ω" =>
  Orientation.areaForm (Module.Oriented.positiveOrientation : Orientation ℝ V (Fin 2))

theorem ω_swap (u v : V) : ω u v = -ω v u := Orientation.areaForm_swap _ u v

theorem ω_self (u : V) : ω u u = 0 := Orientation.areaForm_apply_self _ u

/-- Signed area at `p j` of the triangle `p i, p j, p k`. -/
noncomputable def T (p : Fin n → P) (i j k : Fin n) : ℝ := ω (p i -ᵥ p j) (p k -ᵥ p j)

theorem T_swap (p : Fin n → P) (i j k : Fin n) : T p i j k = -T p k j i := ω_swap _ _

theorem T_cyc (p : Fin n → P) (i j k : Fin n) : T p i j k = T p j k i := by
  unfold T
  have h1 : p j -ᵥ p k = -(p k -ᵥ p j) := (neg_vsub_eq_vsub_rev _ _).symm
  have h2 : p i -ᵥ p k = (p i -ᵥ p j) - (p k -ᵥ p j) := (vsub_sub_vsub_cancel_right _ _ _).symm
  rw [h1, h2, map_neg, LinearMap.neg_apply, map_sub, ω_self, sub_zero,
    ω_swap (p i -ᵥ p j) (p k -ᵥ p j)]

theorem T_pos {p : Fin n → P} (hp : IsCcwConvexPolygon p) {i j k : Fin n} (hij : i < j)
    (hjk : j < k) : 0 < T p i j k := by
  have h := hp hij hjk
  rw [EuclideanGeometry.oangle, oangle_sign_eq_sign_areaForm] at h
  exact sign_eq_one_iff.1 h

theorem T_ne_zero {p : Fin n → P} (hp : IsCcwConvexPolygon p) {i j k : Fin n} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) : T p i j k ≠ 0 := by
  have e1 := T_swap p i j k
  have e2 := T_cyc p i k j
  have e3 := T_cyc p k i j
  have e4 := T_swap p j i k
  have e5 := T_cyc p i j k
  intro h
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
  · linarith [T_pos hp h1 h2]
  · exact absurd (h1.trans h2) (not_lt.2 h3.le)
  · linarith [T_pos hp h3 h2]
  · linarith [T_pos hp h3 h1]
  · linarith [T_pos hp h1 h3]
  · linarith [T_pos hp h2 h3]
  · exact absurd (h2.trans h1) (not_lt.2 h3.le)
  · linarith [T_pos hp h2 h1]

/-- Each vertex `j` has another vertex `k` with all remaining vertices strictly on one side of
the line `jk`. -/
theorem exists_support {p : Fin n → P} (hp : IsCcwConvexPolygon p) (j : Fin n) (hn : 2 ≤ n) :
    ∃ k, k ≠ j ∧ ((∀ m, m ≠ j → m ≠ k → 0 < T p m j k) ∨
      (∀ m, m ≠ j → m ≠ k → T p m j k < 0)) := by
  by_cases h : j.val + 1 < n
  · refine ⟨⟨j.val + 1, h⟩, ?_, Or.inl ?_⟩
    · intro e
      have := congrArg Fin.val e
      simp at this
    · intro m hmj hmk
      have hmj' : m.val ≠ j.val := fun e => hmj (Fin.ext e)
      have hmk' : m.val ≠ j.val + 1 := fun e => hmk (Fin.ext e)
      have hjk : j < (⟨j.val + 1, h⟩ : Fin n) := Fin.lt_def.2 (by simp)
      rcases lt_or_gt_of_ne hmj' with h1 | h1
      · exact T_pos hp (Fin.lt_def.2 h1) hjk
      · have h2 : (⟨j.val + 1, h⟩ : Fin n) < m := Fin.lt_def.2 (by simp only; omega)
        rw [T_cyc]
        exact T_pos hp hjk h2
  · have hj : j.val + 1 = n := by have := j.isLt; omega
    refine ⟨⟨j.val - 1, by omega⟩, ?_, Or.inr ?_⟩
    · intro e
      have := congrArg Fin.val e
      simp only at this
      omega
    · intro m hmj hmk
      have hmj' : m.val ≠ j.val := fun e => hmj (Fin.ext e)
      have hmk' : m.val ≠ j.val - 1 := fun e => hmk (Fin.ext e)
      have hm := m.isLt
      have h1 : m < (⟨j.val - 1, by omega⟩ : Fin n) := Fin.lt_def.2 (by simp only; omega)
      have h2 : (⟨j.val - 1, by omega⟩ : Fin n) < j := Fin.lt_def.2 (by simp only; omega)
      have := T_pos hp h1 h2
      have e1 := T_swap p m j ⟨j.val - 1, by omega⟩
      have e2 := T_cyc p m ⟨j.val - 1, by omega⟩ j
      linarith

/-- No vertex is a positive combination of two or more other vertices. -/
theorem no_combo {p : Fin n → P} (hp : IsCcwConvexPolygon p) (O : P) {j m₁ m₂ m₃ m₄ : Fin n}
    (h12 : m₁ ≠ m₂) (h1 : m₁ ≠ j) (h2 : m₂ ≠ j) (h3 : m₃ ≠ j) (h4 : m₄ ≠ j)
    {l₁ l₂ l₃ l₄ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃) (hl₄ : 0 ≤ l₄)
    (h : l₁ • ((p m₁ -ᵥ O) - (p j -ᵥ O)) + l₂ • ((p m₂ -ᵥ O) - (p j -ᵥ O)) +
      l₃ • ((p m₃ -ᵥ O) - (p j -ᵥ O)) + l₄ • ((p m₄ -ᵥ O) - (p j -ᵥ O)) = 0) : False := by
  simp only [vsub_sub_vsub_cancel_right] at h
  have hn : 2 ≤ n := by
    have := m₁.isLt
    have := m₂.isLt
    have : m₁.val ≠ m₂.val := fun e => h12 (Fin.ext e)
    omega
  obtain ⟨k, -, hk⟩ := exists_support hp j hn
  have hT : l₁ * T p m₁ j k + l₂ * T p m₂ j k + l₃ * T p m₃ j k + l₄ * T p m₄ j k = 0 := by
    have := congrArg (fun v => ω v (p k -ᵥ p j)) h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      map_zero, LinearMap.zero_apply] at this
    exact this
  have hkk : T p k j k = 0 := ω_self _
  rcases hk with hk | hk
  · have hnn : ∀ m, m ≠ j → 0 ≤ T p m j k := fun m hm => by
      by_cases hmk : m = k
      · rw [hmk, hkk]
      · exact (hk m hm hmk).le
    have hpos : 0 < l₁ * T p m₁ j k + l₂ * T p m₂ j k := by
      by_cases hm1 : m₁ = k
      · have hm2 : m₂ ≠ k := fun e => h12 (hm1.trans e.symm)
        have := mul_pos hl₂ (hk m₂ h2 hm2)
        have := mul_nonneg hl₁.le (hnn m₁ h1)
        linarith
      · have := mul_pos hl₁ (hk m₁ h1 hm1)
        have := mul_nonneg hl₂.le (hnn m₂ h2)
        linarith
    have := mul_nonneg hl₃ (hnn m₃ h3)
    have := mul_nonneg hl₄ (hnn m₄ h4)
    linarith
  · have hnp : ∀ m, m ≠ j → 0 ≤ -T p m j k := fun m hm => by
      by_cases hmk : m = k
      · rw [hmk, hkk, neg_zero]
      · exact (neg_pos.2 (hk m hm hmk)).le
    have hpos : 0 < l₁ * -T p m₁ j k + l₂ * -T p m₂ j k := by
      by_cases hm1 : m₁ = k
      · have hm2 : m₂ ≠ k := fun e => h12 (hm1.trans e.symm)
        have := mul_pos hl₂ (neg_pos.2 (hk m₂ h2 hm2))
        have := mul_nonneg hl₁.le (hnp m₁ h1)
        linarith
      · have := mul_pos hl₁ (neg_pos.2 (hk m₁ h1 hm1))
        have := mul_nonneg hl₂.le (hnp m₂ h2)
        linarith
    have := mul_nonneg hl₃ (hnp m₃ h3)
    have := mul_nonneg hl₄ (hnp m₄ h4)
    nlinarith

/-- In dimension 2, a vector with `ω w v = 0` is a multiple of `w ≠ 0`. -/
theorem eq_smul_of_ω_eq_zero {w v : V} (hw : w ≠ 0) (h : ω w v = 0) :
    v = (inner ℝ w v / ‖w‖ ^ 2) • w := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have hi : inner ℝ w (v - (inner ℝ w v / ‖w‖ ^ 2) • w) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hw2, sub_self]
  have ha : ω w (v - (inner ℝ w v / ‖w‖ ^ 2) • w) = 0 := by
    rw [map_sub, map_smul, ω_self, h, smul_zero, sub_zero]
  have key : inner ℝ w (v - (inner ℝ w v / ‖w‖ ^ 2) • w) ^ 2 +
      ω w (v - (inner ℝ w v / ‖w‖ ^ 2) • w) ^ 2 =
      ‖w‖ ^ 2 * ‖v - (inner ℝ w v / ‖w‖ ^ 2) • w‖ ^ 2 :=
    Orientation.inner_sq_add_areaForm_sq _ w _
  rw [hi, ha] at key
  have hm : ‖w‖ ^ 2 * ‖v - (inner ℝ w v / ‖w‖ ^ 2) • w‖ ^ 2 = 0 := by
    rw [← key]; norm_num
  rcases mul_eq_zero.1 hm with h' | h'
  · exact absurd h' hw2
  · exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h'))

/-- Two of the translated vertices with equal offset put three vertices on a line. -/
theorem same_offset {p : Fin n → P} (hp : IsCcwConvexPolygon p) {w : V} (hw : w ≠ 0)
    {x y x' y' : Fin n} (hxy : x ≠ y) (hx : p x' = w +ᵥ p x) (hy : p y' = w +ᵥ p y)
    (h0 : ω w (p y -ᵥ p x) = 0) : False := by
  have hX' : p x' -ᵥ p x = w := by rw [hx, vadd_vsub]
  have hx'x : x' ≠ x := by
    intro e
    rw [e, vsub_self] at hX'
    exact hw hX'.symm
  by_cases hyx' : y = x'
  · have hY : p y -ᵥ p x = w := by rw [hyx', hX']
    have hY' : p y' -ᵥ p x = w + w := by rw [hy, vadd_vsub_assoc, hY]
    have hy'x : y' ≠ x := by
      intro e
      rw [e, vsub_self] at hY'
      apply hw
      have h2 : (2 : ℝ) • w = 0 := by rw [two_smul]; exact hY'.symm
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have hy'y : y' ≠ y := by
      intro e
      have h := hy
      rw [e] at h
      have := congrArg (fun z => z -ᵥ p y) h
      simp only [vsub_self, vadd_vsub] at this
      exact hw this.symm
    apply T_ne_zero hp hy'x hxy hy'y
    show ω (p y' -ᵥ p x) (p y -ᵥ p x) = 0
    rw [hY', hY, map_add, LinearMap.add_apply, ω_self, add_zero]
  · have hx'y : x' ≠ y := fun e => hyx' e.symm
    apply T_ne_zero hp hx'x hxy hx'y
    show ω (p x' -ᵥ p x) (p y -ᵥ p x) = 0
    rw [hX', h0]

/-- Strictly increasing offsets `f a < f b < f c`: impossible. -/
theorem core {p : Fin n → P} (hp : IsCcwConvexPolygon p) {w : V} (hw : w ≠ 0)
    {a b c a' b' c' : Fin n} (ha : p a' = w +ᵥ p a) (hb : p b' = w +ᵥ p b)
    (hc : p c' = w +ᵥ p c) (O : P) (h1 : ω w (p a -ᵥ O) < ω w (p b -ᵥ O))
    (h2 : ω w (p b -ᵥ O) < ω w (p c -ᵥ O)) : False := by
  have off : ∀ x y : P, ω w (y -ᵥ x) = ω w (y -ᵥ O) - ω w (x -ᵥ O) := fun x y => by
    rw [← vsub_sub_vsub_cancel_right y x O, map_sub]
  have hfb : 0 < ω w (p b -ᵥ p a) := by rw [off]; linarith
  have hfc : ω w (p b -ᵥ p a) < ω w (p c -ᵥ p a) := by rw [off (p a) (p b), off (p a) (p c)]; linarith
  -- vectors from `p a`
  have hXa : p a -ᵥ p a = 0 := vsub_self _
  have hXa' : p a' -ᵥ p a = w := by rw [ha, vadd_vsub]
  have hXb' : p b' -ᵥ p a = (p b -ᵥ p a) + w := by rw [hb, vadd_vsub_assoc, add_comm]
  have hXc' : p c' -ᵥ p a = (p c -ᵥ p a) + w := by rw [hc, vadd_vsub_assoc, add_comm]
  -- offsets from `p a`
  have Fa : ω w (p a -ᵥ p a) = 0 := by rw [vsub_self, map_zero]
  have Fa' : ω w (p a' -ᵥ p a) = 0 := by rw [hXa', ω_self]
  have Fb' : ω w (p b' -ᵥ p a) = ω w (p b -ᵥ p a) := by rw [hXb', map_add, ω_self, add_zero]
  have Fc' : ω w (p c' -ᵥ p a) = ω w (p c -ᵥ p a) := by rw [hXc', map_add, ω_self, add_zero]
  have ne_of : ∀ x y : Fin n, ω w (p x -ᵥ p a) ≠ ω w (p y -ᵥ p a) → x ≠ y :=
    fun x y h e => h (by rw [e])
  have hac : a ≠ c := ne_of a c (by rw [Fa]; linarith)
  have hab : a ≠ b := ne_of a b (by rw [Fa]; linarith)
  have hcb : c ≠ b := ne_of c b (by linarith)
  have ha'b : a' ≠ b := ne_of a' b (by rw [Fa']; linarith)
  have hc'b : c' ≠ b := ne_of c' b (by rw [Fc']; linarith)
  have ha'c' : a' ≠ c' := ne_of a' c' (by rw [Fa', Fc']; linarith)
  have hab' : a ≠ b' := ne_of a b' (by rw [Fa, Fb']; linarith)
  have hcb' : c ≠ b' := ne_of c b' (by rw [Fb']; linarith)
  have ha'b' : a' ≠ b' := ne_of a' b' (by rw [Fa', Fb']; linarith)
  have hc'b' : c' ≠ b' := ne_of c' b' (by rw [Fc', Fb']; linarith)
  have hbb' : b ≠ b' := by
    intro e
    have h := hb
    rw [← e] at h
    have := congrArg (fun z => z -ᵥ p b) h
    simp only [vsub_self, vadd_vsub] at this
    exact hw this.symm
  -- the middle chord: `p b - p a = t (p c - p a) + s w`
  have hfc0 : 0 < ω w (p c -ᵥ p a) := by linarith
  set t := ω w (p b -ᵥ p a) / ω w (p c -ᵥ p a) with ht
  have ht0 : 0 < t := div_pos hfb hfc0
  have ht1 : t < 1 := (div_lt_one hfc0).2 hfc
  have htc : t * ω w (p c -ᵥ p a) = ω w (p b -ᵥ p a) := div_mul_cancel₀ _ hfc0.ne'
  have hv0 : ω w ((p b -ᵥ p a) - t • (p c -ᵥ p a)) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, htc, sub_self]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (p b -ᵥ p a) - t • (p c -ᵥ p a) = s • w :=
    ⟨_, eq_smul_of_ω_eq_zero hw hv0⟩
  have hXb : p b -ᵥ p a = t • (p c -ᵥ p a) + s • w := by rw [← hs]; abel
  clear_value t
  rcases lt_trichotomy s 0 with hs0 | hs0 | hs0
  · rcases lt_trichotomy s (-1) with hs1 | hs1 | hs1
    · -- `s < -1`: `b + w` lies between `b` and `q`
      exact no_combo hp (p a) (j := b') (m₁ := a) (m₂ := c) (m₃ := b) (m₄ := a)
        hac hab' hcb' hbb' hab' (l₁ := 1 - t) (l₂ := t) (l₃ := -(s + 1)) (l₄ := 0)
        (by linarith) ht0 (by linarith) le_rfl
        (by rw [hXa, hXb', hXb]; module)
    · -- `s = -1`: `b + w = q` lies on the chord `ac`
      subst hs1
      exact no_combo hp (p a) (j := b') (m₁ := a) (m₂ := c) (m₃ := a) (m₄ := a)
        hac hab' hcb' hab' hab' (l₁ := 1 - t) (l₂ := t) (l₃ := 0) (l₄ := 0)
        (by linarith) ht0 le_rfl le_rfl
        (by rw [hXa, hXb', hXb]; module)
    · -- `-1 < s < 0`: `b + w` inside the parallelogram
      exact no_combo hp (p a) (j := b') (m₁ := a) (m₂ := c) (m₃ := a') (m₄ := c')
        hac hab' hcb' ha'b' hc'b'
        (l₁ := (1 - t) * -s) (l₂ := t * -s) (l₃ := (1 - t) * (s + 1)) (l₄ := t * (s + 1))
        (mul_pos (by linarith) (by linarith)) (mul_pos ht0 (by linarith))
        (mul_nonneg (by linarith) (by linarith)) (mul_nonneg ht0.le (by linarith))
        (by rw [hXa, hXa', hXc', hXb', hXb]; module)
  · -- `s = 0`: `b = q` lies on the chord `ac`
    subst hs0
    exact no_combo hp (p a) (j := b) (m₁ := a) (m₂ := c) (m₃ := a) (m₄ := a)
      hac hab hcb hab hab (l₁ := 1 - t) (l₂ := t) (l₃ := 0) (l₄ := 0)
      (by linarith) ht0 le_rfl le_rfl
      (by rw [hXa, hXb]; module)
  · rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
    · -- `0 < s < 1`: `b` inside the parallelogram
      exact no_combo hp (p a) (j := b) (m₁ := a) (m₂ := c) (m₃ := a') (m₄ := c')
        hac hab hcb ha'b hc'b
        (l₁ := (1 - t) * (1 - s)) (l₂ := t * (1 - s)) (l₃ := (1 - t) * s) (l₄ := t * s)
        (mul_pos (by linarith) (by linarith)) (mul_pos ht0 (by linarith))
        (mul_nonneg (by linarith) hs0.le) (mul_nonneg ht0.le hs0.le)
        (by rw [hXa, hXa', hXc', hXb]; module)
    · -- `s = 1`: `b = q + w` lies on the chord `a'c'`
      subst hs1
      exact no_combo hp (p a) (j := b) (m₁ := a') (m₂ := c') (m₃ := a') (m₄ := a')
        ha'c' ha'b hc'b ha'b ha'b (l₁ := 1 - t) (l₂ := t) (l₃ := 0) (l₄ := 0)
        (by linarith) ht0 le_rfl le_rfl
        (by rw [hXa', hXc', hXb]; module)
    · -- `s > 1`: `b` lies between `q + w` and `b + w`
      exact no_combo hp (p a) (j := b) (m₁ := a') (m₂ := c') (m₃ := b') (m₄ := a')
        ha'c' ha'b hc'b hbb'.symm ha'b (l₁ := 1 - t) (l₂ := t) (l₃ := s - 1) (l₄ := 0)
        (by linarith) ht0 (by linarith) le_rfl
        (by rw [hXa', hXc', hXb', hXb]; module)

theorem translationRigid_of_ccw {p : Fin n → P} (hp : IsCcwConvexPolygon p) :
    TranslationRigid p := by
  classical
  intro w hw
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨c', hc'⟩ := hc
  have off : ∀ x y : P, ω w (y -ᵥ x) = ω w (y -ᵥ p a) - ω w (x -ᵥ p a) := fun x y => by
    rw [← vsub_sub_vsub_cancel_right y x (p a), map_sub]
  have Fa : ω w (p a -ᵥ p a) = 0 := by rw [vsub_self, map_zero]
  rcases lt_trichotomy (ω w (p a -ᵥ p a)) (ω w (p b -ᵥ p a)) with h1 | h1 | h1 <;>
  rcases lt_trichotomy (ω w (p b -ᵥ p a)) (ω w (p c -ᵥ p a)) with h2 | h2 | h2 <;>
  rcases lt_trichotomy (ω w (p a -ᵥ p a)) (ω w (p c -ᵥ p a)) with h3 | h3 | h3 <;>
  first
  | exact same_offset hp hw hab ha' hb' (by rw [off (p a) (p b)]; linarith)
  | exact same_offset hp hw hac ha' hc' (by rw [off (p a) (p c)]; linarith)
  | exact same_offset hp hw hbc hb' hc' (by rw [off (p b) (p c)]; linarith)
  | exact core hp hw ha' hb' hc' (p a) (by assumption) (by assumption)
  | exact core hp hw ha' hc' hb' (p a) (by assumption) (by assumption)
  | exact core hp hw hb' ha' hc' (p a) (by assumption) (by assumption)
  | exact core hp hw hb' hc' ha' (p a) (by assumption) (by assumption)
  | exact core hp hw hc' ha' hb' (p a) (by assumption) (by assumption)
  | exact core hp hw hc' hb' ha' (p a) (by assumption) (by assumption)

end LemmaA

/-- **Lemma A.** A nonzero translation maps at most two vertices of a convex polygon onto
vertices. This discharges the hypothesis `TranslationRigid` of `RotationRigid.lean`. -/
theorem translationRigid_of_convex {p : Fin n → P} (hp : IsConvexPolygon p) :
    TranslationRigid p := by
  rcases hp with hp | hp
  · exact LemmaA.translationRigid_of_ccw hp
  · have hq := LemmaA.translationRigid_of_ccw hp
    classical
    intro w hw
    refine le_trans ?_ (hq w hw)
    apply Finset.card_le_card_of_injOn (fun i => -i)
    · intro i hi
      have hi' := Finset.mem_coe.1 hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      obtain ⟨j, hj⟩ := hi'
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, -j, by simpa using hj⟩
    · intro i _ j _ h
      exact neg_injective h

open Finset in
/-- **Lemma C, unconditional.** For a convex polygon and a fixed angle `θ ≠ 0`, if each centre
in `C` gives a rotation mapping at least `t` vertices onto vertices, then
`#C * t ≤ n + #C² - #C`. (Lemma A is now proved, not assumed.) -/
theorem rich_rotation_centres_convex (o : Orientation ℝ V (Fin 2)) {p : Fin n → P}
    (hp : IsConvexPolygon p) (hinj : Function.Injective p) {θ : Real.Angle} (hθ : θ ≠ 0)
    (C : Finset P) (t : ℕ) (ht : ∀ O ∈ C, t ≤ #(imgIdx p (rotAbout o θ O))) :
    #C * t ≤ n + #C * #C - #C :=
  rich_rotation_centres o p hinj (translationRigid_of_convex hp) hθ C t ht

end Erdos982
