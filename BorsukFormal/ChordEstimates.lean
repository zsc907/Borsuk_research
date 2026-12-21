module

public import BorsukFormal.CenterSelection

@[expose] public section

open scoped RealInnerProductSpace

namespace BorsukFormal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Coordinates relative to a unit chord midpoint. The first axis is oriented towards the
center, and the second towards the second endpoint of the chord. -/
structure ChordPoint (W : Type*) where
  xi : ℝ
  z : ℝ
  w : W

namespace ChordPoint

noncomputable def normSq (x : ChordPoint W) : ℝ := x.xi ^ 2 + x.z ^ 2 + ‖x.w‖ ^ 2

noncomputable def distSq (x y : ChordPoint W) : ℝ :=
  (x.xi - y.xi) ^ 2 + (x.z - y.z) ^ 2 + ‖x.w - y.w‖ ^ 2

noncomputable def slack (x : ChordPoint W) : ℝ := 1 / 2 - |x.z|

/-- The two inequalities coming from the endpoint balls and the central cutoff ball. -/
def InCut (β h : ℝ) (x : ChordPoint W) : Prop :=
  x.normSq ≤ 1 / 4 + x.slack ∧
    x.normSq ≤ 1 / 4 + 2 * β * x.xi - 2 * h * (x.z + 1 / 2)

omit [InnerProductSpace ℝ W] in
theorem abs_z_le_half {β h : ℝ} {x : ChordPoint W} (hx : x.InCut β h) : |x.z| ≤ 1 / 2 := by
  have h := hx.1
  have hz : x.z ^ 2 = |x.z| ^ 2 := (sq_abs _).symm
  change x.xi ^ 2 + x.z ^ 2 + ‖x.w‖ ^ 2 ≤ 1 / 4 + (1 / 2 - |x.z|) at h
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0 < |x.z| + 3 / 2 by positivity)
  nlinarith only [h, hz, hp, sq_nonneg x.xi, sq_nonneg ‖x.w‖]

omit [InnerProductSpace ℝ W] in
theorem slack_bounds {β h : ℝ} {x : ChordPoint W} (hx : x.InCut β h) :
    0 ≤ x.slack ∧ x.slack ≤ 1 / 2 :=
  ⟨sub_nonneg.mpr (abs_z_le_half hx), sub_le_self _ (abs_nonneg _)⟩

omit [InnerProductSpace ℝ W] in
theorem slack_eq_zero {β h : ℝ} {x : ChordPoint W} (hx : x.InCut β h) (h0 : x.slack = 0) :
    x.xi = 0 ∧ (x.z = -(1 / 2) ∨ x.z = 1 / 2) ∧ x.w = 0 := by
  have habs : |x.z| = 1 / 2 := by dsimp [slack] at h0; linarith
  have hz : x.z ^ 2 = (1 / 2) ^ 2 := by rw [← sq_abs, habs]
  have hb := hx.1
  rw [h0, add_zero] at hb
  change x.xi ^ 2 + x.z ^ 2 + ‖x.w‖ ^ 2 ≤ 1 / 4 at hb
  have hx0 : x.xi ^ 2 = 0 := by nlinarith only [hz, hb, sq_nonneg x.xi, sq_nonneg ‖x.w‖]
  have hw0 : ‖x.w‖ ^ 2 = 0 := by nlinarith only [hz, hb, sq_nonneg x.xi, sq_nonneg ‖x.w‖]
  refine ⟨(pow_eq_zero_iff (by decide)).mp hx0, ?_,
    norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hw0)⟩
  rcases le_total x.z 0 with hn | hp
  · rw [abs_of_nonpos hn] at habs
    exact Or.inl (by linarith)
  · rw [abs_of_nonneg hp] at habs
    exact Or.inr habs

private noncomputable def residual (β : ℝ) (x : ChordPoint W) : ℝ :=
  1 / 4 + x.slack - max (x.slack - 2 * β * x.xi) 0 - x.normSq

omit [InnerProductSpace ℝ W] in
private theorem residual_nonneg {β h : ℝ} (hh : 0 ≤ h) {x : ChordPoint W}
    (hx : x.InCut β h) : 0 ≤ x.residual β := by
  have hz : 0 ≤ x.z + 1 / 2 := by linarith [neg_abs_le x.z, abs_z_le_half hx]
  have ht : 0 ≤ 2 * h * (x.z + 1 / 2) := by positivity
  unfold residual
  rw [sub_nonneg, le_sub_iff_add_le, ← le_sub_iff_add_le']
  exact max_le (by linarith [hx.2]) (by linarith [hx.1])

private theorem dist_identity (β : ℝ) (x y : ChordPoint W) :
    1 - x.distSq y = max (x.slack - 2 * β * x.xi) 0 + max (y.slack - 2 * β * y.xi) 0 +
      2 * x.xi * y.xi - 2 * x.slack * y.slack + x.residual β + y.residual β +
      2 * (x.z * y.z + |x.z| * |y.z|) + 2 * ⟪x.w, y.w⟫ := by
  simp only [distSq, norm_sub_sq_real, slack, residual, normSq]
  ring

private theorem clipping_bound {u v a b : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -2 * a * b ≤ max (u - a) 0 + max (v - b) 0 - 2 * u * v := by
  let u' := min u a
  let v' := min v b
  have hu0 : 0 ≤ u' := le_min hu ha
  have hv0 : 0 ≤ v' := le_min hv hb
  have hule : u' ≤ 1 / 2 := (min_le_left ..).trans hu'
  have h₁ : max (u - a) 0 = u - u' := by
    rcases le_total u a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), show u' = u from min_eq_left h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), show u' = a from min_eq_right h]
  have h₂ : max (v - b) 0 = v - v' := by
    rcases le_total v b with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), show v' = v from min_eq_left h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), show v' = b from min_eq_right h]
  have h₃ : 0 ≤ (u - u') * (1 - 2 * v) := by
    exact mul_nonneg (sub_nonneg.mpr (min_le_left ..)) (by linarith)
  have h₄ : 0 ≤ (v - v') * (1 - 2 * u') := by
    exact mul_nonneg (sub_nonneg.mpr (min_le_left ..)) (by linarith)
  have h₅ : u' * v' ≤ a * b := mul_le_mul (min_le_right ..) (min_le_right ..) hv0 ha
  rw [h₁, h₂]
  nlinarith only [h₃, h₄, h₅]

/-- The strict distance slack of two points in the positive half of the cut with
nonnegative transverse inner product, formula (5) of the proof. -/
theorem dist_slack_ge {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) {x y : ChordPoint W}
    (hx : x.InCut β h) (hy : y.InCut β h) (hx0 : 0 ≤ x.xi) (hy0 : 0 ≤ y.xi)
    (hw : 0 ≤ ⟪x.w, y.w⟫) :
    2 * (1 - 4 * β ^ 2) * x.xi * y.xi ≤ 1 - x.distSq y := by
  have hc := clipping_bound (slack_bounds hx).1 (slack_bounds hx).2
    (slack_bounds hy).1 (slack_bounds hy).2
    (show 0 ≤ 2 * β * x.xi by positivity) (show 0 ≤ 2 * β * y.xi by positivity)
  have habs : 0 ≤ x.z * y.z + |x.z| * |y.z| := by
    rw [← abs_mul]
    linarith only [neg_abs_le (x.z * y.z)]
  rw [dist_identity β]
  nlinarith only [hc, residual_nonneg hh hx, residual_nonneg hh hy, habs, hw]

omit [InnerProductSpace ℝ W] in
/-- On the nonpositive half, the cut is contained in the midpoint ball. -/
theorem nonpos_normSq_le {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) {x : ChordPoint W}
    (hx : x.InCut β h) (hx0 : x.xi ≤ 0) : x.normSq ≤ 1 / 4 := by
  have hz : 0 ≤ x.z + 1 / 2 := by linarith [neg_abs_le x.z, abs_z_le_half hx]
  have ha := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * β by positivity) hx0
  have hb : 0 ≤ 2 * h * (x.z + 1 / 2) := by positivity
  linarith only [hx.2, ha, hb]

omit [InnerProductSpace ℝ W] in
/-- When the active endpoints are at different radii, any point of the nonpositive half
on the midpoint sphere is the chosen inner endpoint. -/
theorem nonpos_boundary_eq_endpoint {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) {x : ChordPoint W}
    (hx : x.InCut β h) (hx0 : x.xi ≤ 0) (he : x.normSq = 1 / 4) :
    x.xi = 0 ∧ x.z = -(1 / 2) ∧ x.w = 0 := by
  have hz : 0 ≤ x.z + 1 / 2 := by linarith [neg_abs_le x.z, abs_z_le_half hx]
  have ha := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * β by positivity) hx0
  have hmul : 2 * h * (x.z + 1 / 2) ≤ 0 := by linarith [hx.2]
  have hb : x.z = -(1 / 2) := by
    have hz' := nonpos_of_mul_nonpos_right hmul (by positivity : 0 < 2 * h)
    linarith
  obtain ⟨hxi, _, hw⟩ := slack_eq_zero hx (by simp [slack, hb])
  exact ⟨hxi, hb, hw⟩

/-- The inner endpoint of the chosen chord, in midpoint coordinates. -/
noncomputable def leftEndpoint : ChordPoint W := ⟨0, -(1 / 2), 0⟩

/-- The other endpoint of the chosen chord, in midpoint coordinates. -/
noncomputable def rightEndpoint : ChordPoint W := ⟨0, 1 / 2, 0⟩

omit [InnerProductSpace ℝ W] in
theorem distSq_leftEndpoint (x : ChordPoint W) :
    x.distSq leftEndpoint = x.normSq + x.z + 1 / 4 := by
  simp only [distSq, normSq, leftEndpoint, sub_zero, sub_neg_eq_add]
  ring

omit [InnerProductSpace ℝ W] in
theorem distSq_rightEndpoint (x : ChordPoint W) :
    x.distSq rightEndpoint = x.normSq - x.z + 1 / 4 := by
  simp only [distSq, normSq, rightEndpoint, sub_zero]
  ring

/-- Formula (7). Here `x.z + 1/2` is the coordinate along the chord from its inner endpoint. -/
theorem nonpos_dist_slack {β : ℝ} {x y : ChordPoint W} (hx : x.InCut β 0)
    (hy : y.distSq leftEndpoint ≤ 1) (hw : 0 ≤ ⟪x.w, y.w⟫) :
    (2 * (y.z + 1 / 2) - 1) * (x.z + 1 / 2) + 2 * (β - y.xi) * (-x.xi) ≤
      1 - x.distSq y := by
  rw [distSq_leftEndpoint] at hy
  have hd : x.distSq y = x.normSq + y.normSq -
      2 * (x.xi * y.xi + x.z * y.z + ⟪x.w, y.w⟫) := by
    simp only [distSq, normSq, norm_sub_sq_real]
    ring
  have hcut := hx.2
  rw [hd]
  nlinarith only [hcut, hy, hw]

omit [InnerProductSpace ℝ W] in
theorem left_neighbor_bounds {β : ℝ} {y : ChordPoint W} (hy : y.InCut β 0)
    (hpy : y.distSq leftEndpoint = 1) :
    1 / 2 ≤ y.z + 1 / 2 ∧ y.z + 1 / 2 ≤ 1 ∧ 1 - (y.z + 1 / 2) ≤ 2 * β * y.xi := by
  rw [distSq_leftEndpoint] at hpy
  have hz := abs_z_le_half hy
  have hn := hy.1
  have hc := hy.2
  change _ ≤ 1 / 4 + (1 / 2 - |y.z|) at hn
  constructor
  · linarith [abs_nonneg y.z]
  · exact ⟨by linarith [le_abs_self y.z], by linarith⟩

omit [InnerProductSpace ℝ W] in
theorem left_neighbor_dist_eq_one {y : ChordPoint W} (hpy : y.distSq leftEndpoint = 1) :
    (y.z + 1 / 2) ^ 2 + y.xi ^ 2 + ‖y.w‖ ^ 2 = 1 := by
  simpa only [distSq, leftEndpoint, sub_zero, sub_neg_eq_add, add_comm (y.xi ^ 2)] using hpy

omit [InnerProductSpace ℝ W] in
theorem nonpos_boundary_xi_eq_zero {β : ℝ} (hβ : 0 < β) {x : ChordPoint W}
    (hx : x.InCut β 0) (hx0 : x.xi ≤ 0) (he : x.normSq = 1 / 4) : x.xi = 0 := by
  have hcut := hx.2
  have hmul : 0 ≤ (2 * β) * x.xi := by linarith
  exact le_antisymm hx0 (nonneg_of_mul_nonneg_right hmul (by positivity))

/-- The only candidate types for a non-endpoint unit chord in one acute transverse block. -/
theorem eqDist_one_types {β : ℝ} (hβ : 0 < β) (hβ' : 4 * β ^ 2 < 1)
    {x y : ChordPoint W} (hx : x.InCut β 0) (hy : y.InCut β 0)
    (hx0 : 0 ≤ x.xi) (hy0 : 0 ≤ y.xi) (hu : 0 < x.slack) (hv : 0 < y.slack)
    (hw : 0 ≤ ⟪x.w, y.w⟫) (hed : x.distSq y = 1) :
    (x.xi = 0 ∧ x.normSq = 1 / 4 ∧ y.z = 0 ∧ y.normSq = 3 / 4 ∧ ⟪x.w, y.w⟫ = 0) ∨
    (y.xi = 0 ∧ y.normSq = 1 / 4 ∧ x.z = 0 ∧ x.normSq = 3 / 4 ∧ ⟪y.w, x.w⟫ = 0) := by
  have hslack := dist_slack_ge hβ.le le_rfl hx hy hx0 hy0 hw
  have hc : 0 < 2 * (1 - 4 * β ^ 2) := by linarith
  have hz : x.xi * y.xi = 0 := by
    apply le_antisymm _ (mul_nonneg hx0 hy0)
    apply nonpos_of_mul_nonpos_right (a := 2 * (1 - 4 * β ^ 2)) _ hc
    linarith only [hslack, hed]
  have hlocal {a b : ChordPoint W} (ha : a.InCut β 0) (hb : b.InCut β 0)
      (ha0 : a.xi = 0) (hs : 0 < a.slack) (hw : 0 ≤ ⟪a.w, b.w⟫) (hed : a.distSq b = 1) :
      a.xi = 0 ∧ a.normSq = 1 / 4 ∧ b.z = 0 ∧ b.normSq = 3 / 4 ∧ ⟪a.w, b.w⟫ = 0 := by
    have hEq := dist_identity β a b
    have habs : 0 ≤ a.z * b.z + |a.z| * |b.z| := by
      rw [← abs_mul]
      linarith only [neg_abs_le (a.z * b.z)]
    have ht : 0 ≤ 1 - 2 * b.slack := by linarith only [(slack_bounds hb).2]
    have hp := mul_nonneg hs.le ht
    have hm : 0 ≤ max (b.slack - 2 * β * b.xi) 0 := le_max_right ..
    have h₁ := residual_nonneg le_rfl ha
    have h₂ := residual_nonneg le_rfl hb
    simp only [ha0, mul_zero, zero_mul, sub_zero, max_eq_left hs.le, hed] at hEq
    have hzero : a.slack * (1 - 2 * b.slack) = 0 := by
      nlinarith only [hEq, habs, hp, hm, h₁, h₂, hw]
    have hbslack : b.slack = 1 / 2 := by
      rcases mul_eq_zero.mp hzero with hz | hz
      · exact (hs.ne' hz).elim
      · linarith only [hz]
    have hbz : b.z = 0 := by
      apply abs_eq_zero.mp
      change 1 / 2 - |b.z| = 1 / 2 at hbslack
      linarith only [hbslack]
    have haR : a.residual β = 0 := by nlinarith only [hEq, habs, hp, hm, h₁, h₂, hw]
    have hbR : b.residual β = 0 := by nlinarith only [hEq, habs, hp, hm, h₁, h₂, hw]
    have hm0 : max (b.slack - 2 * β * b.xi) 0 = 0 := by
      nlinarith only [hEq, habs, hp, hm, h₁, h₂, hw]
    refine ⟨ha0, ?_, hbz, ?_, by nlinarith only [hEq, habs, hp, hm, h₁, h₂, hw]⟩
    · simp only [residual, ha0, mul_zero, sub_zero, max_eq_left hs.le] at haR
      linarith only [haR]
    · unfold residual at hbR
      rw [hm0, hbslack] at hbR
      linarith only [hbR]
  rcases mul_eq_zero.mp hz with hx' | hy'
  · exact Or.inl (hlocal hx hy hx' hu hw hed)
  · have hsym : y.distSq x = x.distSq y := by
      simp only [distSq, norm_sub_rev y.w x.w]
      ring
    exact Or.inr (hlocal hy hx hy' hv (by rwa [real_inner_comm]) (hsym.trans hed))

end ChordPoint

end BorsukFormal
