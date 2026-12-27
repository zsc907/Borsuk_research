module

public import BorsukFormal.Cospherical.FiniteSupport

@[expose] public section

open Set

namespace BorsukFormal.Cospherical.PolarConfig

noncomputable section

open Plane PolarPoint

variable {r : ℝ} {X : Set PolarPoint} (K : PolarConfig r X)

include K

private theorem apex_radial : r * (apex r).h = 1/2 := by
  change r * (1 / (2*r)) = 1/2
  field_simp [K.r_pos.ne']

private theorem apex_slacks : d r (apex r) = 0 ∧ f r (apex r) = 0 := by
  change ((1/2 + 0 - r*(apex r).h)/2 = 0) ∧ ((1/2 - 0 - r*(apex r).h)/2 = 0)
  rw [K.apex_radial]
  norm_num

private theorem apex_height_factor (ho : apex r ∈ X) : (1-r^2) * (apex r).h = r := by
  have h := K.onSphere _ ho
  change (0:ℝ)^2+(apex r).h^2+Plane.sq 0 = 1/4 + r*(apex r).h at h
  rw [K.apex_radial] at h
  have hs : (apex r).h^2 = 3/4 := by norm_num [Plane.sq] at h; linarith only [h]
  have hr := congrArg (fun a : ℝ => a^2) K.apex_radial
  rw [mul_pow, hs] at hr
  have hr' : r^2 = 1/3 := by nlinarith only [hr]
  apply mul_left_cancel₀ K.r_pos.ne'
  calc
    r*((1-r^2)*(apex r).h) = (1-r^2)*(r*(apex r).h) := by ring
    _ = r*r := by rw [K.apex_radial, ← pow_two, hr']; norm_num

private theorem gap_with_apex (ho : apex r ∈ X) (x : X) :
    (1-distSq (apex r) x.1)/2 = r*x.1.h := by
  rw [gap (K.onSphere _ ho) (K.onSphere _ x.2), K.apex_slacks.1, K.apex_slacks.2,
    K.apex_height_factor ho]
  simp [apex]

private theorem nonneg_height_with_apex (ho : apex r ∈ X) (x : X) : 0 ≤ x.1.h := by
  have h : 0 ≤ (1-distSq (apex r) x.1)/2 := by linarith only [K.pair_le _ ho _ x.2]
  rw [K.gap_with_apex ho] at h
  exact nonneg_of_mul_nonneg_right h K.r_pos

private theorem height_zero_of_edge_apex (ho : apex r ∈ X) {x : X}
    (hx : Edge x.1 (apex r)) : x.1.h = 0 := by
  have h := K.gap_with_apex ho x
  rw [show distSq (apex r) x.1 = 1 from hx.symm] at h
  exact (mul_eq_zero.mp (by linarith only [h] : r*x.1.h=0)).resolve_left K.r_pos.ne'

private structure TriangleWitness (X : Set PolarPoint) (e : V) (upper : Bool) where
  x : X
  y : X
  edgeLeft : Edge x.1 left
  edgeRight : Edge y.1 right
  x_ne_right : x.1 ≠ right
  y_ne_left : y.1 ≠ left
  crossEdge : pointEdge x y
  sectorX : quadrantColor upper e x.1.w = 0
  sectorY : quadrantColor upper e y.1.w = 1

private theorem exists_triangle_witness {e : V} (he : Good (X := X) e)
    (ho : apex r ∈ X) (upper : Bool) (bad : ¬ ∃ c, ProperFive (pointEdge (X := X)) c) :
    Nonempty (TriangleWitness X e upper) := by
  let o : X := ⟨apex r, ho⟩
  have hh : 0 < (apex r).h := div_pos zero_lt_one (mul_pos (by norm_num) K.r_pos)
  have hpq : K.leftPoint ≠ K.rightPoint := by
    intro heq
    have h := congrArg (fun x : X => x.1.t) heq
    norm_num [leftPoint, rightPoint, left, right] at h
  have hpo : K.leftPoint ≠ o := by
    intro heq
    have h : 0 = (apex r).h := congrArg (fun x : X => x.1.h) heq
    exact hh.ne' h.symm
  have hqo : K.rightPoint ≠ o := by
    intro heq
    have h : 0 = (apex r).h := congrArg (fun x : X => x.1.h) heq
    exact hh.ne' h.symm
  let color (x : X) := quadrantColor upper e x.1.w
  have properOutside : ∀ x y, AwayFrom K.leftPoint K.rightPoint o x →
      AwayFrom K.leftPoint K.rightPoint o y → pointEdge x y → color x ≠ color y := by
    intro x y hx hy hxy hcol
    have outside (z : X) (hz : AwayFrom K.leftPoint K.rightPoint o z) :
        z.1 ≠ left ∧ z.1 ≠ right ∧ 0 ≤ z.1.h :=
      ⟨fun h => hz.1 (Subtype.ext h), fun h => hz.2.1 (Subtype.ext h),
        K.nonneg_height_with_apex ho z⟩
    have h := K.same_quadrant_edge_meets_apex he (outside x hx) (outside y hy) hcol hxy
    exact h.elim (fun h => hx.2.2 (Subtype.ext h)) (fun h => hy.2.2 (Subtype.ext h))
  have noBoth : ∀ x, AwayFrom K.leftPoint K.rightPoint o x → pointEdge x o →
      ¬ pointEdge x K.leftPoint ∧ ¬ pointEdge x K.rightPoint := by
    intro x hx hxo
    have hh0 := K.height_zero_of_edge_apex ho hxo
    exact ⟨fun h => (K.height_pos_of_edge_left h (fun he => hx.2.1 (Subtype.ext he))).ne' hh0,
      fun h => (K.height_pos_of_edge_right h (fun he => hx.1 (Subtype.ext he))).ne' hh0⟩
  obtain ⟨x, y, hx, hy, cx, cy, hxp, hyq, hxy⟩ :=
    exists_cross_blocker (edge := pointEdge (X := X))
      (by intro _ _ h; exact PolarPoint.Edge.symm h) (fun z => not_edge_self z.1)
      hpq hpo hqo color (fun z => quadrantColor_ne_four upper e z.1.w) properOutside noBoth bad
  exact ⟨⟨x, y, hxp, hyq, fun h => hx.2.1 (Subtype.ext h), fun h => hy.1 (Subtype.ext h),
    hxy, cx, cy⟩⟩

private theorem upper_lower_pair_gap {x y : X} (hxp : Edge x.1 left) (hxr : x.1 ≠ right)
    (hyq : Edge y.1 right) (hyl : y.1 ≠ left) :
    (1-r^2) - dot (Y x.1) (-Y y.1) =
      ((1-distSq x.1 y.1)/2)/(x.1.h*y.1.h) := by
  have hx := (K.height_pos_of_edge_left hxp hxr).ne'
  have hy := (K.height_pos_of_edge_right hyq hyl).ne'
  rw [gap (K.onSphere _ x.2) (K.onSphere _ y.2),
    (K.f_eq_zero_iff x).2 hxp, (K.d_eq_zero_iff y).2 hyq]
  simp only [Y, dot_neg_right, dot_smul_left, dot_smul_right, mul_zero, zero_mul, add_zero]
  field_simp [hx, hy]
  ring

private theorem upper_lower_pair_le {x y : X} (hxp : Edge x.1 left) (hxr : x.1 ≠ right)
    (hyq : Edge y.1 right) (hyl : y.1 ≠ left) : dot (Y x.1) (-Y y.1) ≤ 1-r^2 := by
  apply sub_nonneg.mp
  rw [K.upper_lower_pair_gap hxp hxr hyq hyl]
  exact div_nonneg (by linarith only [K.pair_le _ x.2 _ y.2])
    (mul_nonneg (K.height_pos_of_edge_left hxp hxr).le (K.height_pos_of_edge_right hyq hyl).le)

private theorem upper_lower_pair_eq {x y : X} (hxp : Edge x.1 left) (hxr : x.1 ≠ right)
    (hyq : Edge y.1 right) (hyl : y.1 ≠ left) (hxy : Edge x.1 y.1) :
    dot (Y x.1) (-Y y.1) = 1-r^2 := by
  have h := K.upper_lower_pair_gap hxp hxr hyq hyl
  rw [show distSq x.1 y.1 = 1 from hxy, sub_self, zero_div, zero_div] at h
  exact (sub_eq_zero.mp h).symm

omit K in
private theorem cross_pos_of_se_ne {e a b : V} (ha : seSector e a) (hb : neSector e b) :
    0 < cross a b := by
  have h : 0 < Plane.sq e * cross a b := by
    rw [cross_coords]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hb.1 ha.2).trans (mul_pos ha.1 hb.2))
  exact pos_of_mul_pos_right h (Plane.sq_nonneg _)

omit K in
private theorem seSector_dot_pos {e a b : V} (ha : seSector e a) (hb : seSector e b) :
    0 < dot a b := by
  have h : 0 < Plane.sq e * dot a b :=
    (dot_coords e a b).symm ▸ add_pos (mul_pos ha.1 hb.1) (mul_pos_of_neg_of_neg ha.2 hb.2)
  exact pos_of_mul_pos_right h (Plane.sq_nonneg _)

/-- The axial triangle case uses two choices of quadrants and the planar determinant identity. -/
theorem finite_coloring_with_apex [Fintype X] (ho : apex r ∈ X) :
    ∃ c, ProperFive (pointEdge (X := X)) c := by
  by_contra bad
  obtain ⟨e, he⟩ := exists_good (X := X)
  obtain ⟨u⟩ := K.exists_triangle_witness he ho true bad
  obtain ⟨l⟩ := K.exists_triangle_witness he ho false bad
  let A₁ := Y u.x.1
  let A₂ := Y l.x.1
  let B₁ := -Y u.y.1
  let B₂ := -Y l.y.1
  have xsign {upper : Bool} (z : TriangleWitness X e upper) :
      0 < dot e (Y z.x.1) ∧ 0 < vertical upper e (Y z.x.1) := by
    have hh := inv_pos.mpr (K.height_pos_of_edge_left z.edgeLeft z.x_ne_right)
    obtain ⟨hd, hv⟩ := (quadrantColor_zero_iff upper e z.x.1.w).mp z.sectorX
    refine ⟨by simpa [Y] using mul_pos hh hd, ?_⟩
    cases upper <;> simp [Y, vertical] at hv ⊢
    · exact mul_neg_of_pos_of_neg hh hv
    · exact mul_pos hh hv
  have ysign {upper : Bool} (z : TriangleWitness X e upper) :
      0 < dot e (-Y z.y.1) ∧ vertical upper e (-Y z.y.1) < 0 := by
    have hh := inv_pos.mpr (K.height_pos_of_edge_right z.edgeRight z.y_ne_left)
    obtain ⟨hd, hv⟩ := (quadrantColor_one_iff upper e z.y.1.w).mp z.sectorY
    have hw : z.y.1.w ≠ 0 := by intro h; cases upper <;> simp [vertical, h] at hv
    have hd' : dot e z.y.1.w < 0 := lt_of_le_of_ne (le_of_not_gt hd) (he _ hw).1
    refine ⟨by simpa [Y, neg_mul] using mul_pos hh (neg_pos.mpr hd'), ?_⟩
    cases upper <;> simp [Y, vertical] at hv ⊢
    · exact mul_neg_of_pos_of_neg hh hv
    · simpa [neg_mul] using mul_neg_of_pos_of_neg hh (neg_neg_of_pos hv)
  have hA₁ : neSector e A₁ := by simpa [A₁, neSector, vertical] using xsign u
  have hA₂ : seSector e A₂ := by simpa [A₂, seSector, vertical] using xsign l
  have hB₁ : seSector e B₁ := by simpa [B₁, seSector, vertical] using ysign u
  have hB₂ : neSector e B₂ := by simpa [B₂, neSector, vertical] using ysign l
  have h11 : dot A₁ B₁ = 1-r^2 := K.upper_lower_pair_eq u.edgeLeft u.x_ne_right
    u.edgeRight u.y_ne_left u.crossEdge
  have h22 : dot A₂ B₂ = 1-r^2 := K.upper_lower_pair_eq l.edgeLeft l.x_ne_right
    l.edgeRight l.y_ne_left l.crossEdge
  have h12 : dot A₁ B₂ ≤ 1-r^2 := K.upper_lower_pair_le u.edgeLeft u.x_ne_right
    l.edgeRight l.y_ne_left
  have h21 : dot A₂ B₁ ≤ 1-r^2 := K.upper_lower_pair_le l.edgeLeft l.x_ne_right
    u.edgeRight u.y_ne_left
  have hm := mul_le_mul h12 h21 (seSector_dot_pos hA₂ hB₁).le K.height_factor_pos.le
  have hdA : cross A₁ A₂ < 0 := by
    rw [cross_swap]
    exact neg_neg_of_pos (cross_pos_of_se_ne hA₂ hA₁)
  have hd := mul_neg_of_neg_of_pos hdA (cross_pos_of_se_ne hB₁ hB₂)
  have hrect := rect_identity A₁ A₂ B₁ B₂
  rw [h11, h22] at hrect
  linarith only [hm, hd, hrect]

end

end BorsukFormal.Cospherical.PolarConfig
