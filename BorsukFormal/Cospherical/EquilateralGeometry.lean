module

public import BorsukFormal.Cospherical.EquilateralAlgebra
public import BorsukFormal.Cospherical.Finite
import Mathlib.Tactic

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral

open Set PolarPoint Plane Metric

noncomputable section

theorem eq_apex_of_edges {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X) (hr : r^2 = 1/3)
    {x : X} (hl : Edge x.1 left) (hq : Edge x.1 right) : x.1 = apex r := by
  have hd := (C.d_eq_zero_iff x).mpr hq
  have hf := (C.f_eq_zero_iff x).mpr hl
  have hs := C.onSphere _ x.2
  have ht : x.1.t = 0 := by simp only [d, f] at hd hf; linarith
  have hh : r*x.1.h = 1/2 := by unfold d at hd; linarith
  have hhSq : x.1.h^2 = 3/4 := by
    have hh2 := congrArg (fun z : ℝ => z^2) hh
    rw [mul_pow, hr] at hh2
    linarith only [hh2]
  have hw : Plane.sq x.1.w = 0 := by
    unfold OnSphere normSq at hs
    rw [ht, hhSq, hh] at hs
    linarith only [hs]
  exact eq_apex_of_d_f_zero C.r_pos hd hf (sq_eq_zero hw)

theorem apex_height_nonneg {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X) (hr : r^2 = 1/3)
    (ho : apex r ∈ X) (x : X) : 0 ≤ x.1.h := by
  have ha : r*(apex r).h = 1/2 := by
    simp only [apex]
    field_simp [C.r_pos.ne']
  have hd : d r (apex r) = 0 := by unfold d; rw [ha]; norm_num [apex]
  have hf : f r (apex r) = 0 := by unfold f; rw [ha]; norm_num [apex]
  have hGap := PolarPoint.gap (C.onSphere _ ho) (C.onSphere _ x.2)
  rw [hd, hf, hr] at hGap
  have hz : (apex r).w = 0 := rfl
  rw [hz, dot_zero_left] at hGap
  have hle := C.pair_le _ ho _ x.2
  have hpos : 0 < (1-(1/3:ℝ))*(apex r).h := by
    change 0 < (1-(1/3:ℝ))*(1/(2*r))
    exact mul_pos (by norm_num) (div_pos zero_lt_one (mul_pos (by norm_num) C.r_pos))
  apply nonneg_of_mul_nonneg_left _ hpos
  nlinarith only [hGap, hle]

private theorem two_positive {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X) (hr : r^2 = 1/3)
    (ho : apex r ∈ X) (x : X) (hl : x.1 ≠ left) (hq : x.1 ≠ right) (ha : x.1 ≠ apex r) :
    (0 < x.1.h ∧ 0 < d r x.1) ∨ (0 < x.1.h ∧ 0 < f r x.1) ∨
      (0 < d r x.1 ∧ 0 < f r x.1) := by
  have hhn := apex_height_nonneg C hr ho x
  have hdn := C.d_nonneg x
  have hfn := C.f_nonneg x
  rcases lt_or_eq_of_le hhn with hh | hh
  · rcases lt_or_eq_of_le hdn with hd | hd
    · exact Or.inl ⟨hh, hd⟩
    · rcases lt_or_eq_of_le hfn with hf | hf
      · exact Or.inr (Or.inl ⟨hh, hf⟩)
      · exact False.elim (ha (eq_apex_of_edges C hr ((C.f_eq_zero_iff x).mp hf.symm)
          ((C.d_eq_zero_iff x).mp hd.symm)))
  · have hd : 0 < d r x.1 := lt_of_le_of_ne hdn fun he =>
      hl (eq_left_of_d_height_zero (C.onSphere _ x.2) he.symm hh.symm)
    have hf : 0 < f r x.1 := lt_of_le_of_ne hfn fun he =>
      hq (eq_right_of_f_height_zero (C.onSphere _ x.2) he.symm hh.symm)
    exact Or.inr (Or.inr ⟨hd, hf⟩)

theorem dot_neg_of_edge_off_triangle {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X)
    (hr : r^2 = 1/3) (ho : apex r ∈ X) (x y : X)
    (hxl : x.1 ≠ left) (hxq : x.1 ≠ right) (hxa : x.1 ≠ apex r)
    (hyl : y.1 ≠ left) (hyq : y.1 ≠ right) (hya : y.1 ≠ apex r)
    (he : Edge x.1 y.1) : dot x.1.w y.1.w < 0 := by
  have Hx := two_positive C hr ho x hxl hxq hxa
  have Hy := two_positive C hr ho y hyl hyq hya
  have hx₁ := apex_height_nonneg C hr ho x
  have hy₁ := apex_height_nonneg C hr ho y
  have h₁ := mul_nonneg hx₁ hy₁
  have h₂ := mul_nonneg (C.d_nonneg x) (C.d_nonneg y)
  have h₃ := mul_nonneg (C.f_nonneg x) (C.f_nonneg y)
  have h := PolarPoint.gap (C.onSphere _ x.2) (C.onSphere _ y.2)
  rw [hr, show distSq x.1 y.1 = 1 from he] at h
  rcases Hx with hxy | hxy | hxy <;> rcases Hy with hzy | hzy | hzy <;>
    have hpos : 0 < x.1.h*y.1.h ∨ 0 < d r x.1*d r y.1 ∨ 0 < f r x.1*f r y.1 := by
      first
        | exact Or.inl (mul_pos hxy.1 hzy.1)
        | exact Or.inr (Or.inl (mul_pos hxy.1 hzy.2))
        | exact Or.inr (Or.inl (mul_pos hxy.2 hzy.1))
        | exact Or.inr (Or.inl (mul_pos hxy.1 hzy.1))
        | exact Or.inr (Or.inr (mul_pos hxy.2 hzy.2))
  all_goals rcases hpos with hh | hh | hh <;> linarith only [h, h₁, h₂, h₃, hh]

theorem transverse_ne_zero_off_triangle {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X)
    (hr : r^2 = 1/3) (ho : apex r ∈ X) (x : X)
    (hl : x.1 ≠ left) (hq : x.1 ≠ right) (ha : x.1 ≠ apex r) : x.1.w ≠ 0 := by
  have hs := PolarPoint.gap (C.onSphere _ x.2) (C.onSphere _ x.2)
  rw [show distSq x.1 x.1 = 0 by simp [distSq, Plane.sq, dot], hr] at hs
  have hsum : 2*(r*x.1.h+d r x.1+f r x.1)^2 = 1/2 := by
    unfold d f
    ring
  have hEq : Plane.sq x.1.w = 4*(d r x.1 * f r x.1+r*x.1.h*d r x.1+r*x.1.h*f r x.1) := by
    change dot x.1.w x.1.w = _
    nlinarith only [hs, hsum, congrArg (fun z : ℝ => z*x.1.h^2) hr]
  intro hw
  have he : Plane.sq x.1.w = 0 := by simp [hw, Plane.sq]
  have hh := mul_nonneg C.r_pos.le (apex_height_nonneg C hr ho x)
  have hdf := mul_nonneg (C.d_nonneg x) (C.f_nonneg x)
  have hhd := mul_nonneg hh (C.d_nonneg x)
  have hhf := mul_nonneg hh (C.f_nonneg x)
  rcases two_positive C hr ho x hl hq ha with hp | hp | hp
  · linarith only [he, hEq, hdf, hhf, mul_pos (mul_pos C.r_pos hp.1) hp.2]
  · linarith only [he, hEq, hdf, hhd, mul_pos (mul_pos C.r_pos hp.1) hp.2]
  · linarith only [he, hEq, hhd, hhf, mul_pos hp.1 hp.2]

def rawU (r : ℝ) (rightSide : Bool) (x : PolarPoint) : ℝ :=
  (3/2)*(1/2 + (if rightSide then -x.t else x.t) + r*x.h)

def rawG (r : ℝ) (rightSide : Bool) (x : PolarPoint) : ℝ :=
  (3/2)*(1/2 + (if rightSide then -x.t else x.t) - r*x.h)

def denom (r : ℝ) (rightSide : Bool) (x : PolarPoint) : ℝ :=
  1-(4/3)*(rawU r rightSide x-rawG r rightSide x/4)

def rescale (r : ℝ) (rightSide : Bool) (x : PolarPoint) : ℝ :=
  (if rightSide then -3*r else 3*r)/denom r rightSide x

theorem rawU_eq_dist {r : ℝ} {x : PolarPoint} (hx : OnSphere r x) (b : Bool) :
    rawU r b x = (3/2)*distSq x (if b then right else left) := by
  cases b <;> simp [rawU, distSq, OnSphere, normSq, right, left] at hx ⊢ <;> nlinarith only [hx]

theorem rawG_nonneg {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X) (x : X) (b : Bool) :
    0 ≤ rawG r b x.1 := by
  cases b
  · have h := C.d_nonneg x
    unfold d at h
    simp [rawG]
    linarith only [h]
  · have h := C.f_nonneg x
    unfold f at h
    simp [rawG]
    linarith only [h]

theorem rawG_le_rawU {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X) (hr : r^2=1/3)
    (ho : apex r ∈ X) (x : X) (b : Bool) : rawG r b x.1 ≤ rawU r b x.1 := by
  unfold rawG rawU
  linarith only [mul_nonneg C.r_pos.le (apex_height_nonneg C hr ho x)]

theorem raw_curve {r : ℝ} {x : PolarPoint} (hr : r^2=1/3) (hx : OnSphere r x) (b : Bool) :
    3*Plane.sq x.w = 2*rawU r b x*denom r b x +
      ((rawU r b x)^2+rawU r b x*rawG r b x/2-(rawG r b x)^2)/(3/4) := by
  unfold OnSphere normSq at hx
  cases b <;> simp [rawU, rawG, denom] <;>
    nlinarith only [hx, congrArg (fun z : ℝ => z*x.h^2) hr]

theorem denom_lower {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X)
    (b : Bool) (x : X) (h : distSq x.1 (if b then right else left) ≤ (1/10000)^2) :
    999/1000 < denom r b x.1 := by
  unfold denom
  linarith only [h, rawU_eq_dist (C.onSphere _ x.2) b, rawG_nonneg C x b]

/-- The local endpoint in the normalized comparison coordinates. -/
def localVertex {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X) (hr : r^2=1/3)
    (ho : apex r ∈ X) (b : Bool) (x : X)
    (h : distSq x.1 (if b then right else left) ≤ (1/10000)^2) : Vertex := by
  let D := denom r b x.1
  have hD : 999/1000 < D := denom_lower C b x h
  have hD₀ : 0 < D := by linarith only [hD]
  have hW : Plane.sq x.1.w ≤ (1/10000)^2 := by
    cases b
    · change (x.1.t-(-1/2))^2+(x.1.h-0)^2+Plane.sq (x.1.w-0) ≤ _ at h
      rw [sub_zero, sub_zero] at h
      nlinarith only [h, sq_nonneg x.1.h, _root_.sq_nonneg (x.1.t-(-1/2))]
    · change (x.1.t-1/2)^2+(x.1.h-0)^2+Plane.sq (x.1.w-0) ≤ _ at h
      rw [sub_zero, sub_zero] at h
      nlinarith only [h, sq_nonneg x.1.h, _root_.sq_nonneg (x.1.t-1/2)]
  have hW₁ : |x.1.w.1| ≤ 1/10000 := by
    unfold Plane.sq dot at hW
    by_contra! hh
    nlinarith only [hW, sq_nonneg x.1.w.2, sq_abs x.1.w.1,
      mul_pos (sub_pos.mpr hh) (show 0 < |x.1.w.1| + 1/10000 by positivity)]
  have hW₂ : |x.1.w.2| ≤ 1/10000 := by
    unfold Plane.sq dot at hW
    by_contra! hh
    nlinarith only [hW, sq_nonneg x.1.w.1, sq_abs x.1.w.2,
      mul_pos (sub_pos.mpr hh) (show 0 < |x.1.w.2| + 1/10000 by positivity)]
  have hr₀ : r ≤ 1 := by
    by_contra! hh
    nlinarith only [hr, mul_pos (sub_pos.mpr hh) (show 0 < r+1 by positivity)]
  have hC : |rescale r b x.1| ≤ 4 := by
    unfold rescale
    rw [abs_div, abs_of_pos hD₀, div_le_iff₀ hD₀]
    cases b <;> simp [abs_of_nonneg C.r_pos.le] <;> linarith only [hD, hr₀]
  have huRaw := rawU_eq_dist (C.onSphere _ x.2) b
  have hn : 0 ≤ distSq x.1 (if b then right else left) := by
    unfold distSq
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Plane.sq_nonneg _)
  have hu₀ : 0 ≤ rawU r b x.1 := by linarith only [huRaw, hn]
  refine ⟨rescale r b x.1*x.1.w.1, rescale r b x.1*x.1.w.2, rawU r b x.1/D, rawG r b x.1/D,
    div_nonneg hu₀ hD₀.le, ?_, div_nonneg (rawG_nonneg C x b) hD₀.le,
    div_le_div_of_nonneg_right (rawG_le_rawU C hr ho x b) hD₀.le, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hD₀]
    linarith only [huRaw, h, hD]
  · rw [abs_mul]
    exact (mul_le_mul hC hW₁ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [abs_mul]
    exact (mul_le_mul hC hW₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · have hw := raw_curve hr (C.onSphere _ x.2) b
    unfold Plane.sq dot at hw
    dsimp only [D]
    unfold rescale
    have hDn : denom r b x.1 ≠ 0 := hD₀.ne'
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hDn] <;>
      nlinarith only [hw, congrArg (fun z : ℝ => z*x.1.w.1^2) hr,
        congrArg (fun z : ℝ => z*x.1.w.2^2) hr]

theorem local_gap {r : ℝ} {X : Set PolarPoint} (C : PolarConfig r X) (hr : r^2=1/3)
    (ho : apex r ∈ X) (x y : X)
    (hx : distSq x.1 left ≤ (1/10000)^2) (hy : distSq y.1 right ≤ (1/10000)^2) :
    gap (localVertex C hr ho false x hx) (localVertex C hr ho true y hy) =
      ((3/2)*(1-distSq x.1 y.1))/(denom r false x.1*denom r true y.1) := by
  have hDx : denom r false x.1 ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ) < 999/1000).trans
    (denom_lower C false x hx))
  have hDy : denom r true y.1 ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ) < 999/1000).trans
    (denom_lower C true y hy))
  have hG := PolarPoint.gap (C.onSphere _ x.2) (C.onSphere _ y.2)
  rw [hr] at hG
  unfold PolarPoint.d PolarPoint.f dot at hG
  unfold gap localVertex
  dsimp only
  unfold rescale
  field_simp [hDx, hDy]
  unfold denom rawG rawU
  simp only [Bool.false_eq_true, ↓reduceIte]
  nlinarith only [hG, congrArg (fun z : ℝ => z*x.1.w.1*y.1.w.1) hr,
    congrArg (fun z : ℝ => z*x.1.w.2*y.1.w.2) hr,
    congrArg (fun z : ℝ => z*x.1.h*y.1.h) hr]

end

end BorsukFormal.Cospherical.Equilateral



