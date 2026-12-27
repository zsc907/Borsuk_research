module

public import BorsukFormal.Cospherical.Plane

@[expose] public section

open Set

namespace BorsukFormal.Cospherical

noncomputable section

/-- Coordinates along the unit chord, toward the center, and in the transverse plane. -/
@[ext] structure PolarPoint where
  t : ℝ
  h : ℝ
  w : Plane.V

namespace PolarPoint

open Plane

def left : PolarPoint := ⟨-1/2, 0, 0⟩
def right : PolarPoint := ⟨1/2, 0, 0⟩
def apex (r : ℝ) : PolarPoint := ⟨0, 1 / (2*r), 0⟩
def normSq (x : PolarPoint) : ℝ := x.t^2 + x.h^2 + Plane.sq x.w
def distSq (x y : PolarPoint) : ℝ := (x.t-y.t)^2 + (x.h-y.h)^2 + Plane.sq (x.w-y.w)
def Edge (x y : PolarPoint) : Prop := distSq x y = 1
def OnSphere (r : ℝ) (x : PolarPoint) : Prop := normSq x = 1/4 + r*x.h
def d (r : ℝ) (x : PolarPoint) : ℝ := (1/2 + x.t - r*x.h)/2
def f (r : ℝ) (x : PolarPoint) : ℝ := (1/2 - x.t - r*x.h)/2
def H (r : ℝ) (x : PolarPoint) : ℝ := (1-r^2)*x.h
noncomputable def Y (x : PolarPoint) : V := x.h⁻¹ • x.w
noncomputable def D (r : ℝ) (x : PolarPoint) : ℝ := 2*d r x / x.h

theorem distSq_comm (x y : PolarPoint) : distSq x y = distSq y x := by
  simp [distSq, Plane.sq, dot]
  ring

theorem Edge.symm {x y : PolarPoint} (h : Edge x y) : Edge y x := by
  simpa only [Edge, distSq_comm y x] using h

theorem not_edge_self (x : PolarPoint) : ¬ Edge x x := by
  simp [Edge, distSq, Plane.sq, dot]

theorem distSq_lt_of_normSq {x y : PolarPoint} (hx : normSq x ≤ 1/4)
    (hy : normSq y < 1/4) : distSq x y < 1 := by
  have h : distSq x y +
      ((x.t+y.t)^2 + (x.h+y.h)^2 + Plane.sq (x.w+y.w)) = 2*(normSq x + normSq y) := by
    simp [distSq, normSq, Plane.sq, dot]
    ring
  nlinarith only [h, hx, hy, _root_.sq_nonneg (x.t+y.t), _root_.sq_nonneg (x.h+y.h),
    Plane.sq_nonneg (x.w+y.w)]

theorem d_eq_gap {r : ℝ} {x : PolarPoint} (hx : OnSphere r x) :
    d r x = (1-distSq x right)/2 := by
  unfold OnSphere normSq at hx
  simp [d, distSq, right]
  nlinarith only [hx]

theorem f_eq_gap {r : ℝ} {x : PolarPoint} (hx : OnSphere r x) :
    f r x = (1-distSq x left)/2 := by
  unfold OnSphere normSq at hx
  simp [f, distSq, left]
  nlinarith only [hx]

theorem gap {r : ℝ} {x z : PolarPoint} (hx : OnSphere r x) (hz : OnSphere r z) :
    (1-distSq x z)/2 =
      dot x.w z.w + (1-r^2)*x.h*z.h + 2*d r x*d r z + 2*f r x*f r z := by
  unfold OnSphere normSq at hx hz
  simp [distSq, d, f, Plane.sq, dot] at hx hz ⊢
  nlinarith only [hx, hz]

theorem eq_left_of_d_height_zero {r : ℝ} {x : PolarPoint} (hx : OnSphere r x)
    (hd : d r x = 0) (hh : x.h = 0) : x = left := by
  have ht : x.t = -1/2 := by simp [d, hh] at hd; linarith
  have hw : x.w = 0 := by
    apply sq_eq_zero
    simp [OnSphere, normSq, ht, hh] at hx
    linarith
  exact PolarPoint.ext ht hh hw

theorem eq_right_of_f_height_zero {r : ℝ} {x : PolarPoint} (hx : OnSphere r x)
    (hf : f r x = 0) (hh : x.h = 0) : x = right := by
  have ht : x.t = 1/2 := by simp [f, hh] at hf; linarith
  have hw : x.w = 0 := by
    apply sq_eq_zero
    simp [OnSphere, normSq, ht, hh] at hx
    linarith
  exact PolarPoint.ext ht hh hw

theorem eq_apex_of_d_f_zero {r : ℝ} {x : PolarPoint} (hr : 0 < r)
    (hd : d r x = 0) (hf : f r x = 0) (hw : x.w = 0) : x = apex r := by
  unfold d at hd
  unfold f at hf
  have ht : x.t = 0 := by linarith only [hd, hf]
  have hh : x.h = 1/(2*r) := (eq_div_iff (by positivity)).2 (by linarith only [hd, hf])
  exact PolarPoint.ext ht hh hw

theorem normSq_left : normSq left = 1/4 := by norm_num [normSq, left, Plane.sq, dot]
theorem normSq_right : normSq right = 1/4 := by norm_num [normSq, right, Plane.sq, dot]

end PolarPoint

/-- The algebraic conditions supplied by a cospherical set in its chord coordinates. -/
structure PolarConfig (r : ℝ) (X : Set PolarPoint) : Prop where
  r_pos : 0 < r
  r_lt_one : r < 1
  left_mem : PolarPoint.left ∈ X
  right_mem : PolarPoint.right ∈ X
  onSphere : ∀ x ∈ X, PolarPoint.OnSphere r x
  pair_le : ∀ x ∈ X, ∀ y ∈ X, PolarPoint.distSq x y ≤ 1

namespace PolarConfig

open PolarPoint Plane

variable {r : ℝ} {X : Set PolarPoint} (K : PolarConfig r X)

def leftPoint : X := ⟨left, K.left_mem⟩
def rightPoint : X := ⟨right, K.right_mem⟩

include K

theorem d_nonneg (x : X) : 0 ≤ d r x.1 := by
  rw [d_eq_gap (K.onSphere _ x.2)]
  linarith only [K.pair_le _ x.2 _ K.right_mem]

theorem f_nonneg (x : X) : 0 ≤ f r x.1 := by
  rw [f_eq_gap (K.onSphere _ x.2)]
  linarith only [K.pair_le _ x.2 _ K.left_mem]

theorem d_eq_zero_iff (x : X) : d r x.1 = 0 ↔ Edge x.1 right := by
  rw [d_eq_gap (K.onSphere _ x.2), Edge]
  constructor <;> intro h <;> linarith only [h]

theorem f_eq_zero_iff (x : X) : f r x.1 = 0 ↔ Edge x.1 left := by
  rw [f_eq_gap (K.onSphere _ x.2), Edge]
  constructor <;> intro h <;> linarith only [h]

theorem height_factor_pos : 0 < 1-r^2 := by
  nlinarith only [mul_pos (sub_pos.mpr K.r_lt_one) (show 0 < 1+r by linarith [K.r_pos])]

theorem normSq_lt_of_height_neg (x : X) (h : x.1.h < 0) : normSq x.1 < 1/4 := by
  have hs := K.onSphere _ x.2
  unfold OnSphere at hs
  rw [hs]
  linarith only [mul_neg_of_pos_of_neg K.r_pos h]

theorem height_pos_of_edge_left {x : X} (hx : Edge x.1 left) (hxr : x.1 ≠ right) :
    0 < x.1.h := by
  by_contra! hh
  rcases lt_or_eq_of_le hh with hlt | heq
  · have h := distSq_lt_of_normSq (x := left) (le_of_eq normSq_left)
      (K.normSq_lt_of_height_neg x hlt)
    rw [distSq_comm] at h
    exact h.ne hx
  · exact hxr (eq_right_of_f_height_zero (K.onSphere _ x.2) ((K.f_eq_zero_iff x).2 hx) heq)

theorem height_pos_of_edge_right {x : X} (hx : Edge x.1 right) (hxl : x.1 ≠ left) :
    0 < x.1.h := by
  by_contra! hh
  rcases lt_or_eq_of_le hh with hlt | heq
  · have h := distSq_lt_of_normSq (x := right) (le_of_eq normSq_right)
      (K.normSq_lt_of_height_neg x hlt)
    rw [distSq_comm] at h
    exact h.ne hx
  · exact hxl (eq_left_of_d_height_zero (K.onSphere _ x.2) ((K.d_eq_zero_iff x).2 hx) heq)

theorem D_nonneg (y : X) (hy : Edge y.1 left) (hyr : y.1 ≠ right) : 0 ≤ D r y.1 :=
  div_nonneg (mul_nonneg (by norm_num) (K.d_nonneg y)) (K.height_pos_of_edge_left hy hyr).le

theorem D_eq_zero_iff {y : X} (hy : Edge y.1 left) (hyr : y.1 ≠ right) :
    D r y.1 = 0 ↔ Edge y.1 right := by
  have hh := K.height_pos_of_edge_left hy hyr
  rw [D, div_eq_zero_iff, or_iff_left hh.ne', mul_eq_zero, or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    K.d_eq_zero_iff]

/-- The nonnegative residual of the affine support inequality is the edge gap divided
by the positive height of the left endpoint's neighbor. -/
theorem support_gap {y : X} (hy : Edge y.1 left) (hyr : y.1 ≠ right) (z : X) :
    d r z.1 * D r y.1 + H r z.1 - dot (-z.1.w) (Y y.1) =
      ((1-distSq y.1 z.1)/2) / y.1.h := by
  have hh := (K.height_pos_of_edge_left hy hyr).ne'
  rw [gap (K.onSphere _ y.2) (K.onSphere _ z.2), (K.f_eq_zero_iff y).2 hy]
  simp only [D, H, Y, dot_neg_left, dot_smul_right, dot_comm z.1.w, mul_zero, zero_mul, add_zero]
  field_simp [hh]
  ring

theorem support_le {y : X} (hy : Edge y.1 left) (hyr : y.1 ≠ right) (z : X) :
    dot (-z.1.w) (Y y.1) ≤ d r z.1 * D r y.1 + H r z.1 := by
  have h : 0 ≤ ((1-distSq y.1 z.1)/2) / y.1.h :=
    div_nonneg (by linarith only [K.pair_le _ y.2 _ z.2]) (K.height_pos_of_edge_left hy hyr).le
  rw [← K.support_gap hy hyr z] at h
  exact sub_nonneg.mp h

theorem support_eq_iff {y : X} (hy : Edge y.1 left) (hyr : y.1 ≠ right) (z : X) :
    dot (-z.1.w) (Y y.1) = d r z.1 * D r y.1 + H r z.1 ↔ Edge y.1 z.1 := by
  rw [eq_comm, ← sub_eq_zero, K.support_gap hy hyr z, div_eq_zero_iff,
    or_iff_left (K.height_pos_of_edge_left hy hyr).ne', Edge]
  constructor <;> intro h <;> linarith only [h]

end PolarConfig

end

end BorsukFormal.Cospherical
