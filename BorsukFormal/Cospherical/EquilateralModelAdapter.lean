module

public import BorsukFormal.Cospherical.EquilateralGeometry
public import BorsukFormal.Cospherical.EquilateralPathRun
import Mathlib.Tactic

@[expose] public section

open Set Metric

namespace BorsukFormal.Cospherical.Equilateral

open PolarPoint

noncomputable section

variable {X : Type*} [MetricSpace X]

private theorem component_bound {x y : PolarPoint} {z : ℝ} (h : z^2 ≤ distSq x y)
    {t : ℝ} (ht : 0 ≤ t) (hd : distSq x y = t^2) : |z| ≤ t := by
  by_contra! hn
  nlinarith only [h, hd, sq_abs z,
    mul_pos (sub_pos.mpr hn) (show 0 < |z| + t by linarith only [hn, ht])]

private theorem t_bound (x y : PolarPoint) : (x.t-y.t)^2 ≤ distSq x y := by
  unfold distSq
  linarith only [sq_nonneg (x.h-y.h), Plane.sq_nonneg (x.w-y.w)]

private theorem h_bound (x y : PolarPoint) : (x.h-y.h)^2 ≤ distSq x y := by
  unfold distSq
  linarith only [sq_nonneg (x.t-y.t), Plane.sq_nonneg (x.w-y.w)]

private theorem w₁_bound (x y : PolarPoint) : (x.w.1-y.w.1)^2 ≤ distSq x y := by
  change (x.w.1-y.w.1)^2 ≤ (x.t-y.t)^2+(x.h-y.h)^2+
    ((x.w.1-y.w.1)*(x.w.1-y.w.1)+(x.w.2-y.w.2)*(x.w.2-y.w.2))
  nlinarith only [sq_nonneg (x.t-y.t), sq_nonneg (x.h-y.h), sq_nonneg (x.w.2-y.w.2)]

private theorem w₂_bound (x y : PolarPoint) : (x.w.2-y.w.2)^2 ≤ distSq x y := by
  change (x.w.2-y.w.2)^2 ≤ (x.t-y.t)^2+(x.h-y.h)^2+
    ((x.w.1-y.w.1)*(x.w.1-y.w.1)+(x.w.2-y.w.2)*(x.w.2-y.w.2))
  nlinarith only [sq_nonneg (x.t-y.t), sq_nonneg (x.h-y.h), sq_nonneg (x.w.1-y.w.1)]

private theorem component_lip (φ : X → PolarPoint) {f : PolarPoint → ℝ}
    (h : ∀ x y, (f x-f y)^2 ≤ distSq x y)
    (hφ : ∀ x y, distSq (φ x) (φ y) = dist x y^2) :
    LipschitzWith 1 (fun x => f (φ x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact component_bound (h (φ x) (φ y)) dist_nonneg (hφ x y)

private theorem scale_bounds {r : ℝ} {Y : Set PolarPoint} (C : PolarConfig r Y)
    (hr : r^2=1/3) (ho : apex r ∈ Y) (b : Bool) (x : Y)
    (h : distSq x.1 (if b then right else left) ≤ (1/10000)^2) :
    1 ≤ 3*r/denom r b x.1 ∧ 3*r/denom r b x.1 ≤ 4 := by
  have hD := denom_lower C b x h
  have hDpos : 0 < denom r b x.1 := by linarith only [hD]
  have hDle : denom r b x.1 ≤ 1 := by
    unfold denom
    linarith only [rawG_le_rawU C hr ho x b, rawG_nonneg C x b]
  have hr₁ : 1 ≤ 3*r := by
    by_contra! h
    nlinarith only [hr, mul_pos (sub_pos.mpr h) (show 0 < 1+3*r by linarith [C.r_pos])]
  have hr₂ : r ≤ 1 := by
    by_contra! h
    nlinarith only [hr, mul_pos (sub_pos.mpr h) (show 0 < 1+r by linarith)]
  constructor
  · rw [le_div_iff₀ hDpos]
    linarith only [hDle, hr₁]
  · rw [div_le_iff₀ hDpos]
    linarith only [hD, hr₂]

theorem exists_pathModelOfPolar {Y : Set PolarPoint} {r : ℝ} (C : PolarConfig r Y)
    (hr : r^2=1/3) (ho : apex r ∈ Y) (φ : X → PolarPoint)
    (hφ : ∀ x y, distSq (φ x) (φ y) = dist x y^2)
    (hφY : ∀ x, φ x ∈ Y) (p q : X) (hp : φ p = left) (hq : φ q = right)
    (hOnlyP : ∀ y, dist p y = 1 → y = q) (hOnlyQ : ∀ y, dist q y = 1 → y = p)
    (hApex : ∀ x, φ x ≠ apex r) : Nonempty (PathModel X) := by
  have hInj : Function.Injective φ := by
    intro x y he
    have h := hφ x y
    rw [he, show distSq (φ y) (φ y) = 0 by simp [distSq, Plane.sq, Plane.dot]] at h
    have hm : dist x y * dist x y = 0 := by rw [← pow_two, ← h]
    exact dist_eq_zero.mp ((mul_eq_zero.mp hm).elim id id)
  have hxy : ∀ x y : X, dist x y ≤ 1 := by
    intro x y
    have hh := C.pair_le _ (hφY x) _ (hφY y)
    rw [hφ] at hh
    by_contra! h
    nlinarith only [hh, mul_pos (sub_pos.mpr h) (show 0 < 1+dist x y by positivity)]
  have hch : dist p q = 1 := by
    have h := hφ p q
    rw [hp, hq] at h
    norm_num [distSq, left, right, Plane.sq, Plane.dot] at h
    by_contra hne
    nlinarith only [h, mul_pos (sub_pos.mpr (lt_of_le_of_ne (hxy p q) hne))
      (show 0 < 1+dist p q by positivity)]
  let pre (x : X) : Y := ⟨φ x, hφY x⟩
  let L := closedBall p localRadius
  let R := closedBall q localRadius
  have hL (x : L) : distSq (φ x) left ≤ (1/10000)^2 := by
    rw [← hp, hφ]
    exact pow_le_pow_left₀ dist_nonneg x.2 2
  have hR (x : R) : distSq (φ x) right ≤ (1/10000)^2 := by
    rw [← hq, hφ]
    exact pow_le_pow_left₀ dist_nonneg x.2 2
  have hLp (x : L) : 0 < denom r false (φ x) := by linarith only [denom_lower C false (pre x) (hL x)]
  have hRp (x : R) : 0 < denom r true (φ x) := by linarith only [denom_lower C true (pre x) (hR x)]
  let lv (x : L) := localVertex C hr ho false (pre x) (hL x)
  let rv (x : R) := localVertex C hr ho true (pre x) (hR x)
  let wx (x : X) := (φ x).w.1
  let wy (x : X) := (φ x).w.2
  let tx (x : X) := (φ x).t
  let hx (x : X) := (φ x).h
  have cwx : Continuous wx := (component_lip φ w₁_bound hφ).continuous
  have cwy : Continuous wy := (component_lip φ w₂_bound hφ).continuous
  have ctx : Continuous tx := (component_lip φ t_bound hφ).continuous
  have chx : Continuous hx := (component_lip φ h_bound hφ).continuous
  have cDenom (b : Bool) : Continuous (fun x => denom r b (φ x)) := by
    have cT : Continuous (fun x => if b then -tx x else tx x) := by
      cases b
      · exact ctx
      · exact ctx.neg
    have h : Continuous (fun x => (1/2:ℝ)+(if b then -tx x else tx x)) :=
      continuous_const.add cT
    have cH : Continuous (fun x => r*hx x) := continuous_const.mul chx
    have cU : Continuous (fun x => rawU r b (φ x)) := continuous_const.mul (h.add cH)
    have cG : Continuous (fun x => rawG r b (φ x)) := continuous_const.mul (h.sub cH)
    unfold denom
    exact continuous_const.sub (continuous_const.mul (cU.sub (cG.div_const _)))
  have cL : Continuous (fun x : L => rescale r false (φ x)) :=
    continuous_const.div ((cDenom false).comp continuous_subtype_val) (fun x => (hLp x).ne')
  have cR : Continuous (fun x : R => rescale r true (φ x)) :=
    continuous_const.div ((cDenom true).comp continuous_subtype_val) (fun x => (hRp x).ne')
  let M : LocalModel L R := {
    lv := lv
    rv := rv
    ca := cL.mul (cwx.comp continuous_subtype_val)
    cd := cL.mul (cwy.comp continuous_subtype_val)
    cb := cR.mul (cwx.comp continuous_subtype_val)
    cf := cR.mul (cwy.comp continuous_subtype_val)
    residual := fun e => 1-dist (e.1 : X) e.2^2
    cResidual := continuous_const.sub (((continuous_subtype_val.comp continuous_fst).dist
      (continuous_subtype_val.comp continuous_snd)).pow 2)
    nonneg := fun e => by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hxy e.1 e.2))
        (show 0 ≤ 1+dist (e.1 : X) e.2 by positivity)]
    exactGap := fun e => by
      dsimp only [lv, rv]
      rw [local_gap, hφ, div_eq_zero_iff, or_iff_left (mul_ne_zero (hLp e.1).ne' (hRp e.2).ne'),
        mul_eq_zero, or_iff_right (by norm_num : (3/2:ℝ) ≠ 0)]
    gap_nonneg := fun e => by
      dsimp only [lv, rv]
      rw [local_gap, hφ]
      apply div_nonneg _ (mul_pos (hLp e.1) (hRp e.2)).le
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hxy e.1 e.2))
        (show 0 ≤ 1+dist (e.1 : X) e.2 by positivity)]
    }
  refine ⟨⟨p, q, hch, hxy, hOnlyP, hOnlyQ, wx, wy, cwx, cwy, ?_, M, fun _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y hxp hxq hyp hyq he
    have xnL : φ x ≠ left := fun h => hxp (hInj (h.trans hp.symm))
    have xnR : φ x ≠ right := fun h => hxq (hInj (h.trans hq.symm))
    have ynL : φ y ≠ left := fun h => hyp (hInj (h.trans hp.symm))
    have ynR : φ y ≠ right := fun h => hyq (hInj (h.trans hq.symm))
    exact dot_neg_of_edge_off_triangle C hr ho (pre x) (pre y) xnL xnR (hApex x) ynL ynR
      (hApex y) (by change distSq (φ x) (φ y) = 1; rw [hφ, he, one_pow])
  · intro x hx
    change 0 < rawU r false (φ x)/denom r false (φ x)
    rw [rawU_eq_dist (C.onSphere _ (hφY x)) false]
    change 0 < (3/2)*distSq (φ x) left/denom r false (φ x)
    rw [← hp, hφ]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (dist_ne_zero.mpr hx))) (hLp x)
  · intro x hx
    change 0 < rawU r true (φ x)/denom r true (φ x)
    rw [rawU_eq_dist (C.onSphere _ (hφY x)) true]
    change 0 < (3/2)*distSq (φ x) right/denom r true (φ x)
    rw [← hq, hφ]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (dist_ne_zero.mpr hx))) (hRp x)
  · intro x
    have hs := scale_bounds C hr ho false (pre x) (hL x)
    exact ⟨_, hs.1, hs.2, rfl, rfl⟩
  · intro x
    have hs := scale_bounds C hr ho true (pre x) (hR x)
    refine ⟨_, hs.1, hs.2, ?_, ?_⟩
    · change (-3*r/denom r true (φ x))*wx x = -(3*r/denom r true (φ x))*wx x
      ring
    · change (-3*r/denom r true (φ x))*wy x = -(3*r/denom r true (φ x))*wy x
      ring
  · intro x
    have h := component_bound (w₁_bound (φ x) (φ p)) dist_nonneg (hφ x p)
    simpa only [hp, left, show (0 : Plane.V).1 = 0 from rfl, sub_zero] using h
  · intro x
    have h := component_bound (w₁_bound (φ x) (φ q)) dist_nonneg (hφ x q)
    simpa only [hq, right, show (0 : Plane.V).1 = 0 from rfl, sub_zero] using h
  · intro x
    have h := component_bound (w₂_bound (φ x) (φ p)) dist_nonneg (hφ x p)
    simpa only [hp, left, show (0 : Plane.V).2 = 0 from rfl, sub_zero] using h

end

end BorsukFormal.Cospherical.Equilateral




