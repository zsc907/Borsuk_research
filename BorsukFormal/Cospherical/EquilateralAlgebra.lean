module

public import BorsukFormal.Cospherical.Plane

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral

/-- The rescaled transverse coordinates near one endpoint of the chord. -/
structure Vertex where
  a : ℝ
  d : ℝ
  u : ℝ
  g : ℝ
  u_nonneg : 0 ≤ u
  u_le : u ≤ 1 / 1000000
  g_nonneg : 0 ≤ g
  g_le : g ≤ u
  a_bound : |a| ≤ 1 / 500
  d_bound : |d| ≤ 1 / 500
  curve : a^2+d^2 = 2*u + (u^2+u*g/2-g^2)/(3/4)

/-- The right-side transverse coordinates incorporate a central reflection. -/
noncomputable def gap (x y : Vertex) : ℝ :=
  x.g+y.g+(2/3)*x.u*y.u-(x.a*y.a+x.d*y.d)

theorem gap_comm (x y : Vertex) : gap x y = gap y x := by unfold gap; ring

theorem gap_change (x y x' y' : Vertex) (h : gap x y = 0) (h' : gap x' y' = 0)
    (h₁ : 0 ≤ gap x y') (h₂ : 0 ≤ gap x' y) :
    (x.a-x'.a)*y'.a+(x.d-x'.d)*y'.d-(2/3)*(x.u-x'.u)*y'.u ≤ x.g-x'.g ∧
    x.g-x'.g ≤ (x.a-x'.a)*y.a+(x.d-x'.d)*y.d-(2/3)*(x.u-x'.u)*y.u ∧
    (2/3)*(x.u-x'.u)*(y.u-y'.u) ≤ (x.a-x'.a)*(y.a-y'.a)+(x.d-x'.d)*(y.d-y'.d) := by
  unfold gap at h h' h₁ h₂
  constructor
  · linarith only [h', h₁]
  constructor
  · linarith only [h, h₂]
  · linarith only [h, h', h₁, h₂]

private theorem abs_difference_product {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a^2-b^2| ≤ (2*B)*|a-b| := by
  rw [show a^2-b^2 = (a+b)*(a-b) by ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [abs_add_le a b, ha, hb]

private theorem abs_curve_difference (x x' : Vertex) :
    |2*(x.u-x'.u)| ≤ (1/250)*(|x.a-x'.a|+|x.d-x'.d|) +
      (1/250000)*(|x.u-x'.u|+|x.g-x'.g|) := by
  have h₁ := abs_difference_product x.a_bound x'.a_bound
  have h₂ := abs_difference_product x.d_bound x'.d_bound
  have h₃ : |(x.u+x'.u+x.g/2)/(3/4)| ≤ 1/250000 := by
    rw [abs_le]
    constructor <;> linarith only [x.u_nonneg, x'.u_nonneg, x.g_nonneg, x.u_le,
      x'.u_le, x.g_le]
  have h₄ : |(x'.u/2-x.g-x'.g)/(3/4)| ≤ 1/250000 := by
    rw [abs_le]
    constructor <;> linarith only [x'.u_nonneg, x.g_nonneg, x'.g_nonneg, x.u_le,
      x'.u_le, x.g_le, x'.g_le]
  have h₃' := mul_le_mul_of_nonneg_right h₃ (abs_nonneg (x.u-x'.u))
  have h₄' := mul_le_mul_of_nonneg_right h₄ (abs_nonneg (x.g-x'.g))
  have heq : 2*(x.u-x'.u) =
      (x.a^2-x'.a^2)+(x.d^2-x'.d^2) -
        ((x.u+x'.u+x.g/2)/(3/4)*(x.u-x'.u)+(x'.u/2-x.g-x'.g)/(3/4)*(x.g-x'.g)) := by
    nlinarith only [x.curve, x'.curve]
  rw [heq]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have h₅ := abs_add_le (x.a^2-x'.a^2) (x.d^2-x'.d^2)
  have h₆ := abs_add_le ((x.u+x'.u+x.g/2)/(3/4)*(x.u-x'.u))
    ((x'.u/2-x.g-x'.g)/(3/4)*(x.g-x'.g))
  rw [abs_mul, abs_mul] at h₆
  linarith only [h₁, h₂, h₃', h₄', h₅, h₆]

private theorem abs_step (x x' y : Vertex) :
    |(x.a-x'.a)*y.a+(x.d-x'.d)*y.d-(2/3)*(x.u-x'.u)*y.u| ≤
      (|x.a-x'.a|+|x.d-x'.d|)/500 + |x.u-x'.u|/1000000 := by
  have ha := mul_le_mul_of_nonneg_left y.a_bound (abs_nonneg (x.a-x'.a))
  have hd := mul_le_mul_of_nonneg_left y.d_bound (abs_nonneg (x.d-x'.d))
  have hv : |y.u| ≤ 1/1000000 := by rw [abs_of_nonneg y.u_nonneg]; exact y.u_le
  have hu := mul_le_mul_of_nonneg_left hv (abs_nonneg (x.u-x'.u))
  have h₀ : |(x.a-x'.a)*y.a+(x.d-x'.d)*y.d-(2/3)*(x.u-x'.u)*y.u| ≤
      |(x.a-x'.a)*y.a+(x.d-x'.d)*y.d| + |(2/3)*(x.u-x'.u)*y.u| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le ((x.a-x'.a)*y.a+(x.d-x'.d)*y.d) (-((2/3)*(x.u-x'.u)*y.u))
  have h := h₀.trans (add_le_add_left (abs_add_le ((x.a-x'.a)*y.a) ((x.d-x'.d)*y.d)) _)
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)] at h
  linarith only [h, ha, hd, hu, abs_nonneg (x.u-x'.u)]

theorem change_bound (x y x' y' : Vertex) (h : gap x y = 0) (h' : gap x' y' = 0)
    (h₁ : 0 ≤ gap x y') (h₂ : 0 ≤ gap x' y) :
    |x.u-x'.u| ≤ (3/1000)*(|x.a-x'.a|+|x.d-x'.d|) ∧
    |x.g-x'.g| ≤ (3/1000)*(|x.a-x'.a|+|x.d-x'.d|) := by
  obtain ⟨lo, hi, _⟩ := gap_change x y x' y' h h' h₁ h₂
  have hg : |x.g-x'.g| ≤ (|x.a-x'.a|+|x.d-x'.d|)/500 + |x.u-x'.u|/1000000 := by
    rw [abs_le]
    exact ⟨(neg_le_neg (abs_step x x' y')).trans ((abs_le.mp (le_refl |_|)).1.trans lo),
      hi.trans ((le_abs_self _).trans (abs_step x x' y))⟩
  have hu := abs_curve_difference x x'
  rw [abs_mul, show |(2:ℝ)| = 2 by norm_num] at hu
  have hm := add_nonneg (abs_nonneg (x.a-x'.a)) (abs_nonneg (x.d-x'.d))
  constructor <;> linarith only [hg, hu, hm]

theorem angle_bound (x y x' y' : Vertex) (h : gap x y = 0) (h' : gap x' y' = 0)
    (h₁ : 0 ≤ gap x y') (h₂ : 0 ≤ gap x' y) :
    -(1/100000)*(|x.a-x'.a|+|x.d-x'.d|)*(|y.a-y'.a|+|y.d-y'.d|) ≤
      (x.a-x'.a)*(y.a-y'.a)+(x.d-x'.d)*(y.d-y'.d) := by
  have hx := (change_bound x y x' y' h h' h₁ h₂).1
  have hy := (change_bound y x y' x' (by rwa [gap_comm]) (by rwa [gap_comm])
    (by rwa [gap_comm]) (by rwa [gap_comm])).1
  have habs := mul_le_mul hx hy (abs_nonneg _) (by positivity)
  rw [← abs_mul] at habs
  have hn := (abs_le.mp (le_refl (|(x.u-x'.u)*(y.u-y'.u)|))).1
  have hm := mul_nonneg (add_nonneg (abs_nonneg (x.a-x'.a)) (abs_nonneg (x.d-x'.d)))
    (add_nonneg (abs_nonneg (y.a-y'.a)) (abs_nonneg (y.d-y'.d)))
  nlinarith only [(gap_change x y x' y' h h' h₁ h₂).2.2, habs, hn, hm]

end BorsukFormal.Cospherical.Equilateral

namespace BorsukFormal.Cospherical.Equilateral

/-- Scalar form of the angle bound after dividing by the two positive vertical gaps. -/
def RatioBound (s t : ℝ) : Prop :=
  1-s*t ≤ (1/100000)*(1+|s|)*(1+|t|)

theorem RatioBound.symm {s t : ℝ} (h : RatioBound s t) : RatioBound t s := by
  unfold RatioBound at *
  linarith only [h]

theorem RatioBound.neg_neg {s t : ℝ} (h : RatioBound s t) : RatioBound (-s) (-t) := by
  simpa [RatioBound] using h

theorem RatioBound.sum_ne_zero {s t : ℝ} (h : RatioBound s t) : s+t ≠ 0 := by
  intro he
  have ht : t = -s := by linarith only [he]
  subst t
  have hab := sq_nonneg (|s|-1)
  simp only [RatioBound, mul_neg, sub_neg_eq_add, abs_neg] at h
  nlinarith only [h, hab, sq_abs s, sq_nonneg s]

private theorem RatioBound.small_of_nonneg_of_sum_neg {s t : ℝ} (h : RatioBound s t)
    (ht : 0 ≤ t) (hsum : s+t < 0) : t < 2/100000 := by
  have hs : s < 0 := by linarith only [ht, hsum]
  simp only [RatioBound, abs_of_neg hs, abs_of_nonneg ht] at h
  by_contra! hn
  rcases lt_or_ge t 1 with hs₁ | hs₁
  · have ha := mul_pos (sub_pos.mpr hs₁) (show 0 < 99999/100000 + (-s)/100000 by linarith)
    have hb := mul_nonneg (show 0 ≤ t-2/100000 by linarith) (show 0 ≤ -s by linarith)
    nlinarith only [ha, hb, h, hn]
  · have ha := mul_nonneg (show 0 ≤ -s-1 by linarith) (show 0 ≤ t-1 by linarith)
    nlinarith only [ha, h, hs₁, hs, mul_nonneg (neg_nonneg.mpr hs.le) ht]

theorem RatioBound.small_fixed_of_flip {s s' t : ℝ} (h : RatioBound s t) (h' : RatioBound s' t)
    (hflip : (s+t < 0 ∧ 0 < s'+t) ∨ (s'+t < 0 ∧ 0 < s+t)) : |t| < 2/100000 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hflip.elim (fun hfl => h.small_of_nonneg_of_sum_neg ht hfl.1)
      (fun hfl => h'.small_of_nonneg_of_sum_neg ht hfl.1)
  · rw [abs_of_neg ht]
    have ht' := (neg_pos.mpr ht).le
    exact hflip.elim
      (fun hfl => h'.neg_neg.small_of_nonneg_of_sum_neg ht' (by linarith only [hfl.2]))
      (fun hfl => h.neg_neg.small_of_nonneg_of_sum_neg ht' (by linarith only [hfl.2]))

theorem RatioBound.large_moving_of_small_fixed {s t : ℝ} (h : RatioBound s t)
    (ht : |t| < 2/100000) : 100 < |s| := by
  by_contra! hs
  have hp := mul_le_mul hs ht.le (abs_nonneg t) (by norm_num)
  have hq := mul_le_mul (add_le_add_left hs 1) (add_le_add_left ht.le 1)
    (by positivity) (by norm_num)
  have hr := le_abs_self (s*t)
  rw [abs_mul] at hr
  unfold RatioBound at h
  linarith only [hp, hq, hr, h]

theorem RatioBound.moving_sign_of_small_fixed {s t : ℝ} (h : RatioBound s t)
    (ht : |t| < 2/100000) : (s < 0 ↔ s+t < 0) ∧ (0 < s ↔ 0 < s+t) := by
  have hs := h.large_moving_of_small_fixed ht
  have ht₁ := le_abs_self t
  have ht₂ := (abs_le.mp (le_refl |t|)).1
  rcases le_or_gt 0 s with hh | hh
  · rw [abs_of_nonneg hh] at hs
    constructor <;> constructor <;> intro hh' <;> linarith only [hh, hh', hs, ht, ht₁, ht₂]
  · rw [abs_of_neg hh] at hs
    constructor <;> constructor <;> intro hh' <;> linarith only [hh, hh', hs, ht, ht₁, ht₂]

theorem ratio_bound_of_edges (x y x' y' : Vertex) (h : gap x y = 0) (h' : gap x' y' = 0)
    (h₁ : 0 ≤ gap x y') (h₂ : 0 ≤ gap x' y)
    (hx : 0 < x.d-x'.d) (hy : y.d-y'.d < 0) :
    RatioBound ((x.a-x'.a)/(x.d-x'.d)) ((y.a-y'.a)/(y'.d-y.d)) := by
  have hy' : 0 < y'.d-y.d := by linarith only [hy]
  have hm : 0 < (x.d-x'.d)*(y'.d-y.d) := mul_pos hx hy'
  have hangle := angle_bound x y x' y' h h' h₁ h₂
  rw [abs_of_pos hx, abs_of_neg hy] at hangle
  unfold RatioBound
  apply le_of_mul_le_mul_right _ hm
  simp only [abs_div, abs_of_pos hx, abs_of_pos hy']
  field_simp
  nlinarith only [hangle]

end BorsukFormal.Cospherical.Equilateral


namespace BorsukFormal.Cospherical.Equilateral

private theorem square_remainder_bound (x x' : Vertex)
    (hu : |x.u-x'.u| ≤ (31/10000)*|x.a-x'.a|)
    (hg : |x.g-x'.g| ≤ (31/10000)*|x.a-x'.a|) :
    ((x.u-x'.u)^2+(x.u-x'.u)*(x.g-x'.g)/2-(x.g-x'.g)^2)/(3/4) ≤
      (1/1000)*(x.a-x'.a)^2 := by
  have h₁ := mul_le_mul hu hu (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hu hg (abs_nonneg _) (by positivity)
  rw [← sq, sq_abs] at h₁
  rw [← abs_mul] at h₂
  have h₃ := le_abs_self ((x.u-x'.u)*(x.g-x'.g))
  nlinarith only [h₁, h₂, h₃, sq_abs (x.a-x'.a), sq_nonneg (x.a-x'.a), sq_nonneg (x.g-x'.g)]

private theorem remainder_bound_of_thin (x y x' y' : Vertex)
    (he : gap x y = 0) (he' : gap x' y' = 0)
    (h₁ : 0 ≤ gap x y') (h₂ : 0 ≤ gap x' y)
    (hxd : 0 < x.d) (hxd' : x'.d < 0)
    (hthin : x.d-x'.d < |x.a-x'.a|/100) :
    ((x.u-x'.u)^2+(x.u-x'.u)*(x.g-x'.g)/2-(x.g-x'.g)^2)/(3/4) ≤
      (1/1000)*(x.a-x'.a)^2 := by
  obtain ⟨hu, hg⟩ := change_bound x y x' y' he he' h₁ h₂
  rw [abs_of_pos (by linarith only [hxd, hxd'] : 0 < x.d-x'.d)] at hu hg
  apply square_remainder_bound x x' <;> linarith only [hu, hg, hthin, abs_nonneg (x.a-x'.a)]

/-- If the horizontal coordinate of the fixed minus-side endpoint is bracketed
by two sufficiently flat plus-side endpoints, their shared right point has lower u. -/
theorem ordered_right_of_flat (x₀ x₁ y x' y' : Vertex)
    (he₀ : gap x₀ y = 0) (he₁ : gap x₁ y = 0) (he' : gap x' y' = 0)
    (hc₀ : 0 ≤ gap x₀ y') (hc₁ : 0 ≤ gap x₁ y') (hc' : 0 ≤ gap x' y)
    (hx₀ : 0 < x₀.d) (hx₁ : 0 < x₁.d) (hx' : x'.d < 0)
    (hy : y.d < 0) (hy' : 0 < y'.d)
    (ha₀ : x₀.a < x'.a) (ha₁ : x'.a < x₁.a)
    (ht₀ : x₀.d-x'.d < |x₀.a-x'.a|/100)
    (ht₁ : x₁.d-x'.d < |x₁.a-x'.a|/100) :
    y.u < y'.u := by
  have hn : 0 < x₁.a-x₀.a := by linarith only [ha₀, ha₁]
  let t := (x₁.a-x'.a)/(x₁.a-x₀.a)
  let s := (x'.a-x₀.a)/(x₁.a-x₀.a)
  have ht : 0 < t := div_pos (sub_pos.mpr ha₁) hn
  have hs : 0 < s := div_pos (sub_pos.mpr ha₀) hn
  have hts : t+s = 1 := by
    dsimp [t, s]
    field_simp [hn.ne']
    ring
  have ha : t*(x₀.a-x'.a)+s*(x₁.a-x'.a) = 0 := by
    dsimp [t, s]
    field_simp [hn.ne']
    ring
  let L := t*(x₀.u-x'.u)+s*(x₁.u-x'.u)
  let D := t*(x₀.d-x'.d)+s*(x₁.d-x'.d)
  let G := t*(x₀.g-x'.g)+s*(x₁.g-x'.g)
  have hD : 0 < D := add_pos (mul_pos ht (sub_pos.mpr (hx'.trans hx₀)))
    (mul_pos hs (sub_pos.mpr (hx'.trans hx₁)))
  obtain ⟨h₀lo, h₀hi, _⟩ := gap_change x₀ y x' y' he₀ he' hc₀ hc'
  obtain ⟨h₁lo, h₁hi, _⟩ := gap_change x₁ y x' y' he₁ he' hc₁ hc'
  have hlo : D*y'.d-(2/3)*L*y'.u ≤ G := by
    dsimp [D, L, G]
    nlinarith only [mul_le_mul_of_nonneg_left h₀lo ht.le, mul_le_mul_of_nonneg_left h₁lo hs.le,
      congrArg (fun r : ℝ => y'.a*r) ha]
  have hhi : G ≤ D*y.d-(2/3)*L*y.u := by
    dsimp [D, L, G]
    nlinarith only [mul_le_mul_of_nonneg_left h₀hi ht.le, mul_le_mul_of_nonneg_left h₁hi hs.le,
      congrArg (fun r : ℝ => y.a*r) ha]
  have hL : 0 < L := by
    by_contra! hLn
    have hG₀ : 0 < G := by
      nlinarith only [hlo, mul_pos hD hy', mul_nonpos_of_nonpos_of_nonneg hLn y'.u_nonneg]
    have hG₁ : G ≤ -(1/1000000)*L := by
      nlinarith only [hhi, mul_neg_of_pos_of_neg hD hy, y.u_nonneg,
        mul_nonneg (neg_nonneg.mpr hLn) (sub_nonneg.mpr y.u_le),
        mul_nonneg (neg_nonneg.mpr hLn) y.u_nonneg]
    let T := t*(x₀.a-x'.a)^2+s*(x₁.a-x'.a)^2
    have hT : 0 < T := add_pos (mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr ha₀.ne)))
      (mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.mpr ha₁.ne')))
    have hd₀ : x'.d^2 ≤ (1/10000)*(x₀.a-x'.a)^2 := by
      have h := abs_of_neg hx'
      have hle : |x'.d| ≤ |x₀.a-x'.a|/100 := by rw [h]; linarith only [ht₀, hx₀]
      have hm := mul_le_mul hle hle (abs_nonneg _) (by positivity)
      rw [← sq, sq_abs] at hm
      nlinarith only [hm, sq_abs (x₀.a-x'.a)]
    have hd₁ : x'.d^2 ≤ (1/10000)*(x₁.a-x'.a)^2 := by
      have h := abs_of_neg hx'
      have hle : |x'.d| ≤ |x₁.a-x'.a|/100 := by rw [h]; linarith only [ht₁, hx₁]
      have hm := mul_le_mul hle hle (abs_nonneg _) (by positivity)
      rw [← sq, sq_abs] at hm
      nlinarith only [hm, sq_abs (x₁.a-x'.a)]
    have hQlo : (1-1/10000)*T ≤
        t*(x₀.a^2+x₀.d^2)+s*(x₁.a^2+x₁.d^2)-(x'.a^2+x'.d^2) := by
      dsimp [T]
      nlinarith only [mul_le_mul_of_nonneg_left hd₀ ht.le, mul_le_mul_of_nonneg_left hd₁ hs.le,
        mul_nonneg ht.le (sq_nonneg x₀.d), mul_nonneg hs.le (sq_nonneg x₁.d),
        congrArg (fun r : ℝ => (2*x'.a)*r) ha,
        congrArg (fun r : ℝ => (x'.a^2+x'.d^2)*r) hts]
    have hcoef : (x'.u/2-2*x'.g)/(3/4) ≤ 1/250000 := by
      linarith only [x'.u_le, x'.g_nonneg]
    have hlin : (2+(2*x'.u+x'.g/2)/(3/4))*L + ((x'.u/2-2*x'.g)/(3/4))*G ≤ 0 := by
      have hp := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2+(2*x'.u+x'.g/2)/(3/4)-(1/250000)*(1/1000000) by
          linarith only [x'.u_nonneg, x'.g_nonneg]) hLn
      nlinarith only [hp, mul_le_mul_of_nonneg_right hcoef hG₀.le, hG₁]
    have hR₀ := remainder_bound_of_thin x₀ y x' y' he₀ he' hc₀ hc' hx₀ hx' ht₀
    have hR₁ := remainder_bound_of_thin x₁ y x' y' he₁ he' hc₁ hc' hx₁ hx' ht₁
    dsimp [L, G] at hlin
    dsimp [T] at hQlo hT
    nlinarith only [hT, hQlo, hlin, mul_le_mul_of_nonneg_left hR₀ ht.le,
      mul_le_mul_of_nonneg_left hR₁ hs.le,
      congrArg (fun r : ℝ => t*r) x₀.curve, congrArg (fun r : ℝ => s*r) x₁.curve,
      congrArg (fun r : ℝ => (t+s)*r) x'.curve,
      congrArg (fun r : ℝ => (x'.a^2+x'.d^2)*r) hts]
  by_contra! hyu
  nlinarith only [hlo, hhi, mul_pos hD hy', mul_neg_of_pos_of_neg hD hy,
    mul_nonneg hL.le (sub_nonneg.mpr hyu)]

end BorsukFormal.Cospherical.Equilateral



