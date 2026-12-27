module

public import BorsukFormal.Cospherical.Sectors
public import BorsukFormal.Cospherical.Recolor

@[expose] public section

open Set

namespace BorsukFormal.Cospherical

noncomputable section

open Plane PolarPoint

abbrev pointEdge {X : Set PolarPoint} (x y : X) : Prop := Edge x.1 y.1

namespace PolarConfig

variable {r : ℝ} {X : Set PolarPoint} (K : PolarConfig r X)

private def Low (x : X) : Prop := x.1 = right ∨ x.1.h < 0

private def initial (e : V) (x : X) : Fin 5 := by
  classical
  exact if Low x then 4 else quadrantColor true e x.1.w

include K

private theorem low_edge_impossible {x y : X} (hx : Low x) (hy : Low y) :
    ¬ pointEdge x y := by
  have hb (z : X) (hz : Low z) : normSq z.1 ≤ 1/4 := by
    rcases hz with hz | hz
    · exact le_of_eq (hz ▸ normSq_right)
    · exact (K.normSq_lt_of_height_neg z hz).le
  intro h
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact not_edge_self right (by simpa only [pointEdge, hx, hy] using h)
  · exact (distSq_lt_of_normSq (hb x (Or.inl hx)) (K.normSq_lt_of_height_neg y hy)).ne h
  · exact (distSq_lt_of_normSq (hb y (Or.inl hy)) (K.normSq_lt_of_height_neg x hx)).ne h.symm
  · exact (distSq_lt_of_normSq (hb x (Or.inr hx)) (K.normSq_lt_of_height_neg y hy)).ne h

private theorem initial_proper_off_left {e : V} (he : Good (X := X) e) (hao : apex r ∉ X) :
    ∀ x y : X, x ≠ K.leftPoint → y ≠ K.leftPoint → pointEdge x y →
      initial e x ≠ initial e y := by
  intro x y hxl hyl hxy heq
  by_cases hx : Low x <;> by_cases hy : Low y
  · exact K.low_edge_impossible hx hy hxy
  · exact quadrantColor_ne_four true e y.1.w
      (by simpa only [initial, ite_eq_left hx, ite_eq_right hy] using heq.symm)
  · exact quadrantColor_ne_four true e x.1.w
      (by simpa only [initial, ite_eq_right hx, ite_eq_left hy] using heq)
  · have hb (z : X) (hl : z ≠ K.leftPoint) (hn : ¬ Low z) :
        z.1 ≠ left ∧ z.1 ≠ right ∧ 0 ≤ z.1.h :=
      ⟨fun h => hl (Subtype.ext h), fun h => hn (Or.inl h), le_of_not_gt (fun h => hn (Or.inr h))⟩
    have hc := K.same_quadrant_edge_meets_apex he (hb x hxl hx) (hb y hyl hy)
      (by simpa only [initial, ite_eq_right hx, ite_eq_right hy] using heq) hxy
    exact hc.elim (fun h => hao (h ▸ x.2)) (fun h => hao (h ▸ y.2))

/-- The three neighbors that prevent moving a left neighbor out of the first quadrant. -/
structure Blocker (r : ℝ) (X : Set PolarPoint) (e : V) (y : X) where
  edgeLeft : Edge y.1 left
  neRight : y.1 ≠ right
  inNE : neSector e y.1.w
  sideOne : X
  sideThree : X
  below : X
  edgeOne : pointEdge y sideOne
  edgeThree : pointEdge y sideThree
  edgeBelow : pointEdge y below
  sgnOne : seSector e (-sideOne.1.w)
  sgnThree : nwSector e (-sideThree.1.w)
  heightOne : 0 ≤ sideOne.1.h
  heightThree : 0 ≤ sideThree.1.h
  one_ne_left : sideOne.1 ≠ left
  three_ne_left : sideThree.1 ≠ left
  lowBelow : below.1 = right ∨ below.1.h < 0

theorem exists_blocker {e : V} (he : Good (X := X) e) (hao : apex r ∉ X)
    (bad : ¬ ∃ c, ProperFive (pointEdge (X := X)) c) : ∃ y, Nonempty (Blocker r X e y) := by
  obtain ⟨y, _, hcolor, hyp, h⟩ := exists_blocked_neighbor (edge := pointEdge (X := X))
    (by intro _ _ h; exact PolarPoint.Edge.symm h) (fun x => not_edge_self x.1)
    K.leftPoint (initial e) (K.initial_proper_off_left he hao) bad
  obtain ⟨z₁, hz₁, hc₁, he₁⟩ := h ⟨1, Or.inl rfl⟩
  obtain ⟨z₃, hz₃, hc₃, he₃⟩ := h ⟨3, Or.inr (Or.inl rfl)⟩
  obtain ⟨z₅, _, hc₅, he₅⟩ := h ⟨4, Or.inr (Or.inr rfl)⟩
  have high (z : X) (i : Fin 5) (hi : i ≠ 4) (hcol : initial e z = i) :
      ¬ Low z ∧ quadrantColor true e z.1.w = i := by
    by_cases hl : Low z
    · exact False.elim (hi (by simpa only [initial, ite_eq_left hl] using hcol.symm))
    · exact ⟨hl, by simpa only [initial, ite_eq_right hl] using hcol⟩
  obtain ⟨hy, hyc⟩ := high y 0 (by decide) hcolor
  obtain ⟨h₁, hc₁'⟩ := high z₁ 1 (by decide) hc₁
  obtain ⟨h₃, hc₃'⟩ := high z₃ 3 (by decide) hc₃
  obtain ⟨hNW, h₁up⟩ := (quadrantColor_one_iff true e z₁.1.w).mp hc₁'
  obtain ⟨hSE, h₃down⟩ := (quadrantColor_three_iff true e z₃.1.w).mp hc₃'
  have hw₁ : z₁.1.w ≠ 0 := by
    intro hw
    simp [vertical, hw] at h₁up
  have hw₃ : z₃.1.w ≠ 0 := by
    intro hw
    simp [hw] at hSE
  have hlow : Low z₅ := by
    by_contra hl
    exact quadrantColor_ne_four true e z₅.1.w (by simpa only [initial, ite_eq_right hl] using hc₅)
  have hNW' : dot e z₁.1.w < 0 :=
    lt_of_le_of_ne (le_of_not_gt hNW) (he z₁ hw₁).1
  have hSE' : cross e z₃.1.w < 0 :=
    lt_of_le_of_ne (le_of_not_gt (by simpa [vertical] using h₃down)) (he z₃ hw₃).2
  refine ⟨y, ⟨⟨PolarPoint.Edge.symm hyp, fun h => hy (Or.inl h), ?_,
    z₁, z₃, z₅, he₁, he₃, he₅, ?_, ?_,
    le_of_not_gt (fun h => h₁ (Or.inr h)), le_of_not_gt (fun h => h₃ (Or.inr h)),
    fun h => hz₁ (Subtype.ext h), fun h => hz₃ (Subtype.ext h), hlow⟩⟩⟩
  · simpa [neSector, vertical] using (quadrantColor_zero_iff true e y.1.w).mp hyc
  · exact ⟨by simpa using neg_pos.mpr hNW',
      by simpa [vertical] using neg_neg_of_pos (show 0 < cross e z₁.1.w by simpa [vertical] using h₁up)⟩
  · exact ⟨by simpa using neg_neg_of_pos hSE, by simpa using neg_pos.mpr hSE'⟩

namespace Blocker

variable {e : V} {y : X} (b : Blocker r X e y)

include b in
theorem Y_inNE : neSector e (Y y.1) := by
  have hh := inv_pos.mpr (K.height_pos_of_edge_left b.edgeLeft b.neRight)
  exact ⟨by simpa [Y] using mul_pos hh b.inNE.1, by simpa [Y] using mul_pos hh b.inNE.2⟩

theorem eq_one : dot (-b.sideOne.1.w) (Y y.1) = d r b.sideOne.1 * D r y.1 + H r b.sideOne.1 :=
  (K.support_eq_iff b.edgeLeft b.neRight b.sideOne).2 b.edgeOne

theorem eq_three :
    dot (-b.sideThree.1.w) (Y y.1) = d r b.sideThree.1 * D r y.1 + H r b.sideThree.1 :=
  (K.support_eq_iff b.edgeLeft b.neRight b.sideThree).2 b.edgeThree

theorem H_one_nonneg : 0 ≤ H r b.sideOne.1 :=
  mul_nonneg K.height_factor_pos.le b.heightOne

theorem H_three_nonneg : 0 ≤ H r b.sideThree.1 :=
  mul_nonneg K.height_factor_pos.le b.heightThree

theorem dot_one_nonneg : 0 ≤ dot (-b.sideOne.1.w) (Y y.1) := by
  rw [b.eq_one K]
  exact add_nonneg (mul_nonneg (K.d_nonneg _) (K.D_nonneg _ b.edgeLeft b.neRight))
    (b.H_one_nonneg K)

theorem dot_three_nonneg : 0 ≤ dot (-b.sideThree.1.w) (Y y.1) := by
  rw [b.eq_three K]
  exact add_nonneg (mul_nonneg (K.d_nonneg _) (K.D_nonneg _ b.edgeLeft b.neRight))
    (b.H_three_nonneg K)

private theorem side_rhs_pos {z : X} (hz : z.1 ≠ left) (hh : 0 ≤ z.1.h)
    (hD : 0 < D r y.1) : 0 < d r z.1 * D r y.1 + H r z.1 := by
  rcases lt_or_eq_of_le (K.d_nonneg z) with hd | hd
  · exact add_pos_of_pos_of_nonneg (mul_pos hd hD) (mul_nonneg K.height_factor_pos.le hh)
  · have hhp : 0 < z.1.h := lt_of_le_of_ne hh (fun hn =>
      hz (eq_left_of_d_height_zero (K.onSphere _ z.2) hd.symm hn.symm))
    rw [← hd, zero_mul, zero_add]
    exact mul_pos K.height_factor_pos hhp

theorem det_sides_pos
    (h : 0 < dot (-b.sideOne.1.w) (Y y.1) ∨ 0 < dot (-b.sideThree.1.w) (Y y.1)) :
    0 < cross (-b.sideOne.1.w) (-b.sideThree.1.w) :=
  sides_cross_pos b.sgnOne b.sgnThree (b.Y_inNE K) (b.dot_one_nonneg K) (b.dot_three_nonneg K) h

theorem det_sides_pos_of_D (hD : 0 < D r y.1) :
    0 < cross (-b.sideOne.1.w) (-b.sideThree.1.w) := by
  apply b.det_sides_pos K
  exact Or.inl ((b.eq_one K).symm ▸ side_rhs_pos K b.one_ne_left b.heightOne hD)

omit K in
theorem span {u : V} (hu : neSector e u)
    (hdet : 0 < cross (-b.sideOne.1.w) (-b.sideThree.1.w)) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s • (-b.sideOne.1.w) + t • (-b.sideThree.1.w) = u :=
  positive_combination hdet (side_cross b.sgnOne b.sgnThree hu).1
    (side_cross b.sgnOne b.sgnThree hu).2

end Blocker

private theorem mix_support {y z low : X} (hy : Edge y.1 left) (hyr : y.1 ≠ right)
    (hyz : pointEdge y z) (hylow : pointEdge y low)
    (hz : z.1 ≠ left) (hhz : 0 ≤ z.1.h) (hlow : low.1.h < 0) :
    ∃ t m : ℝ, 0 ≤ t ∧ 0 < m ∧
      let U := m⁻¹ • ((-z.1.w) + t • (-low.1.w))
      dot U (Y y.1) = D r y.1 ∧
      ∀ v : X, Edge v.1 left → v.1 ≠ right → dot U (Y v.1) ≤ D r v.1 := by
  have hhL : H r low.1 < 0 := mul_neg_of_pos_of_neg K.height_factor_pos hlow
  have hhZ : 0 ≤ H r z.1 := mul_nonneg K.height_factor_pos.le hhz
  let t := H r z.1 / (-H r low.1)
  let m := d r z.1 + t * d r low.1
  have ht : 0 ≤ t := div_nonneg hhZ (neg_pos.mpr hhL).le
  have hdL : 0 < d r low.1 := by
    rw [d_eq_gap (K.onSphere _ low.2)]
    have hd := distSq_lt_of_normSq (le_of_eq normSq_right) (K.normSq_lt_of_height_neg low hlow)
    rw [distSq_comm] at hd
    linarith only [hd]
  have hm : 0 < m := by
    rcases lt_or_eq_of_le hhZ with hpos | hzero
    · exact add_pos_of_nonneg_of_pos (K.d_nonneg z) (mul_pos (div_pos hpos (neg_pos.mpr hhL)) hdL)
    · have hzh : z.1.h = 0 := by
        unfold H at hzero
        exact (mul_eq_zero.mp hzero.symm).resolve_left K.height_factor_pos.ne'
      have hdZ : 0 < d r z.1 := lt_of_le_of_ne (K.d_nonneg z) (fun he =>
        hz (eq_left_of_d_height_zero (K.onSphere _ z.2) he.symm hzh))
      exact add_pos_of_pos_of_nonneg hdZ (mul_nonneg ht hdL.le)
  have hcancel : H r z.1 + t * H r low.1 = 0 := by
    dsimp [t]
    field_simp [hhL.ne]
    ring
  have combine (v : X) (hv : Edge v.1 left) (hvr : v.1 ≠ right) :
      dot (-z.1.w) (Y v.1) + t * dot (-low.1.w) (Y v.1) ≤ m * D r v.1 := by
    have hzv := K.support_le hv hvr z
    have hlv := mul_le_mul_of_nonneg_left (K.support_le hv hvr low) ht
    dsimp only [m]
    nlinarith only [hzv, hlv, hcancel]
  refine ⟨t, m, ht, hm, ?_⟩
  simp only [dot_smul_left, dot_add_left]
  constructor
  · rw [(K.support_eq_iff hy hyr z).2 hyz, (K.support_eq_iff hy hyr low).2 hylow]
    have hprod : d r z.1 * D r y.1 + H r z.1 +
        t * (d r low.1 * D r y.1 + H r low.1) = m * D r y.1 := by
      dsimp only [m]
      nlinarith only [hcancel]
    rw [hprod, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  · intro v hv hvr
    have h := mul_le_mul_of_nonneg_left (combine v hv hvr) (inv_nonneg.mpr hm.le)
    simpa only [← mul_assoc m⁻¹ m, inv_mul_cancel₀ hm.ne', one_mul] using h

theorem Blocker.exists_support_direction {e : V} {y : X} (b : Blocker r X e y)
    (hD : 0 < D r y.1) :
    ∃ u : V, cross u (Y y.1) ≠ 0 ∧ dot u (Y y.1) = D r y.1 ∧
      ∀ v : X, Edge v.1 left → v.1 ≠ right → dot u (Y v.1) ≤ D r v.1 := by
  have hlo : b.below.1.h < 0 := by
    rcases b.lowBelow with hh | hh
    · have he : Edge y.1 right := hh ▸ b.edgeBelow
      exact False.elim (hD.ne' ((K.D_eq_zero_iff b.edgeLeft b.neRight).2 he))
    · exact hh
  have hsgn := side_cross b.sgnOne b.sgnThree (b.Y_inNE K)
  by_cases hcut : 0 ≤ cross (-b.below.1.w) (Y y.1)
  · obtain ⟨t, m, ht, hm, hEq, hLe⟩ := K.mix_support b.edgeLeft b.neRight b.edgeOne
      b.edgeBelow b.one_ne_left b.heightOne hlo
    refine ⟨m⁻¹ • ((-b.sideOne.1.w) + t • (-b.below.1.w)), ?_, hEq, hLe⟩
    simp only [cross_smul_left, cross_add_left]
    exact (mul_pos (inv_pos.mpr hm)
      (add_pos_of_pos_of_nonneg hsgn.1 (mul_nonneg ht hcut))).ne'
  · obtain ⟨t, m, ht, hm, hEq, hLe⟩ := K.mix_support b.edgeLeft b.neRight b.edgeThree
      b.edgeBelow b.three_ne_left b.heightThree hlo
    refine ⟨m⁻¹ • ((-b.sideThree.1.w) + t • (-b.below.1.w)), ?_, hEq, hLe⟩
    simp only [cross_smul_left, cross_add_left]
    rw [cross_swap (-b.sideThree.1.w) (Y y.1)]
    exact (mul_neg_of_pos_of_neg (inv_pos.mpr hm)
      (add_neg_of_neg_of_nonpos (neg_neg_of_pos hsgn.2)
        (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hcut)))).ne

private def Candidate (r : ℝ) (X : Set PolarPoint) (y : X) : Prop :=
  ∃ e, Nonempty (Blocker r X e y)

omit K in
private theorem neSector_of_scaled_eq {e u v : V} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a • u = b • v) (hv : neSector e v) : neSector e u := by
  have hd := congrArg (dot e) heq
  have hc := congrArg (cross e) heq
  rw [dot_smul_right, dot_smul_right] at hd
  rw [cross_smul_right, cross_smul_right] at hc
  exact ⟨pos_of_mul_pos_right (hd.symm ▸ mul_pos hb hv.1) ha.le,
    pos_of_mul_pos_right (hc.symm ▸ mul_pos hb hv.2) ha.le⟩

/-- In a new quadrant whose blocker is below the maximal value of D, the two
side constraints force the old blocker into the same quadrant. -/
private theorem max_support_forces_quadrant {a : V} {i k : X}
    (hi : Edge i.1 left) (hir : i.1 ≠ right) (b : Blocker r X a k)
    {u : V} (hu : neSector a u) (hDi : 0 < D r i.1)
    (hMax : D r k.1 ≤ D r i.1)
    (hiU : dot u (Y i.1) = D r i.1) (hkU : dot u (Y k.1) ≤ D r k.1) :
    neSector a (Y i.1) := by
  have hDk : 0 < D r k.1 := (neSector_dot_pos hu (b.Y_inNE K)).trans_le hkU
  have hdet := b.det_sides_pos_of_D K hDk
  obtain ⟨s, t, hs, ht, huEq⟩ := b.span hu hdet
  let n₁ := -b.sideOne.1.w
  let n₃ := -b.sideThree.1.w
  let d₀ := s*d r b.sideOne.1 + t*d r b.sideThree.1
  let h₀ := s*H r b.sideOne.1 + t*H r b.sideThree.1
  have huDot (x : V) : dot u x = s*dot n₁ x + t*dot n₃ x := by
    rw [← huEq, dot_add_left, dot_smul_left, dot_smul_left]
  have hkEq : dot u (Y k.1) = d₀*D r k.1+h₀ := by
    rw [huDot, show dot n₁ (Y k.1) = _ from b.eq_one K,
      show dot n₃ (Y k.1) = _ from b.eq_three K]
    unfold d₀ h₀
    ring
  have hiL₁ : dot n₁ (Y i.1) ≤ d r b.sideOne.1*D r i.1+H r b.sideOne.1 :=
    K.support_le hi hir b.sideOne
  have hiL₃ : dot n₃ (Y i.1) ≤ d r b.sideThree.1*D r i.1+H r b.sideThree.1 :=
    K.support_le hi hir b.sideThree
  have hiLe : D r i.1 ≤ d₀*D r i.1+h₀ := by
    have he : D r i.1 = s*dot n₁ (Y i.1)+t*dot n₃ (Y i.1) :=
      hiU.symm.trans (huDot _)
    unfold d₀ h₀
    nlinarith only [he, mul_le_mul_of_nonneg_left hiL₁ hs.le, mul_le_mul_of_nonneg_left hiL₃ ht.le]
  have h₀pos : 0 ≤ h₀ :=
    add_nonneg (mul_nonneg hs.le (b.H_one_nonneg K)) (mul_nonneg ht.le (b.H_three_nonneg K))
  rw [hkEq] at hkU
  have hd₀ : d₀ ≤ 1 := by
    by_contra! hd
    nlinarith only [hkU, h₀pos, mul_pos (sub_pos.mpr hd) hDk]
  have hprod := mul_nonneg (sub_nonneg.mpr hd₀) (sub_nonneg.mpr hMax)
  have hiTight : dot u (Y i.1) = d₀*D r i.1+h₀ := by
    rw [hiU]
    nlinarith only [hiLe, hkU, hprod]
  have hiTight₁ : dot n₁ (Y i.1) = d r b.sideOne.1*D r i.1+H r b.sideOne.1 := by
    rw [huDot] at hiTight
    dsimp only [d₀, h₀] at hiTight
    refine le_antisymm hiL₁ ?_
    by_contra! htight
    nlinarith only [hiTight, mul_pos hs (sub_pos.mpr htight), mul_le_mul_of_nonneg_left hiL₃ ht.le]
  have hiTight₃ : dot n₃ (Y i.1) = d r b.sideThree.1*D r i.1+H r b.sideThree.1 := by
    rw [huDot] at hiTight
    dsimp only [d₀, h₀] at hiTight
    refine le_antisymm hiL₃ ?_
    by_contra! htight
    nlinarith only [hiTight, mul_pos ht (sub_pos.mpr htight), mul_le_mul_of_nonneg_left hiL₁ hs.le]
  by_cases he : D r k.1 = D r i.1
  · have hY : Y i.1 = Y k.1 := eq_of_dots hdet.ne'
      (by rw [hiTight₁, show dot n₁ (Y k.1) = _ from b.eq_one K, he])
      (by rw [hiTight₃, show dot n₃ (Y k.1) = _ from b.eq_three K, he])
    rw [hY]
    exact b.Y_inNE K
  · have hdEq : d₀ = 1 := by
      by_contra hne
      have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne hd₀ hne))
        (sub_pos.mpr (lt_of_le_of_ne hMax he))
      nlinarith only [hpos, hiLe, hkU]
    have hhEq : h₀ = 0 := by rw [hdEq, one_mul] at hkU; linarith only [h₀pos, hkU]
    have h₁ : H r b.sideOne.1 = 0 := by
      dsimp only [h₀] at hhEq
      rcases lt_or_eq_of_le (b.H_one_nonneg K) with hp | heq
      · exact False.elim ((add_pos_of_pos_of_nonneg (mul_pos hs hp)
          (mul_nonneg ht.le (b.H_three_nonneg K))).ne' hhEq)
      · exact heq.symm
    have h₃ : H r b.sideThree.1 = 0 := by
      dsimp only [h₀] at hhEq
      rw [h₁, mul_zero, zero_add] at hhEq
      exact (mul_eq_zero.mp hhEq).resolve_left ht.ne'
    apply neSector_of_scaled_eq hDk hDi ?_ (b.Y_inNE K)
    apply eq_of_dots hdet.ne'
    · rw [dot_smul_right, dot_smul_right, hiTight₁, show dot n₁ (Y k.1) = _ from b.eq_one K, h₁]
      ring
    · rw [dot_smul_right, dot_smul_right, hiTight₃, show dot n₃ (Y k.1) = _ from b.eq_three K, h₃]
      ring

private theorem positive_candidate_impossible [Fintype X] (hao : apex r ∉ X)
    (bad : ¬ ∃ c, ProperFive (pointEdge (X := X)) c)
    (h : ∃ y, Candidate r X y ∧ 0 < D r y.1) : False := by
  classical
  let T := Finset.univ.filter (Candidate r X)
  obtain ⟨y, hy, hypos⟩ := h
  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  obtain ⟨i, hiT, himax⟩ := Finset.exists_max_image T (fun x : X => D r x.1) ⟨y, hyT⟩
  have hiPos := hypos.trans_le (himax y hyT)
  obtain ⟨e, ⟨bi⟩⟩ := (Finset.mem_filter.mp hiT).2
  obtain ⟨u, hu, huEq, huLe⟩ := bi.exists_support_direction K hiPos
  obtain ⟨a, ha, hau, hai⟩ := exists_good_separating (X := X) hu
  obtain ⟨k, ⟨bk⟩⟩ := K.exists_blocker ha hao bad
  have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ⟨bk⟩⟩
  exact hai (K.max_support_forces_quadrant bi.edgeLeft bi.neRight bk hau
    hiPos (himax k hkT) huEq (huLe k bk.edgeLeft bk.neRight))

private theorem zero_candidates_have_basis [Fintype X] (hao : apex r ∉ X)
    (bad : ¬ ∃ c, ProperFive (pointEdge (X := X)) c)
    (hzero : ∀ y, Candidate r X y → D r y.1 = 0)
    {y : X} {e : V} (b : Blocker r X e y) :
    0 < cross (-b.sideOne.1.w) (-b.sideThree.1.w) := by
  classical
  by_contra hndet
  let n := -b.sideOne.1.w
  let m := -b.sideThree.1.w
  have hn0 : n ≠ 0 := by
    intro hn
    exact (show dot e n ≠ 0 from b.sgnOne.1.ne') (by simp [hn])
  have hnEq : dot n (Y y.1) = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (b.dot_one_nonneg K)
    exact fun h => hndet (b.det_sides_pos K (Or.inl h))
  have hmEq : dot m (Y y.1) = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (b.dot_three_nonneg K)
    exact fun h => hndet (b.det_sides_pos K (Or.inr h))
  have hDy := hzero y ⟨e, ⟨b⟩⟩
  have hH₁ : H r b.sideOne.1 = 0 := by
    have h := b.eq_one K
    change dot n (Y y.1) = _ at h
    rw [hDy, mul_zero, zero_add, hnEq] at h
    exact h.symm
  have hH₃ : H r b.sideThree.1 = 0 := by
    have h := b.eq_three K
    change dot m (Y y.1) = _ at h
    rw [hDy, mul_zero, zero_add, hmEq] at h
    exact h.symm
  obtain ⟨s, hs, hm⟩ := opposite_of_perp_sides b.sgnOne b.sgnThree (b.Y_inNE K) hnEq hmEq
  have hm' : m = (-s) • n := hm
  let T := Finset.univ.filter (Candidate r X)
  have perp (z : X) (hz : z ∈ T) : dot n (Y z.1) = 0 ∧ Y z.1 ≠ 0 := by
    have hcz := (Finset.mem_filter.mp hz).2
    have hzD := hzero z hcz
    obtain ⟨a, ⟨bz⟩⟩ := hcz
    have hz₁ := K.support_le bz.edgeLeft bz.neRight b.sideOne
    have hz₃ := K.support_le bz.edgeLeft bz.neRight b.sideThree
    rw [hzD, hH₁, mul_zero, add_zero] at hz₁
    rw [hzD, hH₃, mul_zero, add_zero, show -b.sideThree.1.w = m from rfl, hm',
      dot_smul_left] at hz₃
    refine ⟨le_antisymm hz₁ (le_of_not_gt ?_), neSector_nonzero (bz.Y_inNE K)⟩
    intro h
    exact (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hs) h).not_ge hz₃
  let O : Set V := ⋂ z ∈ T, {a | dot a (Y z.1) * cross a (Y z.1) < 0}
  have hO : IsOpen O := isOpen_biInter_finset fun z _ =>
    isOpen_lt ((continuous_dot_right (Y z.1)).mul (continuous_cross_right (Y z.1))) continuous_const
  have hnO : O.Nonempty := by
    refine ⟨n - quarter n, ?_⟩
    simp only [O, mem_iInter, mem_ofPred_eq]
    intro z hz
    obtain ⟨hz₁, hz₀⟩ := perp z hz
    have hc : cross n (Y z.1) ≠ 0 := by
      intro h
      have heq := dot_coords n (Y z.1) (Y z.1)
      simp only [hz₁, h, mul_zero, add_zero] at heq
      exact (mul_pos (sq_pos hn0) (sq_pos hz₀)).ne' heq
    rw [dot_sub_left, cross_sub_left, dot_quarter_left, cross_quarter_left, hz₁,
      zero_sub, neg_zero, sub_zero]
    nlinarith only [mul_self_pos.mpr hc]
  obtain ⟨a, haO, haG⟩ := exists_general hO hnO (Finset.univ.image fun x : X => x.1.w)
  obtain ⟨z, ⟨bz⟩⟩ := K.exists_blocker (good_of_general haG) hao bad
  have hzT : z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ⟨bz⟩⟩
  have hzneg : dot a (Y z.1) * cross a (Y z.1) < 0 :=
    mem_iInter.mp (mem_iInter.mp haO z) hzT
  have hzNE := bz.Y_inNE K
  exact (mul_pos hzNE.1 hzNE.2).not_gt hzneg

private theorem all_zero_candidates_impossible [Fintype X] (hao : apex r ∉ X)
    (bad : ¬ ∃ c, ProperFive (pointEdge (X := X)) c)
    (hzero : ∀ y, Candidate r X y → D r y.1 = 0) : False := by
  classical
  let T := Finset.univ.filter (Candidate r X)
  obtain ⟨e, he⟩ := exists_good (X := X)
  obtain ⟨y, ⟨by₀⟩⟩ := K.exists_blocker he hao bad
  have hy : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ⟨by₀⟩⟩
  let P := T.image fun x : X => Y x.1
  let S := P ∪ (P ×ˢ P).image fun z : V × V => z.1-z.2
  obtain ⟨u, _, hgen⟩ := exists_general isOpen_univ Set.univ_nonempty S
  obtain ⟨i, hiT, himax⟩ := Finset.exists_max_image T (fun x : X => dot u (Y x.1)) ⟨y, hy⟩
  have hiP : Y i.1 ∈ P := Finset.mem_image.mpr ⟨i, hiT, rfl⟩
  obtain ⟨ei, ⟨bi⟩⟩ := (Finset.mem_filter.mp hiT).2
  have hsep := (hgen (Y i.1) (Finset.mem_union_left _ hiP) (neSector_nonzero (bi.Y_inNE K))).2
  obtain ⟨a, ha, hau, hai⟩ := exists_good_separating (X := X) hsep
  obtain ⟨k, ⟨bk⟩⟩ := K.exists_blocker ha hao bad
  have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ⟨bk⟩⟩
  obtain ⟨s, t, hs, ht, huEq⟩ := bk.span hau (K.zero_candidates_have_basis hao bad hzero bk)
  have hsum (x : V) : dot u x =
      s*dot (-bk.sideOne.1.w) x + t*dot (-bk.sideThree.1.w) x := by
    rw [← huEq, dot_add_left, dot_smul_left, dot_smul_left]
  have hDi := hzero i (Finset.mem_filter.mp hiT).2
  have hDk := hzero k (Finset.mem_filter.mp hkT).2
  have hkEq : dot u (Y k.1) = s*H r bk.sideOne.1 + t*H r bk.sideThree.1 := by
    rw [hsum, bk.eq_one K, bk.eq_three K, hDk, mul_zero, mul_zero, zero_add, zero_add]
  have hi₁ := K.support_le bi.edgeLeft bi.neRight bk.sideOne
  have hi₃ := K.support_le bi.edgeLeft bi.neRight bk.sideThree
  rw [hDi, mul_zero, zero_add] at hi₁ hi₃
  have hval : dot u (Y i.1) = dot u (Y k.1) := le_antisymm
    (by
      rw [hsum (Y i.1), hkEq]
      exact add_le_add (mul_le_mul_of_nonneg_left hi₁ hs.le)
        (mul_le_mul_of_nonneg_left hi₃ ht.le))
    (himax k hkT)
  have hY : Y i.1 = Y k.1 := by
    by_contra hn
    have hkP : Y k.1 ∈ P := Finset.mem_image.mpr ⟨k, hkT, rfl⟩
    have hd : Y i.1 - Y k.1 ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(Y i.1, Y k.1), Finset.mem_product.mpr ⟨hiP, hkP⟩, rfl⟩)
    exact (hgen _ hd (sub_ne_zero.mpr hn)).1 (by rw [dot_sub_right, hval, sub_self])
  exact hai (hY.symm ▸ bk.Y_inNE K)

/-- The finite support argument covers the branch without the axial triangle point. -/
theorem finite_coloring_without_apex [Fintype X] (hao : apex r ∉ X) :
    ∃ c, ProperFive (pointEdge (X := X)) c := by
  by_contra bad
  by_cases hp : ∃ y, Candidate r X y ∧ 0 < D r y.1
  · exact K.positive_candidate_impossible hao bad hp
  · apply K.all_zero_candidates_impossible hao bad
    intro y hy
    obtain ⟨e, ⟨b⟩⟩ := hy
    exact le_antisymm (le_of_not_gt fun hh => hp ⟨y, ⟨e, ⟨b⟩⟩, hh⟩)
      (K.D_nonneg _ b.edgeLeft b.neRight)

end PolarConfig

end

end BorsukFormal.Cospherical
