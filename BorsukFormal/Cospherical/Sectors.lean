module

public import BorsukFormal.Cospherical.FiniteModel

@[expose] public section

open Set

namespace BorsukFormal.Cospherical

noncomputable section

open Plane PolarPoint

def vertical (upper : Bool) (e x : V) : ℝ :=
  if upper then cross e x else -cross e x

/-- Colors 0–3 progress around the four quadrants. The zero projection gets color 2. -/
def quadrantColor (upper : Bool) (e x : V) : Fin 5 :=
  if 0 < dot e x then
    if 0 < vertical upper e x then 0 else 3
  else if 0 < vertical upper e x then 1 else 2

theorem quadrantColor_ne_four (upper : Bool) (e x : V) :
    quadrantColor upper e x ≠ 4 := by
  unfold quadrantColor
  split_ifs <;> decide

theorem quadrantColor_zero_iff (upper : Bool) (e x : V) :
    quadrantColor upper e x = 0 ↔ 0 < dot e x ∧ 0 < vertical upper e x := by
  unfold quadrantColor
  split_ifs <;> simp_all

theorem quadrantColor_one_iff (upper : Bool) (e x : V) :
    quadrantColor upper e x = 1 ↔ ¬ 0 < dot e x ∧ 0 < vertical upper e x := by
  unfold quadrantColor
  split_ifs <;> simp_all

theorem quadrantColor_three_iff (upper : Bool) (e x : V) :
    quadrantColor upper e x = 3 ↔ 0 < dot e x ∧ ¬ 0 < vertical upper e x := by
  unfold quadrantColor
  split_ifs <;> simp_all

private theorem quadrantColor_east_iff (upper : Bool) (e x : V) :
    quadrantColor upper e x = 0 ∨ quadrantColor upper e x = 3 ↔ 0 < dot e x := by
  unfold quadrantColor
  split_ifs <;> simp_all

private theorem quadrantColor_upper_iff (upper : Bool) (e x : V) :
    quadrantColor upper e x = 0 ∨ quadrantColor upper e x = 1 ↔ 0 < vertical upper e x := by
  unfold quadrantColor
  split_ifs <;> simp_all

private theorem same_sign_mul_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 0 < a ↔ 0 < b) : 0 < a*b := by
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · exact mul_pos_of_neg_of_neg ha'
      (lt_of_le_of_ne (le_of_not_gt (fun hb' => (not_lt_of_ge ha'.le) (h.mpr hb'))) hb)
  · exact mul_pos ha' (h.mp ha')

theorem quadrantColor_dot_pos {upper : Bool} {e x y : V}
    (hx : dot e x ≠ 0 ∧ cross e x ≠ 0) (hy : dot e y ≠ 0 ∧ cross e y ≠ 0)
    (h : quadrantColor upper e x = quadrantColor upper e y) : 0 < dot x y := by
  have hd : 0 < dot e x * dot e y := same_sign_mul_pos hx.1 hy.1 (by
    rw [← quadrantColor_east_iff upper e x, ← quadrantColor_east_iff upper e y, h])
  have hv (z : V) (hz : cross e z ≠ 0) : vertical upper e z ≠ 0 := by
    cases upper <;> simpa [vertical]
  have hc : 0 < vertical upper e x * vertical upper e y :=
    same_sign_mul_pos (hv _ hx.2) (hv _ hy.2) (by
      rw [← quadrantColor_upper_iff upper e x, ← quadrantColor_upper_iff upper e y, h])
  have heq : vertical upper e x * vertical upper e y = cross e x * cross e y := by
    cases upper <;> simp [vertical]
  rw [heq] at hc
  have hpos : 0 < Plane.sq e * dot x y := (dot_coords e x y).symm ▸ add_pos hd hc
  exact pos_of_mul_pos_right hpos (Plane.sq_nonneg e)

namespace PolarConfig

variable {r : ℝ} {X : Set PolarPoint} (K : PolarConfig r X)

/-- General position only imposes axis avoidance on nonzero projections. -/
def Good (e : V) : Prop :=
  ∀ x : X, x.1.w ≠ 0 → dot e x.1.w ≠ 0 ∧ cross e x.1.w ≠ 0

theorem good_of_general [Fintype X] {e : V}
    (g : General (Finset.univ.image fun x : X => x.1.w) e) : Good (X := X) e := by
  classical
  intro x hx
  exact g x.1.w (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) hx

theorem exists_good [Fintype X] : ∃ e, Good (X := X) e := by
  classical
  obtain ⟨e, _, hg⟩ := exists_general isOpen_univ Set.univ_nonempty
    (Finset.univ.image fun x : X => x.1.w)
  exact ⟨e, good_of_general hg⟩

theorem exists_good_separating [Fintype X] {u v : V} (h : cross u v ≠ 0) :
    ∃ e, Good (X := X) e ∧ neSector e u ∧ ¬ neSector e v := by
  classical
  obtain ⟨e, hg, hu, hv⟩ := exists_general_separating
    (Finset.univ.image fun x : X => x.1.w) h
  exact ⟨e, good_of_general hg, hu, hv⟩

include K

theorem slacks_pos_of_height_zero (x : X) (hh : x.1.h = 0)
    (hxl : x.1 ≠ left) (hxr : x.1 ≠ right) : 0 < d r x.1 ∧ 0 < f r x.1 := by
  refine ⟨lt_of_le_of_ne (K.d_nonneg x) ?_, lt_of_le_of_ne (K.f_nonneg x) ?_⟩
  · exact fun he => hxl (eq_left_of_d_height_zero (K.onSphere _ x.2) he.symm hh)
  · exact fun he => hxr (eq_right_of_f_height_zero (K.onSphere _ x.2) he.symm hh)

theorem projection_ne_zero_of_height_zero (x : X) (hh : x.1.h = 0)
    (hxl : x.1 ≠ left) (hxr : x.1 ≠ right) : x.1.w ≠ 0 := by
  intro hw
  obtain ⟨hd, hf⟩ := K.slacks_pos_of_height_zero x hh hxl hxr
  have hs := K.onSphere _ x.2
  simp only [d, f, hh, mul_zero, sub_zero] at hd hf
  simp [OnSphere, normSq, hh, hw, Plane.sq] at hs
  nlinarith only [hd, hf, hs, mul_pos (show 0 < 1/2+x.1.t by linarith)
    (show 0 < 1/2-x.1.t by linarith)]

theorem same_quadrant_edge_meets_apex {upper : Bool} {e : V} (he : Good (X := X) e)
    {x y : X} (hx : x.1 ≠ left ∧ x.1 ≠ right ∧ 0 ≤ x.1.h)
    (hy : y.1 ≠ left ∧ y.1 ≠ right ∧ 0 ≤ y.1.h)
    (hc : quadrantColor upper e x.1.w = quadrantColor upper e y.1.w)
    (hxy : Edge x.1 y.1) : x.1 = apex r ∨ y.1 = apex r := by
  have hw0 : dot x.1.w y.1.w = 0 := by
    have hh := mul_nonneg (mul_nonneg K.height_factor_pos.le hx.2.2) hy.2.2
    have hd := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (K.d_nonneg x)) (K.d_nonneg y)
    have hf := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (K.f_nonneg x)) (K.f_nonneg y)
    have hg := gap (K.onSphere _ x.2) (K.onSphere _ y.2)
    rw [show distSq x.1 y.1 = 1 from hxy] at hg
    by_cases hx0 : x.1.w = 0
    · simp [hx0]
    by_cases hy0 : y.1.w = 0
    · simp [hy0]
    linarith only [hh, hd, hf, hg, quadrantColor_dot_pos (he x hx0) (he y hy0) hc]
  have ha {u v : X} (hu : u.1 ≠ left ∧ u.1 ≠ right)
      (hu0 : u.1.h = 0)
      (hw : dot u.1.w v.1.w = 0)
      (hcol : quadrantColor upper e u.1.w = quadrantColor upper e v.1.w)
      (hedge : Edge u.1 v.1) : v.1 = apex r := by
    have huv := gap (K.onSphere _ u.2) (K.onSphere _ v.2)
    rw [show distSq u.1 v.1 = 1 from hedge, hw, hu0] at huv
    obtain ⟨hd, hf⟩ := K.slacks_pos_of_height_zero u hu0 hu.1 hu.2
    have hdv := K.d_nonneg v
    have hfv := K.f_nonneg v
    have hd' : d r v.1 = 0 := by
      by_contra hn
      have hpos := mul_pos hd (lt_of_le_of_ne hdv (Ne.symm hn))
      nlinarith only [huv, hpos, mul_nonneg hf.le hfv]
    have hf' : f r v.1 = 0 := by
      by_contra hn
      have hpos := mul_pos hf (lt_of_le_of_ne hfv (Ne.symm hn))
      nlinarith only [huv, hpos, mul_nonneg hd.le hdv]
    apply eq_apex_of_d_f_zero K.r_pos hd' hf'
    by_contra hv
    exact (quadrantColor_dot_pos (he u (K.projection_ne_zero_of_height_zero u hu0 hu.1 hu.2))
      (he v hv) hcol).ne' hw
  by_cases hx0 : x.1.h = 0
  · exact Or.inr (ha ⟨hx.1, hx.2.1⟩ hx0 hw0 hc hxy)
  by_cases hy0 : y.1.h = 0
  · exact Or.inl (ha ⟨hy.1, hy.2.1⟩ hy0 (by rwa [dot_comm]) hc.symm hxy.symm)
  have hg := gap (K.onSphere _ x.2) (K.onSphere _ y.2)
  rw [show distSq x.1 y.1 = 1 from hxy, hw0] at hg
  have hh := mul_pos (mul_pos K.height_factor_pos (lt_of_le_of_ne hx.2.2 (Ne.symm hx0)))
    (lt_of_le_of_ne hy.2.2 (Ne.symm hy0))
  nlinarith only [hg, hh, mul_nonneg (K.d_nonneg x) (K.d_nonneg y),
    mul_nonneg (K.f_nonneg x) (K.f_nonneg y)]

end PolarConfig

end

end BorsukFormal.Cospherical
