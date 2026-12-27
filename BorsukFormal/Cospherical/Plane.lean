module

public import BorsukFormal.Cospherical.Core
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

@[expose] public section

open Set Metric

namespace BorsukFormal.Cospherical.Plane

abbrev V := ℝ × ℝ

def dot (x y : V) : ℝ := x.1 * y.1 + x.2 * y.2
def cross (x y : V) : ℝ := x.1 * y.2 - x.2 * y.1
def sq (x : V) : ℝ := dot x x
def quarter (x : V) : V := (-x.2, x.1)

theorem dot_comm (x y : V) : dot x y = dot y x := by unfold dot; ring
theorem cross_swap (x y : V) : cross x y = -cross y x := by unfold cross; ring
@[simp] theorem dot_zero_left (x : V) : dot 0 x = 0 := by simp [dot]
@[simp] theorem dot_zero_right (x : V) : dot x 0 = 0 := by simp [dot]
@[simp] theorem cross_zero_left (x : V) : cross 0 x = 0 := by simp [cross]
@[simp] theorem cross_zero_right (x : V) : cross x 0 = 0 := by simp [cross]
@[simp] theorem cross_self (x : V) : cross x x = 0 := by simp [cross, mul_comm]
@[simp] theorem dot_neg_left (x y : V) : dot (-x) y = -dot x y := by simp [dot]; ring
@[simp] theorem dot_neg_right (x y : V) : dot x (-y) = -dot x y := by simp [dot]; ring
@[simp] theorem cross_neg_left (x y : V) : cross (-x) y = -cross x y := by simp [cross]; ring
@[simp] theorem cross_neg_right (x y : V) : cross x (-y) = -cross x y := by simp [cross]; ring
@[simp] theorem dot_add_left (x y z : V) : dot (x+y) z = dot x z + dot y z := by
  simp [dot]; ring
@[simp] theorem dot_add_right (x y z : V) : dot x (y+z) = dot x y + dot x z := by
  simp [dot]; ring
@[simp] theorem dot_sub_right (x y z : V) : dot x (y-z) = dot x y - dot x z := by
  simp [dot]; ring
@[simp] theorem dot_smul_left (r : ℝ) (x y : V) : dot (r • x) y = r * dot x y := by
  simp [dot, smul_eq_mul]; ring
@[simp] theorem dot_smul_right (r : ℝ) (x y : V) : dot x (r • y) = r * dot x y := by
  rw [dot_comm x, dot_smul_left, dot_comm y]
@[simp] theorem cross_add_left (x y z : V) : cross (x+y) z = cross x z + cross y z := by
  simp [cross]; ring
@[simp] theorem cross_add_right (x y z : V) : cross x (y+z) = cross x y + cross x z := by
  simp [cross]; ring
@[simp] theorem cross_smul_left (r : ℝ) (x y : V) : cross (r • x) y = r * cross x y := by
  simp [cross, smul_eq_mul]; ring
@[simp] theorem cross_smul_right (r : ℝ) (x y : V) : cross x (r • y) = r * cross x y := by
  simp [cross, smul_eq_mul]; ring
theorem cross_sub_left (x y z : V) : cross (x-y) z = cross x z - cross y z := by
  simp [cross]; ring
theorem dot_sub_left (x y z : V) : dot (x-y) z = dot x z - dot y z := by
  simp [dot]; ring
@[simp] theorem dot_quarter_left (x y : V) : dot (quarter x) y = cross x y := by
  simp [dot, cross, quarter]; ring
@[simp] theorem cross_quarter_left (x y : V) : cross (quarter x) y = -dot x y := by
  simp [dot, cross, quarter]; ring

theorem sq_nonneg (x : V) : 0 ≤ sq x := by
  unfold sq dot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem sq_eq_zero {x : V} (h : sq x = 0) : x = 0 := by
  unfold sq dot at h
  exact Prod.ext (by nlinarith [mul_self_nonneg x.2] : x.1 = 0)
    (by nlinarith [mul_self_nonneg x.1] : x.2 = 0)

theorem sq_pos {x : V} (h : x ≠ 0) : 0 < sq x :=
  lt_of_le_of_ne (sq_nonneg x) fun he => h (sq_eq_zero he.symm)

theorem dot_coords (e x y : V) :
    sq e * dot x y = dot e x * dot e y + cross e x * cross e y := by
  unfold sq dot cross
  ring

theorem cross_coords (e x y : V) :
    sq e * cross x y = dot e x * cross e y - dot e y * cross e x := by
  unfold sq dot cross
  ring

theorem rect_identity (a b c d : V) :
    dot a c * dot b d - dot a d * dot b c = cross a b * cross c d := by
  unfold dot cross
  ring

theorem eq_of_dots {a b x y : V} (hab : cross a b ≠ 0)
    (ha : dot a x = dot a y) (hb : dot b x = dot b y) : x = y := by
  unfold dot at ha hb
  have h₁ : cross a b * (x.1 - y.1) = 0 := by
    unfold cross
    linear_combination b.2 * ha - a.2 * hb
  have h₂ : cross a b * (x.2 - y.2) = 0 := by
    unfold cross
    linear_combination a.1 * hb - b.1 * ha
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hab))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hab))

theorem positive_combination {a b u : V} (hab : 0 < cross a b)
    (hau : 0 < cross a u) (hub : 0 < cross u b) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s • a + t • b = u := by
  refine ⟨cross u b / cross a b, cross a u / cross a b,
    div_pos hub hab, div_pos hau hab, Prod.ext ?_ ?_⟩
  · change cross u b / cross a b * a.1 + cross a u / cross a b * b.1 = u.1
    field_simp [hab.ne']
    unfold cross
    ring
  · change cross u b / cross a b * a.2 + cross a u / cross a b * b.2 = u.2
    field_simp [hab.ne']
    unfold cross
    ring

def neSector (e x : V) : Prop := 0 < dot e x ∧ 0 < cross e x
def nwSector (e x : V) : Prop := dot e x < 0 ∧ 0 < cross e x
def seSector (e x : V) : Prop := 0 < dot e x ∧ cross e x < 0

theorem neSector_nonzero {e x : V} (h : neSector e x) : x ≠ 0 := by
  rintro rfl
  simpa using h.1

theorem neSector_dot_pos {e x y : V} (hx : neSector e x) (hy : neSector e y) :
    0 < dot x y := by
  have h := dot_coords e x y
  have hpos : 0 < sq e * dot x y :=
    h ▸ add_pos (mul_pos hx.1 hy.1) (mul_pos hx.2 hy.2)
  exact pos_of_mul_pos_right hpos (sq_nonneg e)

theorem side_cross {e a b u : V} (ha : seSector e a) (hb : nwSector e b)
    (hu : neSector e u) : 0 < cross a u ∧ 0 < cross u b := by
  constructor
  · have hpos : 0 < sq e * cross a u := by
      rw [cross_coords]
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg hu.1 ha.2).trans (mul_pos ha.1 hu.2))
    exact pos_of_mul_pos_right hpos (sq_nonneg e)
  · have hpos : 0 < sq e * cross u b := by
      rw [cross_coords]
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos hb.1 hu.2).trans (mul_pos hu.1 hb.2))
    exact pos_of_mul_pos_right hpos (sq_nonneg e)

theorem sides_cross_pos {e a b y : V} (ha : seSector e a) (hb : nwSector e b)
    (hy : neSector e y) (hay : 0 ≤ dot a y) (hby : 0 ≤ dot b y)
    (hstrict : 0 < dot a y ∨ 0 < dot b y) : 0 < cross a b := by
  have hsq : 0 < sq e := sq_pos (fun he => by simpa [he] using hy.1)
  have h₁ := dot_coords e a y
  have h₂ := dot_coords e b y
  have h₃ := cross_coords e a b
  have heq : sq e * dot e y * cross a b =
      (sq e * dot a y) * cross e b + (sq e * dot b y) * (-cross e a) := by
    rw [h₁, h₂, mul_right_comm (sq e), h₃]
    ring
  have hpos : 0 < sq e * dot e y * cross a b := by
    rw [heq]
    rcases hstrict with hs | hs
    · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hsq hs) hb.2)
        (mul_nonneg (mul_nonneg hsq.le hby) (neg_pos.mpr ha.2).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hsq.le hay) hb.2.le)
        (mul_pos (mul_pos hsq hs) (neg_pos.mpr ha.2))
  exact pos_of_mul_pos_right hpos (mul_nonneg hsq.le hy.1.le)

theorem opposite_of_perp_sides {e a b y : V} (ha : seSector e a) (hb : nwSector e b)
    (hy : neSector e y) (hay : dot a y = 0) (hby : dot b y = 0) :
    ∃ s : ℝ, 0 < s ∧ b = (-s) • a := by
  let s := -dot e b / dot e a
  have hs : 0 < s := div_pos (neg_pos.mpr hb.1) ha.1
  have hed : dot e b = dot e ((-s) • a) := by
    rw [dot_smul_right]
    dsimp [s]
    field_simp [ha.1.ne']
  have hyd : dot y b = dot y ((-s) • a) := by
    rw [dot_smul_right, dot_comm y a, dot_comm y b, hay, hby, mul_zero]
  refine ⟨s, hs, eq_of_dots ?_ hed hyd⟩
  exact hy.2.ne'

theorem continuous_dot_right (x : V) : Continuous (fun a : V => dot a x) := by
  unfold dot
  fun_prop

theorem continuous_cross_right (x : V) : Continuous (fun a : V => cross a x) := by
  unfold cross
  fun_prop

private theorem exists_pos_mem_open {O : Set ℝ} (ho : IsOpen O) (hz : (0 : ℝ) ∈ O) :
    ∃ t > 0, t ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨ε/2, by positivity, hball ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ ε/2)]
  linarith

private theorem open_meets_dot_ne {O : Set V} (ho : IsOpen O) (hne : O.Nonempty)
    {x : V} (hx : x ≠ 0) : ∃ a ∈ O, dot a x ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  by_cases hz : dot a x = 0
  · let line (t : ℝ) := a + t • x
    have hl : Continuous line := by unfold line; fun_prop
    obtain ⟨t, ht, htO⟩ := exists_pos_mem_open (ho.preimage hl) (by simpa [line] using ha)
    refine ⟨line t, htO, ?_⟩
    simpa [line, hz, sq] using (mul_pos ht (sq_pos hx)).ne'
  · exact ⟨a, ha, hz⟩

def General (S : Finset V) (a : V) : Prop :=
  ∀ x ∈ S, x ≠ 0 → dot a x ≠ 0 ∧ cross a x ≠ 0

theorem exists_general {O : Set V} (ho : IsOpen O) (hne : O.Nonempty) (S : Finset V) :
    ∃ a ∈ O, General S a := by
  classical
  induction S using Finset.induction_on generalizing O with
  | empty =>
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, by simp [General]⟩
  | @insert x S hx ih =>
    by_cases hzero : x = 0
    · obtain ⟨a, ha, hg⟩ := ih ho hne
      exact ⟨a, ha, by simpa [General, hzero] using hg⟩
    · let O₁ := O ∩ {a | dot a x ≠ 0}
      have ho₁ : IsOpen O₁ := ho.inter (isOpen_ne_fun (continuous_dot_right x) continuous_const)
      have hn₁ : O₁.Nonempty := open_meets_dot_ne ho hne hzero
      have hquarter : quarter x ≠ 0 := by
        intro h
        apply hzero
        exact Prod.ext (by simpa [quarter] using congrArg Prod.snd h)
          (by simpa [quarter] using congrArg Prod.fst h)
      let O₂ := O₁ ∩ {a | dot a (quarter x) ≠ 0}
      have ho₂ : IsOpen O₂ :=
        ho₁.inter (isOpen_ne_fun (continuous_dot_right (quarter x)) continuous_const)
      have hn₂ : O₂.Nonempty := open_meets_dot_ne ho₁ hn₁ hquarter
      obtain ⟨a, ha, hg⟩ := ih ho₂ hn₂
      refine ⟨a, ha.1.1, ?_⟩
      intro y hy hy0
      rcases Finset.mem_insert.mp hy with rfl | hy
      · refine ⟨ha.1.2, ?_⟩
        have h : dot a (quarter y) = -cross a y := by
          rw [dot_comm, dot_quarter_left, cross_swap]
        exact fun he => ha.2 (h.trans (by rw [he, neg_zero]))
      · exact hg y hy hy0

theorem exists_general_separating (S : Finset V) {u v : V} (h : cross u v ≠ 0) :
    ∃ a, General S a ∧ neSector a u ∧ ¬ neSector a v := by
  have hu : u ≠ 0 := by rintro rfl; exact h (cross_zero_left v)
  let O : Set V := {a | neSector a u ∧ (dot a v < 0 ∨ cross a v < 0)}
  have ho : IsOpen O :=
    ((isOpen_lt continuous_const (continuous_dot_right u)).inter
      (isOpen_lt continuous_const (continuous_cross_right u))).inter
      ((isOpen_lt (continuous_dot_right v) continuous_const).union
        (isOpen_lt (continuous_cross_right v) continuous_const))
  have hne : O.Nonempty := by
    rcases lt_or_gt_of_ne h with hneg | hpos
    · let line (t : ℝ) := u - t • quarter u
      have hc : Continuous fun t => cross (line t) v := by unfold line cross; fun_prop
      obtain ⟨t, ht, htv⟩ := exists_pos_mem_open
        (isOpen_lt hc continuous_const) (by simpa [line] using hneg)
      refine ⟨line t, ⟨?_, ?_⟩, Or.inr htv⟩
      · simpa [line, dot_sub_left, sq] using sq_pos hu
      · simpa [line, cross_sub_left, sq] using mul_pos ht (sq_pos hu)
    · let line (t : ℝ) := (-1 : ℝ) • quarter u + t • u
      have hc : Continuous fun t => dot (line t) v := by unfold line dot; fun_prop
      have hz : dot (line 0) v < 0 := by simpa [line] using neg_neg_of_pos hpos
      obtain ⟨t, ht, htv⟩ := exists_pos_mem_open (isOpen_lt hc continuous_const) hz
      refine ⟨line t, ⟨?_, ?_⟩, Or.inl htv⟩
      · simpa [line, sq] using mul_pos ht (sq_pos hu)
      · simpa [line, sq] using sq_pos hu
  obtain ⟨a, ha, hg⟩ := exists_general ho hne S
  exact ⟨a, hg, ha.1, fun hv => ha.2.elim (fun hn => (not_lt_of_ge hv.1.le) hn)
    (fun hn => (not_lt_of_ge hv.2.le) hn)⟩

end BorsukFormal.Cospherical.Plane
