module

public import BorsukFormal.ChordCoordinates
public import BorsukFormal.CutSelection
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit endpoints in the chart whose two ambient coordinates are `β` and `h` at the midpoint. -/
structure Chord (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  axes : ChordAxes E
  β : ℝ
  h : ℝ
  β_nonneg : 0 ≤ β
  h_nonneg : 0 ≤ h

namespace Chord

variable (C : Chord E)

noncomputable def midpoint : E := C.β • C.axes.e + C.h • C.axes.n
noncomputable def left : E := C.midpoint - (1 / 2 : ℝ) • C.axes.n
noncomputable def right : E := C.midpoint + (1 / 2 : ℝ) • C.axes.n
noncomputable def coord (x : E) : ChordPoint C.axes.transverse := C.axes.coord C.midpoint x

@[simp] theorem coord_left : C.coord C.left = ChordPoint.leftEndpoint :=
  C.axes.coord_midpoint_sub C.midpoint

@[simp] theorem coord_right : C.coord C.right = ChordPoint.rightEndpoint :=
  C.axes.coord_midpoint_add C.midpoint

theorem coord_distSq (x y : E) : (C.coord x).distSq (C.coord y) = dist x y ^ 2 :=
  C.axes.distSq_coord C.midpoint x y

theorem coord_normSq (x : E) : (C.coord x).normSq = ‖x - C.midpoint‖ ^ 2 :=
  C.axes.normSq_coord C.midpoint x

theorem transverse_delta (x : E) : C.axes.project (x - C.left) = (C.coord x).w := by
  have hl : C.axes.project (C.left - C.midpoint) = 0 := by
    change (C.coord C.left).w = 0
    rw [C.coord_left]
    rfl
  have h := C.axes.project_add (x - C.left) (C.left - C.midpoint)
  rw [show x - C.left + (C.left - C.midpoint) = x - C.midpoint by abel, hl, add_zero] at h
  exact h.symm

theorem normSq_eq (x : E) : ‖x‖ ^ 2 = (C.coord x).normSq + C.β ^ 2 + C.h ^ 2 -
    2 * C.β * (C.coord x).xi + 2 * C.h * (C.coord x).z := by
  let a := C.coord x
  let b : ChordPoint C.axes.transverse := ⟨-C.β, C.h, 0⟩
  have hb : C.axes.assemble b = C.midpoint := by simp [b, ChordAxes.assemble, midpoint]
  have hx : x = C.axes.assemble a + C.axes.assemble b := by
    change x = C.axes.assemble (C.axes.coord C.midpoint x) + C.axes.assemble b
    rw [hb, C.axes.assemble_coord C.midpoint x, sub_add_cancel]
  calc
    ‖x‖ ^ 2 = ‖C.axes.assemble a + C.axes.assemble b‖ ^ 2 := congrArg (fun x : E => ‖x‖ ^ 2) hx
    _ = _ := by
      rw [norm_add_sq_real, C.axes.normSq_assemble, C.axes.normSq_assemble, C.axes.assemble_inner]
      simp [b, ChordPoint.normSq]
      ring

theorem normSq_left : ‖C.left‖ ^ 2 = C.β ^ 2 + C.h ^ 2 + 1 / 4 - C.h := by
  rw [C.normSq_eq C.left, C.coord_left]
  simp [ChordPoint.normSq, ChordPoint.leftEndpoint]
  ring

theorem normSq_right : ‖C.right‖ ^ 2 = C.β ^ 2 + C.h ^ 2 + 1 / 4 + C.h := by
  rw [C.normSq_eq C.right, C.coord_right]
  simp [ChordPoint.normSq, ChordPoint.rightEndpoint]
  ring

theorem beta_bound (hp : ‖C.left‖ ^ 2 < 1 / 2) (hq : ‖C.right‖ ^ 2 < 1 / 2) :
    4 * C.β ^ 2 < 1 := by
  rw [C.normSq_left] at hp
  rw [C.normSq_right] at hq
  nlinarith only [hp, hq, sq_nonneg C.h]

/-- The cutoff inequality together with the two endpoint ball constraints gives formula (3). -/
theorem coord_inCut {x : E} (hp : dist x C.left ≤ 1) (hq : dist x C.right ≤ 1)
    (hx : ‖x‖ ^ 2 ≤ ‖C.left‖ ^ 2) : (C.coord x).InCut C.β C.h := by
  have hl := pow_le_pow_left₀ dist_nonneg hp 2
  have hr := pow_le_pow_left₀ dist_nonneg hq 2
  rw [← C.coord_distSq, C.coord_left, ChordPoint.distSq_leftEndpoint, one_pow] at hl
  rw [← C.coord_distSq, C.coord_right, ChordPoint.distSq_rightEndpoint, one_pow] at hr
  rw [C.normSq_eq x, C.normSq_left] at hx
  constructor
  · unfold ChordPoint.slack
    rcases le_total ((C.coord x).z) 0 with hz | hz
    · rw [abs_of_nonpos hz]
      linarith only [hr]
    · rw [abs_of_nonneg hz]
      linarith only [hl]
  · linarith only [hx]

theorem eq_left_of_coord_eq {x : E} (hx : C.coord x = ChordPoint.leftEndpoint) : x = C.left := by
  have h := congrArg C.axes.assemble (hx.trans C.coord_left.symm)
  change C.axes.assemble (C.axes.coord C.midpoint x) =
    C.axes.assemble (C.axes.coord C.midpoint C.left) at h
  rw [C.axes.assemble_coord C.midpoint x, C.axes.assemble_coord C.midpoint C.left] at h
  exact sub_left_injective h

theorem eq_right_of_coord_eq {x : E} (hx : C.coord x = ChordPoint.rightEndpoint) : x = C.right := by
  have h := congrArg C.axes.assemble (hx.trans C.coord_right.symm)
  change C.axes.assemble (C.axes.coord C.midpoint x) =
    C.axes.assemble (C.axes.coord C.midpoint C.right) at h
  rw [C.axes.assemble_coord C.midpoint x, C.axes.assemble_coord C.midpoint C.right] at h
  exact sub_left_injective h

/-- Choosing axes of a unit chord with its inner endpoint first. -/
theorem exists_of_unitEdge [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E)
    {p q : E} (he : UnitEdge p q) (hpq : ‖p‖ ≤ ‖q‖) :
    ∃ C : Chord E, C.left = p ∧ C.right = q := by
  let n := q - p
  let m := (1 / 2 : ℝ) • (p + q)
  have hn : ‖n‖ = 1 := by simpa only [UnitEdge, n, ← dist_eq_norm, dist_comm q p] using he
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  let h := ⟪n, m⟫
  have hh : 0 ≤ h := by
    have heq : h = (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2 := by
      simp only [h, n, m, inner_sub_left, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
      rw [real_inner_comm q p]
      ring
    rw [heq]
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hpq 2)) (by positivity)
  let a := m - h • n
  have ha : ⟪n, a⟫ = 0 := by
    simp only [a, inner_sub_right, real_inner_smul_right, hnn, mul_one, h, sub_self]
  obtain ⟨e, he₁, he₂, he₃⟩ : ∃ e : E, ‖e‖ = 1 ∧ ⟪e, n⟫ = 0 ∧ ‖a‖ • e = a := by
    by_cases hzero : a = 0
    · have hn' : n ≠ 0 := by intro hn'; simp [hn'] at hn
      let V : Submodule ℝ E := (ℝ ∙ n)ᗮ
      let : Fact (Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1) := ⟨by omega⟩
      have hV : Module.finrank ℝ V = Module.finrank ℝ E - 1 :=
        Submodule.finrank_orthogonal_span_singleton hn'
      let : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
      obtain ⟨v, hv⟩ := exists_norm_eq V (c := 1) zero_le_one
      exact ⟨v.1, hv, Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2,
        by simp [hzero]⟩
    · let e : E := (‖a‖⁻¹ : ℝ) • a
      refine ⟨e, norm_smul_inv_norm hzero, ?_, ?_⟩
      · have ha' : ⟪a, n⟫ = 0 := by rwa [real_inner_comm]
        rw [show e = (‖a‖⁻¹ : ℝ) • a from rfl, real_inner_smul_left, ha', mul_zero]
      · simp [e, smul_smul, norm_ne_zero_iff.mpr hzero]
  let C : Chord E := ⟨⟨e, n, he₁, hn, he₂⟩, ‖a‖, h, norm_nonneg _, hh⟩
  have hm : C.midpoint = m := by
    change ‖a‖ • e + h • n = m
    rw [he₃, show a = m - h • n from rfl, sub_add_cancel]
  refine ⟨C, ?_, ?_⟩
  · simp only [left, hm, C, m, n, smul_add, smul_sub]
    module
  · simp only [right, hm, C, m, n, smul_add, smul_sub]
    module

end Chord

end BorsukFormal
