module

public import BorsukFormal.EqualChordLimits
public import BorsukFormal.ReservedCone

@[expose] public section

open Set Metric Bornology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Chord

variable (C : Chord E)

/-- Candidate first endpoint of a nontrivial unit edge lying in one transverse cone. -/
def firstExceptional (A : Set E) : Set E :=
  {x ∈ A | (C.coord x).xi = 0 ∧ (C.coord x).normSq = 1 / 4}

/-- Candidate second endpoint of a nontrivial unit edge lying in one transverse cone. -/
def secondExceptional (A : Set E) : Set E :=
  {x ∈ A | (C.coord x).z = 0 ∧ (C.coord x).normSq = 3 / 4}

theorem firstSecond_mixed_nonneg {A : Set E} (hA : IsBounded A) (hd : diam A ≤ 1) :
    ∀ u ∈ C.projectedDirections (C.firstExceptional A),
      ∀ v ∈ C.projectedDirections (C.secondExceptional A), 0 ≤ ⟪u, v⟫ := by
  rintro u ⟨x, hx, hx0, rfl⟩ v ⟨y, hy, hy0, rfl⟩
  let a := C.coord x
  let b := C.coord y
  have hD : a.distSq b ≤ 1 := by
    change (C.coord x).distSq (C.coord y) ≤ 1
    rw [C.coord_distSq, ← one_pow 2]
    exact pow_le_pow_left₀ dist_nonneg ((dist_le_diam_of_mem hA hx.1 hy.1).trans hd) 2
  have hxf : a.xi = 0 := hx.2.1
  have hyf : b.z = 0 := hy.2.1
  have ha : a.normSq = 1 / 4 := hx.2.2
  have hb : b.normSq = 3 / 4 := hy.2.2
  have he : a.distSq b = a.normSq + b.normSq - 2 * ⟪a.w, b.w⟫ := by
    simp only [ChordPoint.distSq, ChordPoint.normSq, norm_sub_sq_real, hxf, hyf]
    ring
  rw [he, ha, hb] at hD
  have hw : 0 ≤ ⟪a.w, b.w⟫ := by linarith only [hD]
  change 0 ≤ ⟪(‖a.w‖⁻¹ : ℝ) • a.w, (‖b.w‖⁻¹ : ℝ) • b.w⟫
  rw [real_inner_smul_left, real_inner_smul_right]
  positivity

private theorem slack_pos_of_ne_endpoints {x : E} (hCut : (C.coord x).InCut C.β C.h)
    (hp : x ≠ C.left) (hq : x ≠ C.right) : 0 < (C.coord x).slack := by
  apply lt_of_le_of_ne (ChordPoint.slack_bounds hCut).1
  intro hz
  obtain ⟨hx, hz', hw⟩ := ChordPoint.slack_eq_zero hCut hz.symm
  rcases hz' with hl | hr
  · apply hp
    apply C.eq_left_of_coord_eq
    cases h : C.coord x
    simp only [h] at hx hl hw
    simp [ChordPoint.leftEndpoint, hx, hl, hw]
  · apply hq
    apply C.eq_right_of_coord_eq
    cases h : C.coord x
    simp only [h] at hx hr hw
    simp [ChordPoint.rightEndpoint, hx, hr, hw]

private theorem exceptional_first_transverse_ne_zero {A : Set E} {x : E}
    (hx : x ∈ C.firstExceptional A) (hu : 0 < (C.coord x).slack) : (C.coord x).w ≠ 0 := by
  let a := C.coord x
  have hxi : a.xi = 0 := hx.2.1
  have hn : a.normSq = 1 / 4 := hx.2.2
  have hz : |a.z| < 1 / 2 := by
    change 0 < 1 / 2 - |a.z| at hu
    linarith only [hu]
  have hzz := pow_lt_pow_left₀ (n := 2) hz (abs_nonneg _) (by decide)
  rw [sq_abs] at hzz
  intro hw
  change a.w = 0 at hw
  simp only [ChordPoint.normSq, hxi, hw, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero] at hn
  nlinarith only [hn, hzz]

private theorem exceptional_second_transverse_ne_zero {A : Set E} {y : E}
    (hy : y ∈ C.secondExceptional A) (hTO : C.planarNeighbors A ⊆ C.planarNeighborhood C.β) :
    (C.coord y).w ≠ 0 := by
  intro hw
  have hpy : UnitEdge C.left y := by
    unfold UnitEdge
    have hd := C.coord_distSq y C.left
    rw [C.coord_left, ChordPoint.distSq_leftEndpoint, hy.2.1, hy.2.2] at hd
    rw [dist_comm]
    have hsq : dist y C.left ^ 2 = (1 : ℝ) ^ 2 := by linarith only [hd]
    exact le_antisymm (le_of_pow_le_pow_left₀ (by decide) zero_le_one hsq.le)
      (le_of_pow_le_pow_left₀ (by decide) dist_nonneg hsq.ge)
  have ho := hTO (show y ∈ C.planarNeighbors A from ⟨⟨hy.1, hpy⟩, hw⟩)
  have ho' : 0 < 2 * ((C.coord y).z + 1 / 2) - 1 := ho.1
  linarith only [ho', hy.2.1]

/-- Excluding the first family of orthogonal transverse pairs eliminates all upper-half
unit edges within each cone except edges incident to one of the endpoints. -/
theorem upperHalf_no_edge {A : Set E} (hh : C.h = 0) (hβ : 0 < C.β) (hb : 4 * C.β ^ 2 < 1)
    (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h)
    (hTO : C.planarNeighbors A ⊆ C.planarNeighborhood C.β) {N : ℕ} (D : AcuteConeCover C.axes.transverse N)
    (havoid : ∀ i u, u ∈ C.projectedDirections (C.firstExceptional A) →
      ∀ v ∈ C.projectedDirections (C.secondExceptional A), IsFrame (u, v) →
        ¬(u ∈ D.cone i ∧ v ∈ D.cone i))
    (i : Fin N) {x y : E} (hx : x ∈ C.upperHalf A) (hy : y ∈ C.upperHalf A)
    (hxp : x ≠ C.left) (hyp : y ≠ C.left) (hxq : x ≠ C.right) (hyq : y ≠ C.right)
    (hxD : (C.coord x).w ∈ D.cone i) (hyD : (C.coord y).w ∈ D.cone i) : ¬ UnitEdge x y := by
  intro hed
  have hxs := C.slack_pos_of_ne_endpoints (hCut x hx.1) hxp hxq
  have hys := C.slack_pos_of_ne_endpoints (hCut y hy.1) hyp hyq
  have hE : (C.coord x).distSq (C.coord y) = 1 := by rw [C.coord_distSq, show dist x y = 1 from hed, one_pow]
  have hc₁ := hCut x hx.1
  have hc₂ := hCut y hy.1
  rw [hh] at hc₁ hc₂
  rcases ChordPoint.eqDist_one_types hβ hb hc₁ hc₂ hx.2 hy.2 hxs hys (D.acute i _ hxD _ hyD) hE with h | h
  · have hx' : x ∈ C.firstExceptional A := ⟨hx.1, h.1, h.2.1⟩
    have hy' : y ∈ C.secondExceptional A := ⟨hy.1, h.2.2.1, h.2.2.2.1⟩
    have hxW := C.exceptional_first_transverse_ne_zero hx' hxs
    have hyW := C.exceptional_second_transverse_ne_zero hy' hTO
    let u := (‖(C.coord x).w‖⁻¹ : ℝ) • (C.coord x).w
    let v := (‖(C.coord y).w‖⁻¹ : ℝ) • (C.coord y).w
    have hv : ⟪u, v⟫ = 0 := by simp only [u, v, real_inner_smul_left, real_inner_smul_right, h.2.2.2.2, mul_zero]
    exact havoid i u ⟨x, hx', hxW, rfl⟩ v ⟨y, hy', hyW, rfl⟩
      ⟨norm_smul_inv_norm hxW, norm_smul_inv_norm hyW, hv⟩
      ⟨D.smul_mem i (by positivity) hxD, D.smul_mem i (by positivity) hyD⟩
  · have hy' : y ∈ C.firstExceptional A := ⟨hy.1, h.1, h.2.1⟩
    have hx' : x ∈ C.secondExceptional A := ⟨hx.1, h.2.2.1, h.2.2.2.1⟩
    have hyW := C.exceptional_first_transverse_ne_zero hy' hys
    have hxW := C.exceptional_second_transverse_ne_zero hx' hTO
    let u := (‖(C.coord y).w‖⁻¹ : ℝ) • (C.coord y).w
    let v := (‖(C.coord x).w‖⁻¹ : ℝ) • (C.coord x).w
    have hv : ⟪u, v⟫ = 0 := by simp only [u, v, real_inner_smul_left, real_inner_smul_right, h.2.2.2.2, mul_zero]
    exact havoid i u ⟨y, hy', hyW, rfl⟩ v ⟨x, hx', hxW, rfl⟩
      ⟨norm_smul_inv_norm hyW, norm_smul_inv_norm hxW, hv⟩
      ⟨D.smul_mem i (by positivity) hyD, D.smul_mem i (by positivity) hxD⟩

/-- The rank condition of Lemma 1 puts all nonplanar unit-neighbor directions in a closed
hemisphere (unless that direction family is empty). -/
theorem projectedNeighbors_hemisphere [FiniteDimensional ℝ E] {K A : Set E}
    (hAK : A ⊆ K) (hq : C.right ∈ K) (hh : C.h = 0) (hβ : 0 < C.β)
    (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h)
    (hrank : Submodule.span ℝ (NeighborDirections K C.left) ≠ ⊤) :
    C.projectedNeighborDirections A = ∅ ∨ ∃ a : C.axes.transverse, a ≠ 0 ∧
      ∀ w ∈ C.projectedNeighborDirections A, 0 ≤ ⟪a, w⟫ := by
  let V := Submodule.span ℝ (NeighborDirections K C.left)
  have hV : Vᗮ ≠ ⊥ := by
    intro h
    exact hrank (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hperp (y : E) (hy : y ∈ UnitNeighbors K C.left) : ⟪a, C.left - y⟫ = 0 := by
    have hy' : C.left - y ∈ NeighborDirections K C.left := ⟨y, hy, rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hy') ha
  have hn : ⟪a, C.axes.n⟫ = 0 := by
    have h := hperp C.right ⟨hq, C.unitEdge_endpoints⟩
    rw [C.left_sub_right, inner_neg_right, neg_eq_zero] at h
    exact h
  have hη {y : E} (hy : y ∈ UnitNeighbors A C.left) : 0 ≤ (C.coord y).xi := by
    have he : (C.coord y).distSq ChordPoint.leftEndpoint = 1 := by
      rw [← C.coord_left, C.coord_distSq, dist_comm y C.left, show dist C.left y = 1 from hy.2, one_pow]
    have hc := hCut y hy.1
    rw [hh] at hc
    obtain ⟨_, hb, hbc⟩ := ChordPoint.left_neighbor_bounds hc he
    have hg : 0 ≤ (2 * C.β) * (C.coord y).xi := by linarith only [hb, hbc]
    exact nonneg_of_mul_nonneg_right hg (by positivity)
  let aW := C.axes.project a
  have haW {y : E} (hy : y ∈ UnitNeighbors A C.left) :
      ⟪aW, (C.coord y).w⟫ = (C.coord y).xi * ⟪a, C.axes.e⟫ := by
    have h := hperp y ⟨hAK hy.1, hy.2⟩
    rw [C.left_sub_coord, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hn, mul_zero, sub_zero] at h
    change ⟪C.axes.project a, (C.coord y).w⟫ = _
    rw [C.axes.inner_project_left]
    linarith only [h]
  by_cases hW0 : aW = 0
  · left
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro w ⟨y, hy, hw, _⟩
    have hae : ⟪a, C.axes.e⟫ ≠ 0 := by
      intro he
      have he' : ⟪C.axes.e, a⟫ = 0 := by rwa [real_inner_comm]
      have hn' : ⟪C.axes.n, a⟫ = 0 := by rwa [real_inner_comm]
      have h := congrArg Subtype.val hW0
      change a - ⟪C.axes.e, a⟫ • C.axes.e - ⟪C.axes.n, a⟫ • C.axes.n = 0 at h
      exact ha0 (by simpa only [he', hn', zero_smul, sub_zero] using h)
    have h := haW hy
    rw [hW0, inner_zero_left, eq_comm, mul_eq_zero] at h
    have hxi0 := h.resolve_right hae
    have he : (C.coord y).distSq ChordPoint.leftEndpoint = 1 := by
      rw [← C.coord_left, C.coord_distSq, dist_comm y C.left, show dist C.left y = 1 from hy.2, one_pow]
    have hc := hCut y hy.1
    rw [hh] at hc
    obtain ⟨_, hb, hbc⟩ := ChordPoint.left_neighbor_bounds hc he
    rw [hxi0, mul_zero] at hbc
    have hα : (C.coord y).z + 1 / 2 = 1 := by linarith only [hb, hbc]
    have hN := ChordPoint.left_neighbor_dist_eq_one he
    rw [hα, hxi0] at hN
    exact hw (norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linarith only [hN])))
  · right
    rcases le_total 0 ⟪a, C.axes.e⟫ with he | he
    · refine ⟨aW, hW0, ?_⟩
      rintro _ ⟨y, hy, hw, rfl⟩
      rw [real_inner_smul_right, haW hy]
      exact mul_nonneg (by positivity) (mul_nonneg (hη hy) he)
    · refine ⟨-aW, neg_ne_zero.mpr hW0, ?_⟩
      rintro _ ⟨y, hy, hw, rfl⟩
      rw [real_inner_smul_right, inner_neg_left, haW hy]
      exact mul_nonneg (by positivity) (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hη hy) he))

end Chord

end BorsukFormal
