module

public import BorsukFormal.UnequalChord

@[expose] public section

open Set Metric Bornology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Chord

variable (C : Chord E)

theorem right_sub_left : C.right - C.left = C.axes.n := by
  unfold right left
  module

theorem left_sub_right : C.left - C.right = -C.axes.n := by
  rw [← neg_sub, C.right_sub_left]

theorem unitEdge_endpoints : UnitEdge C.left C.right := by
  rw [UnitEdge, dist_eq_norm, C.left_sub_right, norm_neg, C.axes.n_unit]

theorem left_sub_coord (y : E) : C.left - y =
    (C.coord y).xi • C.axes.e - ((C.coord y).z + 1 / 2) • C.axes.n - (C.coord y).w.1 := by
  have hx := C.axes.assemble_coord C.midpoint y
  change (-(C.coord y).xi) • C.axes.e + (C.coord y).z • C.axes.n + (C.coord y).w.1 =
    y - C.midpoint at hx
  conv_lhs =>
    unfold left
    rw [show y = y - C.midpoint + C.midpoint by abel, ← hx]
  module

theorem beta_pos_of_not_normal {K : Set E} (hK : IsBounded K) (hd : diam K ≤ 1)
    (hq : C.right ∈ K) (hh : C.h = 0) (hn : ¬ OuterNormal K C.left C.left) : 0 < C.β := by
  by_contra! hβ
  have hb : C.β = 0 := le_antisymm hβ C.β_nonneg
  have hl : C.left = (1 / 2 : ℝ) • (C.left - C.right) := by
    rw [C.left_sub_right]
    simp [left, midpoint, hb, hh, smul_neg]
  apply hn
  intro x hx
  have hp := unitNeighbor_inner_sub_le hd hK
    (show C.right ∈ UnitNeighbors K C.left from ⟨hq, C.unitEdge_endpoints⟩) hx
  calc
    _ = ⟪(1 / 2 : ℝ) • (C.left - C.right), x - C.left⟫ :=
      congrArg (fun a : E => ⟪a, x - C.left⟫) hl
    _ = (1 / 2) * ⟪C.left - C.right, x - C.left⟫ := real_inner_smul_left _ _ _
    _ ≤ 0 := by nlinarith only [hp, sq_nonneg ‖x - C.left‖]

/-- Unit neighbors whose transverse coordinate vanishes. -/
def planarNeighbors (A : Set E) : Set E := {y ∈ UnitNeighbors A C.left | (C.coord y).w = 0}

theorem isCompact_planarNeighbors {A : Set E} (hA : IsCompact A) : IsCompact (C.planarNeighbors A) :=
  (hA.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)).inter_right
    (isClosed_eq (C.axes.continuous_w C.midpoint) continuous_const)

theorem right_mem_planarNeighbors {A : Set E} (hq : C.right ∈ A) :
    C.right ∈ C.planarNeighbors A :=
  ⟨⟨hq, C.unitEdge_endpoints⟩, by rw [C.coord_right]; rfl⟩

theorem left_not_mem_planarNeighbors (A : Set E) : C.left ∉ C.planarNeighbors A := by
  intro h
  have h' : dist C.left C.left = 1 := h.1.2
  simp at h'

theorem planar_neighbor_angle {K A : Set E} (hK : IsBounded K) (hd : diam K ≤ 1)
    (hAK : A ⊆ K) (hq : C.right ∈ K) (hh : C.h = 0) (hβ : 0 < C.β)
    (hnormal : ¬ OuterNormal K C.left C.left)
    (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h) {y : E} (hy : y ∈ C.planarNeighbors A) :
    (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2) := by
  let η := (C.coord y).xi
  let α := (C.coord y).z + 1 / 2
  have hpy : (C.coord y).distSq ChordPoint.leftEndpoint = 1 := by
    have hu : dist C.left y = 1 := hy.1.2
    rw [← C.coord_left, C.coord_distSq, dist_comm y C.left, hu, one_pow]
  have hc := hCut y hy.1.1
  rw [hh] at hc
  have hα : 1 / 2 ≤ α := (ChordPoint.left_neighbor_bounds hc hpy).1
  by_contra! hη
  change 2 * C.β * α ≤ η at hη
  have hηp : 0 < η := lt_of_lt_of_le (mul_pos (by positivity : 0 < 2 * C.β)
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hα)) hη
  let s := C.β / η
  let t := 1 / 2 - (C.β * α) / η
  have hs : 0 ≤ s := div_nonneg hβ.le hηp.le
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀ hηp).2 (by linarith only [hη]))
  have hyw : (C.coord y).w = 0 := hy.2
  have hpyd : C.left - y = η • C.axes.e - α • C.axes.n := by
    rw [C.left_sub_coord y, hyw, Submodule.coe_zero, sub_zero]
  have hcomb : C.left = s • (C.left - y) + t • (C.left - C.right) := by
    rw [hpyd, C.left_sub_right]
    have hl : C.left = C.β • C.axes.e - (1 / 2 : ℝ) • C.axes.n := by
      simp [left, midpoint, hh]
    rw [hl]
    have hsη : s * η = C.β := div_mul_cancel₀ _ hηp.ne'
    have hst : s * α + t = 1 / 2 := by dsimp [s, t]; field_simp; ring
    simp only [smul_sub, smul_smul, smul_neg, hsη]
    rw [show C.β • C.axes.e - (s * α) • C.axes.n + -(t • C.axes.n) =
      C.β • C.axes.e - ((s * α + t) • C.axes.n) by rw [add_smul]; abel, hst]
  apply hnormal
  intro x hx
  have h1 := unitNeighbor_inner_sub_le hd hK
    (show y ∈ UnitNeighbors K C.left from ⟨hAK hy.1.1, hy.1.2⟩) hx
  have h2 := unitNeighbor_inner_sub_le hd hK
    (show C.right ∈ UnitNeighbors K C.left from ⟨hq, C.unitEdge_endpoints⟩) hx
  have h1' : ⟪C.left - y, x - C.left⟫ ≤ 0 := by nlinarith only [h1, sq_nonneg ‖x - C.left‖]
  have h2' : ⟪C.left - C.right, x - C.left⟫ ≤ 0 := by nlinarith only [h2, sq_nonneg ‖x - C.left‖]
  calc
    _ = ⟪s • (C.left - y) + t • (C.left - C.right), x - C.left⟫ :=
      congrArg (fun a : E => ⟪a, x - C.left⟫) hcomb
    _ = s * ⟪C.left - y, x - C.left⟫ + t * ⟪C.left - C.right, x - C.left⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs h1') (mul_nonpos_of_nonneg_of_nonpos ht h2')

theorem planar_neighbor_coords {A : Set E} (hh : C.h = 0) (hβ : 0 < C.β)
    (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h) {y : E} (hy : y ∈ C.planarNeighbors A)
    (hangle : (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2)) (hb : 4 * C.β ^ 2 < 1) :
    0 ≤ (C.coord y).xi ∧ 1 / 2 < ((C.coord y).z + 1 / 2) ^ 2 ∧
      ((C.coord y).z + 1 / 2) ^ 2 + (C.coord y).xi ^ 2 = 1 := by
  let η := (C.coord y).xi
  let α := (C.coord y).z + 1 / 2
  have hpy : (C.coord y).distSq ChordPoint.leftEndpoint = 1 := by
    have hu : dist C.left y = 1 := hy.1.2
    rw [← C.coord_left, C.coord_distSq, dist_comm y C.left, hu, one_pow]
  have hc := hCut y hy.1.1
  rw [hh] at hc
  obtain ⟨hα₁, hα₂, hbnd⟩ := ChordPoint.left_neighbor_bounds hc hpy
  change 1 / 2 ≤ α at hα₁
  change α ≤ 1 at hα₂
  change 1 - α ≤ 2 * C.β * η at hbnd
  have heq := ChordPoint.left_neighbor_dist_eq_one hpy
  have hyw : (C.coord y).w = 0 := hy.2
  rw [hyw, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at heq
  change α ^ 2 + η ^ 2 = 1 at heq
  change η < 2 * C.β * α at hangle
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_right (by linarith only [hα₂, hbnd]) (by positivity : 0 < 2 * C.β)
  have hb' : 2 * C.β < 1 := by
    have htmp : (2 * C.β) ^ 2 < (1 : ℝ) ^ 2 := by nlinarith only [hb]
    exact (pow_lt_pow_iff_left₀ (by positivity) zero_le_one (by decide)).mp htmp
  have hlt : η < α := hangle.trans_le
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb'.le (by linarith only [hα₁] : 0 ≤ α))
  have hs := pow_lt_pow_left₀ (n := 2) hlt hη (by decide)
  change 0 ≤ η ∧ 1 / 2 < α ^ 2 ∧ α ^ 2 + η ^ 2 = 1
  exact ⟨hη, by linarith only [hs, heq], heq⟩

theorem planar_neighbors_shrink {A : Set E} (hA : IsCompact A) (hd : diam A ≤ 1)
    (hh : C.h = 0) (hβ : 0 < C.β) (hb : 4 * C.β ^ 2 < 1)
    (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h)
    (hangle : ∀ y ∈ C.planarNeighbors A, (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2)) :
    diam (C.planarNeighbors A) < 1 := by
  refine compact_diam_lt_one (C.isCompact_planarNeighbors hA) (fun _ h => h.1.1) hA.isBounded hd ?_
  intro x hx y hy he
  let a := C.coord x
  let b := C.coord y
  obtain ⟨haη, haα, haeq⟩ := C.planar_neighbor_coords hh hβ hCut hx (hangle x hx) hb
  obtain ⟨hbη, hbα, hbeq⟩ := C.planar_neighbor_coords hh hβ hCut hy (hangle y hy) hb
  change 0 ≤ a.xi at haη
  change 0 ≤ b.xi at hbη
  change 1 / 2 < (a.z + 1 / 2) ^ 2 at haα
  change 1 / 2 < (b.z + 1 / 2) ^ 2 at hbα
  change (a.z + 1 / 2) ^ 2 + a.xi ^ 2 = 1 at haeq
  change (b.z + 1 / 2) ^ 2 + b.xi ^ 2 = 1 at hbeq
  have ha₀ : 0 ≤ a.z + 1 / 2 := by linarith only [neg_abs_le a.z, ChordPoint.abs_z_le_half (hCut x hx.1.1)]
  have hb₀ : 0 ≤ b.z + 1 / 2 := by linarith only [neg_abs_le b.z, ChordPoint.abs_z_le_half (hCut y hy.1.1)]
  have hprod : 1 / 2 < (a.z + 1 / 2) * (b.z + 1 / 2) := by
    rcases le_total (a.z + 1 / 2) (b.z + 1 / 2) with h | h
    · exact haα.trans_le (by rw [pow_two]; exact mul_le_mul_of_nonneg_left h ha₀)
    · exact hbα.trans_le (by rw [pow_two]; exact mul_le_mul_of_nonneg_right h hb₀)
  have he' : a.distSq b = 1 := by
    change dist x y = 1 at he
    rw [C.coord_distSq, he, one_pow]
  have haw : a.w = 0 := hx.2
  have hbw : b.w = 0 := hy.2
  simp only [ChordPoint.distSq, haw, hbw, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at he'
  nlinarith only [he', haeq, hbeq, hprod, mul_nonneg haη hbη]

/-- Open neighborhood where the two coefficients in the nonpositive-cap estimate are positive. -/
def planarNeighborhood (β : ℝ) : Set E :=
  {y | 0 < 2 * ((C.coord y).z + 1 / 2) - 1 ∧
    0 < 2 * ((C.coord y).z + 1 / 2) - (C.coord y).xi / β}

theorem isOpen_planarNeighborhood (β : ℝ) : IsOpen (C.planarNeighborhood β) := by
  have ha : Continuous (fun y => (C.coord y).z + 1 / 2) :=
    (C.axes.continuous_z C.midpoint).add continuous_const
  have hb : Continuous (fun y => (C.coord y).xi / β) :=
    (C.axes.continuous_xi C.midpoint).div_const β
  have hc : Continuous (fun y => 2 * ((C.coord y).z + 1 / 2)) := continuous_const.mul ha
  exact (isOpen_lt continuous_const (hc.sub continuous_const)).inter
    (isOpen_lt continuous_const (hc.sub hb))

theorem planarNeighbors_subset_neighborhood {A : Set E} (hβ : 0 < C.β) (hb : 4 * C.β ^ 2 < 1)
    (hh : C.h = 0) (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h)
    (hangle : ∀ y ∈ C.planarNeighbors A, (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2)) :
    C.planarNeighbors A ⊆ C.planarNeighborhood C.β := by
  intro y hy
  let α := (C.coord y).z + 1 / 2
  let η := (C.coord y).xi
  obtain ⟨_, hα, _⟩ := C.planar_neighbor_coords hh hβ hCut hy (hangle y hy) hb
  change 1 / 2 < α ^ 2 at hα
  have hz0 : 0 ≤ α := by
    have ha := ChordPoint.abs_z_le_half (hCut y hy.1.1)
    have ha' := neg_abs_le (C.coord y).z
    dsimp only [α]
    linarith only [ha, ha']
  have hα' : 1 / 2 < α := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hz0 (by decide : (2 : ℕ) ≠ 0)).mp
    nlinarith only [hα]
  have hη : η / C.β < 2 * α := (div_lt_iff₀ hβ).mpr (by
    have hh' : η < 2 * C.β * α := hangle y hy
    nlinarith only [hh'])
  change 0 < 2 * α - 1 ∧ 0 < 2 * α - η / C.β
  exact ⟨by linarith only [hα'], sub_pos.mpr hη⟩

/-- Away from the inner endpoint, points of the nonpositive half have strict distance
slack towards any point in the planar neighborhood with compatible transverse direction. -/
theorem nonpos_planar_neighborhood_no_edge {x y : E} (hβ : 0 < C.β) (hh : C.h = 0)
    (hx : (C.coord x).InCut C.β C.h) (hxi : (C.coord x).xi ≤ 0) (hxp : x ≠ C.left)
    (hy : y ∈ C.planarNeighborhood C.β) (hpy : dist C.left y ≤ 1)
    (hw : 0 ≤ ⟪(C.coord x).w, (C.coord y).w⟫) : ¬ UnitEdge x y := by
  let a := C.coord x
  let b := C.coord y
  let ℓ := a.z + 1 / 2
  let s := -a.xi
  let α := b.z + 1 / 2
  let η := b.xi
  have hxc := hx
  rw [hh] at hxc
  have hD : (C.coord x).distSq ChordPoint.leftEndpoint = dist x C.left ^ 2 := by
    rw [← C.coord_left, C.coord_distSq]
  have hs : 0 ≤ s := neg_nonneg.mpr hxi
  have hd : dist x C.left ^ 2 ≤ ℓ - 2 * C.β * s := by
    have hcap := hxc.2
    rw [ChordPoint.distSq_leftEndpoint] at hD
    dsimp only [a, ℓ, s]
    linarith only [hcap, hD]
  have hpos : 0 < dist x C.left ^ 2 := pow_pos (dist_pos.mpr hxp) _
  have hL : 0 < ℓ - 2 * C.β * s := hpos.trans_le hd
  have hy₁ : 0 < 2 * α - 1 := hy.1
  have hy₂ : 0 < 2 * α - η / C.β := hy.2
  have hsum : 0 < (2 * α - 1) * ℓ + 2 * (C.β - η) * s := by
    have hp := mul_pos hy₁ hL
    have hq : 0 ≤ (2 * α - η / C.β) * (2 * C.β * s) := by positivity
    have he : (2 * α - 1) * (ℓ - 2 * C.β * s) +
        (2 * α - η / C.β) * (2 * C.β * s) = (2 * α - 1) * ℓ + 2 * (C.β - η) * s := by
      field_simp
      ring
    rw [← he]
    exact add_pos_of_pos_of_nonneg hp hq
  have hb : (C.coord y).distSq ChordPoint.leftEndpoint ≤ 1 := by
    rw [← C.coord_left, C.coord_distSq, dist_comm y C.left]
    exact (pow_le_pow_left₀ dist_nonneg hpy 2).trans_eq (one_pow _)
  have hm := ChordPoint.nonpos_dist_slack hxc hb hw
  change (2 * α - 1) * ℓ + 2 * (C.β - η) * s ≤ 1 - (C.coord x).distSq (C.coord y) at hm
  intro he
  change dist x y = 1 at he
  rw [C.coord_distSq, he, one_pow, sub_self] at hm
  exact hsum.not_ge hm

end Chord

end BorsukFormal
