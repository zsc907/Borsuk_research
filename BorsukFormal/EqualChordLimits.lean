module

public import BorsukFormal.UnequalChord
public import Mathlib.Analysis.SpecificLimits.Basic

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

end

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def unitDisplacement (p x : E) : E := (‖x - p‖⁻¹ : ℝ) • (x - p)

theorem norm_unitDisplacement {p x : E} (hx : x ≠ p) : ‖unitDisplacement p x‖ = 1 :=
  norm_smul_inv_norm (sub_ne_zero.mpr hx)

private theorem unitDisplacement_inner (p x y : E) :
    ⟪unitDisplacement p x, y - p⟫ = ‖x - p‖⁻¹ * ⟪x - p, y - p⟫ :=
  real_inner_smul_left _ _ _

private theorem norm_sub_edge_identity (p x y : E) :
    dist x y ^ 2 = ‖x - p‖ ^ 2 + dist p y ^ 2 - 2 * ⟪x - p, y - p⟫ := by
  rw [dist_eq_norm x y, show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real,
    dist_comm p y, dist_eq_norm]
  ring

theorem unitDisplacement_inner_lower {p x y : E} (hx : x ≠ p) (hpy : UnitEdge p y)
    (hxy : dist x y ≤ 1) : ‖x - p‖ ≤ 2 * ⟪unitDisplacement p x, y - p⟫ := by
  change dist p y = 1 at hpy
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hd := pow_le_pow_left₀ dist_nonneg hxy 2
  rw [norm_sub_edge_identity p, hpy, one_pow] at hd
  rw [unitDisplacement_inner, show 2 * (‖x - p‖⁻¹ * ⟪x - p, y - p⟫) =
      (2 * ⟪x - p, y - p⟫) / ‖x - p‖ by ring]
  exact (le_div_iff₀ hn).2 (by nlinarith only [hd])

theorem unitDisplacement_inner_upper {p x y : E} (hx : x ≠ p) (hpy : dist p y ≤ 1)
    (hxy : UnitEdge x y) : 2 * ⟪unitDisplacement p x, y - p⟫ ≤ ‖x - p‖ := by
  change dist x y = 1 at hxy
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hd := pow_le_pow_left₀ dist_nonneg hpy 2
  have h := norm_sub_edge_identity p x y
  rw [hxy, one_pow] at h
  rw [unitDisplacement_inner, show 2 * (‖x - p‖⁻¹ * ⟪x - p, y - p⟫) =
      (2 * ⟪x - p, y - p⟫) / ‖x - p‖ by ring]
  exact (div_le_iff₀ hn).2 (by nlinarith only [hd, h])

/-- A limiting unit displacement along one endpoint is orthogonal to the limiting unit
edge, even when the other endpoint moves along the sequence. -/
theorem unitDisplacement_limit_orthogonal {A : Set E} (hA : Bornology.IsBounded A) (hd : diam A ≤ 1)
    {p y v : E} (hp : p ∈ A) (hy : y ∈ A) {X Y : ℕ → E}
    (hX : ∀ n, X n ∈ A ∧ X n ≠ p) (hY : ∀ n, Y n ∈ A) (he : ∀ n, UnitEdge (X n) (Y n))
    (hXp : Tendsto X atTop (𝓝 p)) (hYy : Tendsto Y atTop (𝓝 y))
    (hv : Tendsto (fun n => unitDisplacement p (X n)) atTop (𝓝 v)) :
    UnitEdge p y ∧ ⟪v, y - p⟫ = 0 := by
  have hpy : UnitEdge p y := by
    have h := hXp.dist hYy
    have hconst : Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr (fun n => (he n).symm)
    exact tendsto_nhds_unique h hconst
  have hpc : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  have hN : Tendsto (fun n => ‖X n - p‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hXp.sub hpc).norm
  have hI : Tendsto (fun n => 2 * ⟪unitDisplacement p (X n), y - p⟫) atTop
      (𝓝 (2 * ⟪v, y - p⟫)) := tendsto_const_nhds.mul (hv.inner tendsto_const_nhds)
  have hI' : Tendsto (fun n => 2 * ⟪unitDisplacement p (X n), Y n - p⟫) atTop
      (𝓝 (2 * ⟪v, y - p⟫)) := tendsto_const_nhds.mul (hv.inner (hYy.sub hpc))
  have hlo := le_of_tendsto_of_tendsto' hN hI (fun n =>
    unitDisplacement_inner_lower (hX n).2 hpy ((dist_le_diam_of_mem hA (hX n).1 hy).trans hd))
  have hhi := le_of_tendsto_of_tendsto' hI' hN (fun n =>
    unitDisplacement_inner_upper (hX n).2 ((dist_le_diam_of_mem hA hp (hY n)).trans hd) (he n))
  exact ⟨hpy, by linarith only [hlo, hhi]⟩

namespace Chord

variable (C : Chord E)

theorem inner_delta_e (x : E) : ⟪C.axes.e, x - C.left⟫ = -(C.coord x).xi := by
  rw [← neg_sub, inner_neg_right, C.left_sub_coord, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, C.axes.en, (C.axes.mem_transverse.mp (C.coord x).w.2).1,
    real_inner_self_eq_norm_sq, C.axes.e_unit]
  ring

theorem inner_delta_n (x : E) : ⟪C.axes.n, x - C.left⟫ = (C.coord x).z + 1 / 2 := by
  have hne : ⟪C.axes.n, C.axes.e⟫ = 0 := by rw [real_inner_comm]; exact C.axes.en
  rw [← neg_sub, inner_neg_right, C.left_sub_coord, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, hne, (C.axes.mem_transverse.mp (C.coord x).w.2).2,
    real_inner_self_eq_norm_sq, C.axes.n_unit]
  ring

theorem inner_transverse_delta (u : C.axes.transverse) (x : E) :
    ⟪(u : E), x - C.left⟫ = ⟪u, (C.coord x).w⟫ := by
  have hue : ⟪(u : E), C.axes.e⟫ = 0 := by rw [real_inner_comm]; exact (C.axes.mem_transverse.mp u.2).1
  have hun : ⟪(u : E), C.axes.n⟫ = 0 := by rw [real_inner_comm]; exact (C.axes.mem_transverse.mp u.2).2
  rw [← neg_sub, inner_neg_right, C.left_sub_coord, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, hue, hun]
  change -( _ * 0 - _ * 0 - ⟪(u : E), ((C.coord x).w : E)⟫) = _
  simp

theorem project_unitDisplacement (x : E) :
    C.axes.project (unitDisplacement C.left x) = (‖x - C.left‖⁻¹ : ℝ) • (C.coord x).w := by
  rw [unitDisplacement, C.axes.project_smul, C.transverse_delta]

theorem nonpos_delta_bound {x : E} (hh : C.h = 0) (hx : (C.coord x).InCut C.β C.h)
    (hf : (C.coord x).xi ≤ 0) :
    0 ≤ ⟪C.axes.e, x - C.left⟫ ∧
    ‖x - C.left‖ ^ 2 ≤ ⟪C.axes.n, x - C.left⟫ - 2 * C.β * ⟪C.axes.e, x - C.left⟫ := by
  have hz := hx.2
  rw [hh] at hz
  have hdist := C.coord_distSq x C.left
  rw [C.coord_left, ChordPoint.distSq_leftEndpoint, dist_eq_norm] at hdist
  rw [C.inner_delta_e, C.inner_delta_n]
  exact ⟨neg_nonneg.mpr hf, by linarith only [hz, hdist]⟩

/-- Orthogonality to a planar unit neighbor forces both chord-plane components of the
limit displacement to vanish. -/
theorem limit_mem_transverse {v y : E} {A : Set E} (hh : C.h = 0)
    {X : ℕ → E} (hX : ∀ n, X n ≠ C.left ∧ (C.coord (X n)).xi ≤ 0 ∧
      (C.coord (X n)).InCut C.β C.h)
    (hv : Tendsto (fun n => unitDisplacement C.left (X n)) atTop (𝓝 v))
    (hy : y ∈ C.planarNeighbors A) (hα : 0 < (C.coord y).z + 1 / 2)
    (hangle : (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2))
    (hortho : ⟪v, y - C.left⟫ = 0) : v ∈ C.axes.transverse := by
  let S := ⟪C.axes.e, v⟫
  let L := ⟪C.axes.n, v⟫
  have hse : Tendsto (fun n => ⟪C.axes.e, unitDisplacement C.left (X n)⟫) atTop (𝓝 S) :=
    tendsto_const_nhds.inner hv
  have hle : Tendsto (fun n => ⟪C.axes.n, unitDisplacement C.left (X n)⟫) atTop (𝓝 L) :=
    tendsto_const_nhds.inner hv
  have hnorm (n : ℕ) : 0 < ‖X n - C.left‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hX n).1)
  have hs : 0 ≤ S := ge_of_tendsto hse (Eventually.of_forall (fun n => by
    rw [unitDisplacement, real_inner_smul_right]
    exact mul_nonneg (by positivity) (C.nonpos_delta_bound hh (hX n).2.2 (hX n).2.1).1))
  have hl : 2 * C.β * S ≤ L := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.mul hse) hle (fun n => by
      simp only [unitDisplacement, real_inner_smul_right]
      have h := (C.nonpos_delta_bound hh (hX n).2.2 (hX n).2.1).2
      have hlin : 2 * C.β * ⟪C.axes.e, X n - C.left⟫ ≤ ⟪C.axes.n, X n - C.left⟫ := by
        linarith only [h, sq_nonneg ‖X n - C.left‖]
      calc
        _ = ‖X n - C.left‖⁻¹ * (2 * C.β * ⟪C.axes.e, X n - C.left⟫) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (hnorm n).le))
  have hyw : (C.coord y).w = 0 := hy.2
  have hY : y - C.left = ((C.coord y).z + 1 / 2) • C.axes.n - (C.coord y).xi • C.axes.e := by
    rw [← neg_sub, C.left_sub_coord, hyw, Submodule.coe_zero, sub_zero, neg_sub]
  have hn' : ⟪v, C.axes.n⟫ = L := by exact real_inner_comm _ _
  have he' : ⟪v, C.axes.e⟫ = S := by exact real_inner_comm _ _
  rw [hY, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hn', he'] at hortho
  let α := (C.coord y).z + 1 / 2
  let η := (C.coord y).xi
  change α * L - η * S = 0 at hortho
  change η < 2 * C.β * α at hangle
  change 0 < α at hα
  have hfin := mul_le_mul_of_nonneg_left hl hα.le
  have hs0 : S = 0 := by
    by_contra hz
    have hpos := mul_pos (sub_pos.mpr hangle) (lt_of_le_of_ne hs (Ne.symm hz))
    nlinarith only [hpos, hfin, hortho]
  have hl0 : L = 0 := by
    rw [hs0, mul_zero, sub_zero, mul_eq_zero] at hortho
    exact hortho.resolve_left hα.ne'
  exact C.axes.mem_transverse.mpr ⟨hs0, hl0⟩

/-- Pure transverse limit directions approached from within the cut. -/
def pureLimitDirections (A : Set E) : Set C.axes.transverse :=
  {v | ∃ x : ℕ → E, (∀ n, x n ∈ A ∧ x n ≠ C.left) ∧
      Tendsto x atTop (𝓝 C.left) ∧ Tendsto (fun n => unitDisplacement C.left (x n)) atTop (𝓝 v.1)}

/-- Unit directions of nonzero transverse projections of points of a set. -/
def projectedDirections (A : Set E) : Set C.axes.transverse :=
  {w | ∃ y ∈ A, (C.coord y).w ≠ 0 ∧
    w = (‖(C.coord y).w‖⁻¹ : ℝ) • (C.coord y).w}

/-- Unit transverse directions of all unit neighbors except the planar neighbors. -/
def projectedNeighborDirections (A : Set E) : Set C.axes.transverse :=
  C.projectedDirections (UnitNeighbors A C.left)

theorem norm_projectedDirection {A : Set E} {w : C.axes.transverse}
    (hw : w ∈ C.projectedDirections A) : ‖w‖ = 1 := by
  obtain ⟨y, _, hy, rfl⟩ := hw
  exact norm_smul_inv_norm hy

theorem pureLimit_mixed_nonneg {A : Set E} (hA : IsCompact A) (hd : diam A ≤ 1) :
    ∀ u ∈ C.pureLimitDirections A, ∀ v ∈ C.projectedNeighborDirections A, 0 ≤ ⟪u, v⟫ := by
  rintro u ⟨x, hx, _, hlim⟩ v ⟨y, hy, _, rfl⟩
  have hl : Tendsto (fun n => ⟪unitDisplacement C.left (x n), y - C.left⟫) atTop
      (𝓝 ⟪(u : E), y - C.left⟫) := hlim.inner tendsto_const_nhds
  have h₀ : 0 ≤ ⟪(u : E), y - C.left⟫ := ge_of_tendsto hl (Eventually.of_forall (fun n => by
    have hp := unitDisplacement_inner_lower (hx n).2 hy.2
      ((dist_le_diam_of_mem hA.isBounded (hx n).1 hy.1).trans hd)
    linarith only [hp, norm_nonneg (x n - C.left)]))
  rw [C.inner_transverse_delta u y] at h₀
  rw [real_inner_smul_right]
  exact mul_nonneg (by positivity) h₀

end Chord

end BorsukFormal

end

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def transferRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem transferRadius_pos (n : ℕ) : 0 < transferRadius n := by unfold transferRadius; positivity

theorem tendsto_transferRadius : Tendsto transferRadius atTop (𝓝 0) := by
  unfold transferRadius
  exact tendsto_one_div_add_atTop_nhds_zero_nat

namespace Chord

variable (C : Chord E)

def lowerHalf (A : Set E) : Set E := A ∩ {x | (C.coord x).xi ≤ 0}
def upperHalf (A : Set E) : Set E := A ∩ {x | 0 ≤ (C.coord x).xi}

def transferZone (A : Set E) (r : ℝ) : Set E := A ∩ cthickening r (C.planarNeighbors A)

def transferred (A : Set E) (r : ℝ) : Set E :=
  {x ∈ C.lowerHalf A | ∃ y ∈ C.transferZone A r, UnitEdge x y}

theorem isCompact_lowerHalf {A : Set E} (hA : IsCompact A) : IsCompact (C.lowerHalf A) :=
  hA.inter_right (isClosed_le (C.axes.continuous_xi C.midpoint) continuous_const)

theorem isCompact_upperHalf {A : Set E} (hA : IsCompact A) : IsCompact (C.upperHalf A) :=
  hA.inter_right (isClosed_le continuous_const (C.axes.continuous_xi C.midpoint))

theorem isCompact_transferZone {A : Set E} (hA : IsCompact A) (r : ℝ) :
    IsCompact (C.transferZone A r) := hA.inter_right isClosed_cthickening

theorem isCompact_transferred {A : Set E} (hA : IsCompact A) (r : ℝ) :
    IsCompact (C.transferred A r) := by
  let B := (C.lowerHalf A ×ˢ C.transferZone A r) ∩ {p : E × E | UnitEdge p.1 p.2}
  have hB : IsCompact B := ((C.isCompact_lowerHalf hA).prod (C.isCompact_transferZone hA r)).inter_right
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  have he : C.transferred A r = Prod.fst '' B := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, he⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, he⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact ⟨h.1.1, y, h.1.2, h.2⟩
  rw [he]
  exact hB.image continuous_fst

set_option maxHeartbeats 800000 in
private theorem limit_mem_planarNeighbors {A : Set E} (hA : IsCompact A) {y : E}
    {Y : ℕ → E} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hY : ∀ n, Y n ∈ C.transferZone A (transferRadius (φ n))) (hlim : Tendsto Y atTop (𝓝 y)) :
    y ∈ C.planarNeighbors A := by
  let T := C.planarNeighbors A
  have hT := C.isCompact_planarNeighbors hA
  have hTne : T.Nonempty := by
    by_contra! hn
    have hy := (hY 0).2
    change Y 0 ∈ cthickening _ T at hy
    rw [hn, cthickening_empty] at hy
    exact hy.elim
  have hlevel (n : ℕ) : infDist (Y n) T ≤ transferRadius (φ n) := by
    have hn := (hY n).2
    change Y n ∈ cthickening _ T at hn
    rw [hT.cthickening_eq_biUnion_closedBall (transferRadius_pos _).le] at hn
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hn
    exact (infDist_le_dist_of_mem ht).trans hyt
  have hf : Tendsto (fun n => infDist (Y n) T) atTop (𝓝 (infDist y T)) :=
    ((continuous_infDist_pt (s := T)).tendsto y).comp hlim
  have hr : Tendsto (fun n => transferRadius (φ n)) atTop (𝓝 0) :=
    tendsto_transferRadius.comp hφ
  exact (hT.isClosed.mem_iff_infDist_zero hTne).mpr
    (le_antisymm (le_of_tendsto_of_tendsto' hf hr hlevel) infDist_nonneg)

set_option maxHeartbeats 1200000 in
/-- At sufficiently small transfer radii, moving lower-half points joined to the planar
neighborhood have no same-cone unit edge in the cut. -/
theorem eventually_transferred_no_edge [ProperSpace E] {A : Set E} (hA : IsCompact A) (hd : diam A ≤ 1)
    (hp : C.left ∈ A) (hh : C.h = 0) (hb : 0 < C.β) (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h)
    (hangle : ∀ y ∈ C.planarNeighbors A, (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2))
    (hTO : C.planarNeighbors A ⊆ C.planarNeighborhood C.β) {N : ℕ} (D : AcuteConeCover C.axes.transverse N)
    (havoid : ∀ i u, u ∈ C.pureLimitDirections A → ∀ v ∈ C.projectedNeighborDirections A,
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → ¬(u ∈ D.cone i ∧ v ∈ D.cone i)) :
    ∀ᶠ n in atTop, ∀ i x, x ∈ C.transferred A (transferRadius n) → x ≠ C.left →
      ∀ z ∈ A, (C.coord x).w ∈ D.cone i → (C.coord z).w ∈ D.cone i → ¬ UnitEdge x z := by
  classical
  rw [eventually_all]
  intro i
  by_contra! hbad
  rw [Filter.frequently_atTop] at hbad
  choose g hg X hXB hXp Z hZA hXcone hZcone hXZ using hbad
  choose Y hY hXY using fun n => (hXB n).2
  let V (n : ℕ) := unitDisplacement C.left (X n)
  have hVnorm (n) : ‖V n‖ = 1 := norm_unitDisplacement (hXp n)
  let S := C.lowerHalf A ×ˢ (A ×ˢ (A ×ˢ sphere (0 : E) 1))
  have hS : IsCompact S := (C.isCompact_lowerHalf hA).prod
    (hA.prod (hA.prod (isCompact_sphere _ _)))
  let seq (n : ℕ) := (X n, Y n, Z n, V n)
  have hseq (n : ℕ) : seq n ∈ S := ⟨(hXB n).1, (hY n).1, hZA n,
    by simpa only [mem_sphere, dist_zero_right] using hVnorm n⟩
  obtain ⟨⟨x, y, z, v⟩, hxyzv, φ, hφ, hl⟩ := hS.tendsto_subseq hseq
  have hXlim := (continuous_fst.tendsto (x, y, z, v)).comp hl
  have hYZV := (continuous_snd.tendsto (x, y, z, v)).comp hl
  have hYlim := (continuous_fst.tendsto (y, z, v)).comp hYZV
  have hZV := (continuous_snd.tendsto (y, z, v)).comp hYZV
  have hZlim := (continuous_fst.tendsto (z, v)).comp hZV
  have hVlim := (continuous_snd.tendsto (z, v)).comp hZV
  change Tendsto (X ∘ φ) atTop (𝓝 x) at hXlim
  change Tendsto (Y ∘ φ) atTop (𝓝 y) at hYlim
  change Tendsto (Z ∘ φ) atTop (𝓝 z) at hZlim
  change Tendsto (V ∘ φ) atTop (𝓝 v) at hVlim
  have hgφ : Tendsto (g ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun n => hg (φ n)) hφ.tendsto_atTop
  have hyT : y ∈ C.planarNeighbors A := C.limit_mem_planarNeighbors hA hgφ
    (fun n => hY (φ n)) hYlim
  have hxy : UnitEdge x y := by
    exact tendsto_nhds_unique (hXlim.dist hYlim)
      (tendsto_const_nhds.congr (fun n => (hXY (φ n)).symm))
  have hxp : x = C.left := by
    by_contra hx'
    have hyw : (C.coord y).w = 0 := hyT.2
    have hpy := (dist_le_diam_of_mem hA.isBounded hp hyT.1.1).trans hd
    exact C.nonpos_planar_neighborhood_no_edge hb hh (hCut x hxyzv.1.1) hxyzv.1.2 hx'
      (hTO hyT) hpy (by rw [hyw, inner_zero_right]) hxy
  subst x
  have hxA (n : ℕ) : X (φ n) ∈ A ∧ X (φ n) ≠ C.left := ⟨(hXB (φ n)).1.1, hXp (φ n)⟩
  obtain ⟨_, hvy⟩ := unitDisplacement_limit_orthogonal hA.isBounded hd hp hyT.1.1 hxA
    (fun n => (hY (φ n)).1) (fun n => hXY (φ n)) hXlim hYlim hVlim
  obtain ⟨hpz, hvz⟩ := unitDisplacement_limit_orthogonal hA.isBounded hd hp hxyzv.2.2.1 hxA
    (fun n => hZA (φ n)) (fun n => hXZ (φ n)) hXlim hZlim hVlim
  have hα : 0 < (C.coord y).z + 1 / 2 := by
    have hy' := hTO hyT
    have hyy : 0 < 2 * ((C.coord y).z + 1 / 2) - 1 := hy'.1
    linarith only [hyy]
  have hvW := C.limit_mem_transverse hh (fun n =>
    ⟨hXp (φ n), (hXB (φ n)).1.2, hCut _ (hxA n).1⟩) hVlim hyT hα (hangle y hyT) hvy
  let u : C.axes.transverse := ⟨v, hvW⟩
  have hu : u ∈ C.pureLimitDirections A := ⟨X ∘ φ, hxA, hXlim, hVlim⟩
  have hu1 : ‖u‖ = 1 := by
    change ‖v‖ = 1
    simpa only [mem_sphere, dist_zero_right] using hxyzv.2.2.2
  have huI : u ∈ D.cone i := by
    have hproj := (C.axes.continuous_project.tendsto v).comp hVlim
    have hpvu : C.axes.project v = u := C.axes.project_coe u
    rw [hpvu] at hproj
    exact (D.closed i).mem_of_tendsto hproj (Eventually.of_forall (fun n => by
      change C.axes.project (unitDisplacement C.left (X (φ n))) ∈ D.cone i
      rw [C.project_unitDisplacement]
      exact D.smul_mem i (by positivity) (hXcone (φ n))))
  by_cases hzT : z ∈ C.planarNeighbors A
  · have hzNear : ∀ᶠ n in atTop, Z (φ n) ∈ C.planarNeighborhood C.β :=
      hZlim.eventually ((C.isOpen_planarNeighborhood C.β).mem_nhds (hTO hzT))
    obtain ⟨n, hn⟩ := hzNear.exists
    have hpy : dist C.left (Z (φ n)) ≤ 1 := (dist_le_diam_of_mem hA.isBounded hp (hZA (φ n))).trans hd
    exact C.nonpos_planar_neighborhood_no_edge hb hh (hCut _ (hxA n).1) (hXB (φ n)).1.2 (hxA n).2
      hn hpy (D.acute i _ (hXcone (φ n)) _ (hZcone (φ n))) (hXZ (φ n))
  · have hzW : (C.coord z).w ≠ 0 := fun he => hzT ⟨⟨hxyzv.2.2.1, hpz⟩, he⟩
    let w := (‖(C.coord z).w‖⁻¹ : ℝ) • (C.coord z).w
    have hw : w ∈ C.projectedNeighborDirections A := ⟨z, ⟨hxyzv.2.2.1, hpz⟩, hzW, rfl⟩
    have hwI₀ : (C.coord z).w ∈ D.cone i := (D.closed i).mem_of_tendsto
      (((C.axes.continuous_w C.midpoint).tendsto z).comp hZlim)
      (Eventually.of_forall (fun n => hZcone (φ n)))
    have hwI : w ∈ D.cone i := D.smul_mem i (by positivity) hwI₀
    have hw1 : ‖w‖ = 1 := norm_smul_inv_norm hzW
    have huv : ⟪u, w⟫ = 0 := by
      have hvz' : ⟪u, (C.coord z).w⟫ = 0 := (C.inner_transverse_delta u z).symm.trans hvz
      rw [real_inner_smul_right, hvz', mul_zero]
    exact havoid i u hu w hw hu1 hw1 huv ⟨huI, hwI⟩

end Chord

end BorsukFormal

end
