module

public import BorsukFormal.NeighborTransfer

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A compact unit-diameter set on the sphere centered at the origin, in coordinates
of a distinguished unit chord. -/
structure ChordSphere (C : Chord E) (K : Set E) : Prop where
  compact : IsCompact K
  diameter : diam K ≤ 1
  midpoint_height : C.h = 0
  beta_pos : 0 < C.β
  beta_bound : 4 * C.β^2 < 1
  left_mem : C.left ∈ K
  right_mem : C.right ∈ K
  norm_sq : ∀ x ∈ K, ‖x‖^2 = C.β^2 + 1/4

theorem exists_chordSphere [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    (hK : IsCompact K) (hdiam : diam K ≤ 1) {s : ℝ} (hl : 1/4 < s) (hu : s < 1/2)
    (hs : ∀ x ∈ K, ‖x‖^2 = s) {p q : E} (hp : p ∈ K) (hq : q ∈ K) (he : UnitEdge p q) :
    ∃ C : Chord E, C.left = p ∧ C.right = q ∧ ChordSphere C K := by
  have hpq : ‖p‖ ≤ ‖q‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    rw [hs p hp, hs q hq]
  obtain ⟨C, hCp, hCq⟩ := Chord.exists_of_unitEdge hdim he hpq
  have hpl := C.normSq_left
  have hql := C.normSq_right
  rw [hCp, hs p hp] at hpl
  rw [hCq, hs q hq] at hql
  have hh : C.h = 0 := by linarith only [hpl,hql]
  rw [hh] at hpl
  have hs' : s = C.β^2 + 1/4 := by linarith only [hpl]
  have hβ : 0 < C.β := by
    by_contra! h
    rw [le_antisymm h C.β_nonneg] at hs'
    norm_num at hs'
    linarith only [hl,hs']
  have hβ' : 4*C.β^2 < 1 := by linarith only [hs', hu]
  exact ⟨C, hCp, hCq, ⟨hK, hdiam, hh, hβ, hβ', hCp.symm ▸ hp, hCq.symm ▸ hq,
    fun x hx => (hs x hx).trans hs'⟩⟩

namespace ChordSphere

variable {C : Chord E} {K : Set E} (S : ChordSphere C K)


def equator (C : Chord E) (K : Set E) : Set E := K ∩ {x | (C.coord x).xi = 0}

def axisNeighbors (C : Chord E) (K : Set E) : Set E :=
  C.planarNeighbors K \ {C.right}

noncomputable def rightSlack (C : Chord E) (x : E) : ℝ :=
  (1/2 + (C.coord x).z - 2*C.β*(C.coord x).xi)/2

noncomputable def leftSlack (C : Chord E) (x : E) : ℝ :=
  (1/2 - (C.coord x).z - 2*C.β*(C.coord x).xi)/2

include S

theorem dist_le {x y : E} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 :=
  (dist_le_diam_of_mem S.compact.isBounded hx hy).trans S.diameter

theorem sphere_formula {x : E} (hx : x ∈ K) :
    (C.coord x).normSq = 1/4 + 2 * C.β * (C.coord x).xi := by
  have h := C.normSq_eq x
  rw [S.norm_sq x hx, S.midpoint_height] at h
  linarith

theorem cut {x : E} (hx : x ∈ K) : (C.coord x).InCut C.β C.h := by
  apply C.coord_inCut (S.dist_le hx S.left_mem) (S.dist_le hx S.right_mem)
  rw [S.norm_sq x hx, C.normSq_left, S.midpoint_height]
  norm_num

theorem rightSlack_eq {x : E} (hx : x ∈ K) :
    rightSlack C x = (1 - dist x C.right ^ 2) / 2 := by
  rw [← C.coord_distSq, C.coord_right, ChordPoint.distSq_rightEndpoint, S.sphere_formula hx]
  unfold rightSlack
  ring

theorem leftSlack_eq {x : E} (hx : x ∈ K) :
    leftSlack C x = (1 - dist x C.left ^ 2) / 2 := by
  rw [← C.coord_distSq, C.coord_left, ChordPoint.distSq_leftEndpoint, S.sphere_formula hx]
  unfold leftSlack
  ring

theorem rightSlack_nonneg {x : E} (hx : x ∈ K) : 0 ≤ rightSlack C x := by
  rw [S.rightSlack_eq hx]
  linarith [pow_le_pow_left₀ dist_nonneg (S.dist_le hx S.right_mem) 2]

theorem leftSlack_nonneg {x : E} (hx : x ∈ K) : 0 ≤ leftSlack C x := by
  rw [S.leftSlack_eq hx]
  linarith [pow_le_pow_left₀ dist_nonneg (S.dist_le hx S.left_mem) 2]

theorem rightSlack_zero {x : E} (hx : x ∈ K) : rightSlack C x = 0 ↔ UnitEdge x C.right := by
  rw [S.rightSlack_eq hx, UnitEdge]
  constructor <;> intro h <;> nlinarith [dist_nonneg (x := x) (y := C.right)]

theorem leftSlack_zero {x : E} (hx : x ∈ K) : leftSlack C x = 0 ↔ UnitEdge x C.left := by
  rw [S.leftSlack_eq hx, UnitEdge]
  constructor <;> intro h <;> nlinarith [dist_nonneg (x := x) (y := C.left)]

theorem gap {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    (1 - dist x y ^ 2) / 2 = ⟪(C.coord x).w, (C.coord y).w⟫ +
      (1 - 4*C.β^2) * (C.coord x).xi * (C.coord y).xi +
      2 * rightSlack C x * rightSlack C y + 2 * leftSlack C x * leftSlack C y := by
  have hxy : (C.coord x).distSq (C.coord y) =
      (C.coord x).normSq + (C.coord y).normSq -
      2*((C.coord x).xi * (C.coord y).xi + (C.coord x).z * (C.coord y).z + ⟪(C.coord x).w, (C.coord y).w⟫) := by
    simp only [ChordPoint.distSq, ChordPoint.normSq, norm_sub_sq_real]
    ring
  rw [C.coord_distSq, S.sphere_formula hx, S.sphere_formula hy] at hxy
  rw [hxy]
  unfold rightSlack leftSlack
  ring

omit S in
theorem coord_injective : Function.Injective C.coord := by
  intro x y h
  apply sub_left_injective (b := C.midpoint)
  simpa only [Chord.coord, ChordAxes.assemble_coord] using congrArg C.axes.assemble h

omit S in
theorem left_ne_right : C.left ≠ C.right := by
  intro h
  have he := C.unitEdge_endpoints
  rw [h, UnitEdge, dist_self] at he
  norm_num at he

omit S [InnerProductSpace ℝ E] in
theorem unitEdge_symm {x y : E} (h : UnitEdge x y) : UnitEdge y x := by
  simpa only [UnitEdge, dist_comm] using h

theorem left_equator : C.left ∈ equator C K :=
  ⟨S.left_mem, by simp [ChordPoint.leftEndpoint]⟩

theorem right_equator : C.right ∈ equator C K :=
  ⟨S.right_mem, by simp [ChordPoint.rightEndpoint]⟩

theorem compact_equator : IsCompact (equator C K) :=
  S.compact.inter_right (isClosed_eq (C.axes.continuous_xi C.midpoint) continuous_const)

theorem eq_endpoint_of_equator_proj_zero {x : E} (hx : x ∈ equator C K)
    (hw : (C.coord x).w = 0) : x = C.left ∨ x = C.right := by
  have h := S.sphere_formula hx.1
  have he : (C.coord x).xi = 0 := hx.2
  simp only [ChordPoint.normSq, he, hw, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add, add_zero, mul_zero] at h
  have hz : (C.coord x).z = -(1/2) ∨ (C.coord x).z = 1/2 := by
    have hmul : ((C.coord x).z - 1/2) * ((C.coord x).z + 1/2) = 0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hmul with h₁ | h₂
    · exact Or.inr (by linarith only [h₁])
    · exact Or.inl (by linarith only [h₂])
  rcases hz with hz | hz
  · exact Or.inl (C.eq_left_of_coord_eq (by cases hcoord : C.coord x; simp_all [ChordPoint.leftEndpoint]))
  · exact Or.inr (C.eq_right_of_coord_eq (by cases hcoord : C.coord x; simp_all [ChordPoint.rightEndpoint]))

theorem lower_edge {x y : E} (hx : x ∈ C.lowerHalf K) (hy : y ∈ C.lowerHalf K)
    (he : UnitEdge x y) : x ∈ equator C K ∧ y ∈ equator C K ∧
      x - C.midpoint = -(y - C.midpoint) := by
  let u := x - C.midpoint
  let v := y - C.midpoint
  have hu : ‖u‖^2 ≤ 1/4 := by
    rw [← C.coord_normSq x, S.sphere_formula hx.1]
    linarith only [mul_nonpos_of_nonneg_of_nonpos S.beta_pos.le (show (C.coord x).xi ≤ 0 from hx.2)]
  have hv : ‖v‖^2 ≤ 1/4 := by
    rw [← C.coord_normSq y, S.sphere_formula hy.1]
    linarith only [mul_nonpos_of_nonneg_of_nonpos S.beta_pos.le (show (C.coord y).xi ≤ 0 from hy.2)]
  have hd : ‖u - v‖ = 1 := by
    rw [show u - v = x - y by dsimp [u, v]; abel, ← dist_eq_norm]
    exact he
  have hsum : ‖u + v‖^2 + 1 = 2 * (‖u‖^2 + ‖v‖^2) := by
    have h := norm_sub_sq_real u v
    rw [hd] at h
    rw [norm_add_sq_real]
    nlinarith only [h]
  have hu' : ‖u‖^2 = 1/4 := by nlinarith only [hsum, hu, hv, sq_nonneg ‖u + v‖]
  have hv' : ‖v‖^2 = 1/4 := by nlinarith only [hsum, hu, hv, sq_nonneg ‖u + v‖]
  have hz : u + v = 0 := by
    have hsq : ‖u + v‖^2 = 0 := by linarith only [hsum, hu', hv']
    exact norm_eq_zero.mp (by simpa using hsq)
  have hhx := (C.coord_normSq x).trans hu'
  have hhy := (C.coord_normSq y).trans hv'
  rw [S.sphere_formula hx.1] at hhx
  rw [S.sphere_formula hy.1] at hhy
  have hzero {a : ℝ} (h : 1/4 + 2*C.β*a = 1/4) : a = 0 := by
    have hm : (2*C.β)*a = 0 := by linarith only [h]
    exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) S.beta_pos.ne')
  exact ⟨⟨hx.1, hzero hhx⟩, ⟨hy.1, hzero hhy⟩, eq_neg_of_add_eq_zero_left hz⟩

omit S in
theorem opposite_projections {x y : E} (h : x - C.midpoint = -(y - C.midpoint)) :
    (C.coord x).w = -(C.coord y).w := by
  change C.axes.project (x - C.midpoint) = -C.axes.project (y - C.midpoint)
  rw [h, ← neg_one_smul ℝ (y - C.midpoint), C.axes.project_smul, neg_one_smul]

theorem lower_right_edge {x : E} (hx : x ∈ C.lowerHalf K) (he : UnitEdge x C.right) :
    x = C.left := by
  obtain ⟨_, _, h⟩ := S.lower_edge hx ⟨S.right_mem, by simp [ChordPoint.rightEndpoint]⟩ he
  have h' : C.left - C.midpoint = -(C.right - C.midpoint) := by
    unfold Chord.left Chord.right
    abel
  exact sub_left_injective (h.trans h'.symm)

theorem equator_slacks {x : E} (hx : x ∈ equator C K) (hp : x ≠ C.left) (hq : x ≠ C.right) :
    0 < rightSlack C x ∧ 0 < leftSlack C x := by
  have hx' : x ∈ C.lowerHalf K := ⟨hx.1, le_of_eq hx.2⟩
  constructor
  · refine lt_of_le_of_ne (S.rightSlack_nonneg hx.1) ?_
    exact fun h => hp (S.lower_right_edge hx' ((S.rightSlack_zero hx.1).1 h.symm))
  · refine lt_of_le_of_ne (S.leftSlack_nonneg hx.1) ?_
    intro h
    obtain ⟨_, _, ha⟩ := S.lower_edge hx' ⟨S.left_mem, le_of_eq S.left_equator.2⟩
      ((S.leftSlack_zero hx.1).1 h.symm)
    apply hq
    have ha' : C.right - C.midpoint = -(C.left - C.midpoint) := by
      unfold Chord.left Chord.right
      abel
    exact sub_left_injective (ha.trans ha'.symm)

def commonNeighbors (C : Chord E) (K : Set E) : Set E :=
  {x ∈ K | UnitEdge C.left x ∧ UnitEdge x C.right}

theorem axis_neighbor_height {x : E} (hx : x ∈ axisNeighbors C K) : 0 < (C.coord x).xi := by
  by_contra! h
  obtain ⟨_, _, ha⟩ := S.lower_edge ⟨hx.1.1.1, h⟩
    ⟨S.left_mem, le_of_eq S.left_equator.2⟩ (unitEdge_symm hx.1.1.2)
  have ha' : C.right - C.midpoint = -(C.left - C.midpoint) := by
    unfold Chord.left Chord.right
    abel
  exact hx.2 (sub_left_injective (ha.trans ha'.symm))

theorem axis_neighbor_coords {x : E} (hx : x ∈ axisNeighbors C K) :
    (C.coord x).z = 1/2 - 2*C.β*(C.coord x).xi ∧
    (C.coord x).xi * (1 + 4*C.β^2) = 4*C.β := by
  have hf := (S.leftSlack_zero hx.1.1.1).2 (unitEdge_symm hx.1.1.2)
  have hz : (C.coord x).z = 1/2 - 2*C.β*(C.coord x).xi := by
    unfold leftSlack at hf
    linarith only [hf]
  have hn := S.sphere_formula hx.1.1.1
  have hw : (C.coord x).w = 0 := hx.1.2
  rw [ChordPoint.normSq, hz, hw, norm_zero] at hn
  refine ⟨hz, ?_⟩
  have hprod : (C.coord x).xi * ((C.coord x).xi * (1 + 4*C.β^2) - 4*C.β) = 0 := by
    nlinarith only [hn]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (S.axis_neighbor_height hx).ne')

theorem axisNeighbors_subsingleton : (axisNeighbors C K).Subsingleton := by
  intro x hx y hy
  obtain ⟨hxz, hxx⟩ := S.axis_neighbor_coords hx
  obtain ⟨hyz, hyy⟩ := S.axis_neighbor_coords hy
  have hc : (1 + 4*C.β^2) ≠ 0 := by positivity
  have hh := mul_right_cancel₀ hc (hxx.trans hyy.symm)
  have hz : (C.coord x).z = (C.coord y).z := by rw [hxz, hyz, hh]
  have hw : (C.coord x).w = (C.coord y).w := hx.1.2.trans hy.1.2.symm
  apply coord_injective (C := C)
  generalize C.coord x = a at hh hz hw ⊢
  generalize C.coord y = b at hh hz hw ⊢
  cases a
  cases b
  exact ChordPoint.mk.injEq .. |>.mpr ⟨hh, hz, hw⟩

theorem common_nonneg {x y : E} (hx : x ∈ equator C K) (hy : y ∈ commonNeighbors C K) :
    0 ≤ ⟪(C.coord x).w, (C.coord y).w⟫ := by
  have hgap := S.gap hx.1 hy.1
  rw [show (C.coord x).xi = 0 from hx.2, (S.rightSlack_zero hy.1).2 hy.2.2,
    (S.leftSlack_zero hy.1).2 (unitEdge_symm hy.2.1)] at hgap
  have hdist := pow_le_pow_left₀ dist_nonneg (S.dist_le hx.1 hy.1) 2
  linarith only [hgap, hdist]

theorem upper_edge {x y : E} (hx : x ∈ C.upperHalf K) (hy : y ∈ C.upperHalf K)
    (hxp : x ≠ C.left) (hxq : x ≠ C.right) (hyp : y ≠ C.left) (hyq : y ≠ C.right)
    (hw : 0 ≤ ⟪(C.coord x).w, (C.coord y).w⟫) (he : UnitEdge x y) :
    (x ∈ equator C K ∧ y ∈ commonNeighbors C K ∧ ⟪(C.coord x).w, (C.coord y).w⟫ = 0) ∨
    (y ∈ equator C K ∧ x ∈ commonNeighbors C K ∧ ⟪(C.coord y).w, (C.coord x).w⟫ = 0) := by
  have aux {a b : E} (ha : a ∈ equator C K) (hb : b ∈ C.upperHalf K)
      (hap : a ≠ C.left) (haq : a ≠ C.right)
      (hw : 0 ≤ ⟪(C.coord a).w, (C.coord b).w⟫) (he : UnitEdge a b) :
      b ∈ commonNeighbors C K ∧ ⟪(C.coord a).w, (C.coord b).w⟫ = 0 := by
    have h := S.gap ha.1 hb.1
    rw [show dist a b = 1 from he, show (C.coord a).xi = 0 from ha.2] at h
    obtain ⟨haR, haL⟩ := S.equator_slacks ha hap haq
    have hbR := S.rightSlack_nonneg hb.1
    have hbL := S.leftSlack_nonneg hb.1
    have hbR' : rightSlack C b = 0 := by
      by_contra hn
      nlinarith only [h, hw, mul_nonneg haL.le hbL, mul_pos haR (lt_of_le_of_ne hbR (Ne.symm hn))]
    have hbL' : leftSlack C b = 0 := by
      by_contra hn
      nlinarith only [h, hw, mul_nonneg haR.le hbR, mul_pos haL (lt_of_le_of_ne hbL (Ne.symm hn))]
    exact ⟨⟨hb.1, unitEdge_symm ((S.leftSlack_zero hb.1).1 hbL'),
      (S.rightSlack_zero hb.1).1 hbR'⟩, by simpa [hbR', hbL'] using h.symm⟩
  have hgap := S.gap hx.1 hy.1
  rw [show dist x y = 1 from he] at hgap
  have hz : (C.coord x).xi = 0 ∨ (C.coord y).xi = 0 := by
    by_contra! hn
    have hx' : 0 < (C.coord x).xi := lt_of_le_of_ne hx.2 hn.1.symm
    have hy' : 0 < (C.coord y).xi := lt_of_le_of_ne hy.2 hn.2.symm
    nlinarith only [hgap, hw, mul_pos (mul_pos (sub_pos.mpr S.beta_bound) hx') hy',
      mul_nonneg (S.rightSlack_nonneg hx.1) (S.rightSlack_nonneg hy.1),
      mul_nonneg (S.leftSlack_nonneg hx.1) (S.leftSlack_nonneg hy.1)]
  rcases hz with hz | hz
  · exact Or.inl ⟨⟨hx.1, hz⟩, aux ⟨hx.1, hz⟩ hy hxp hxq hw he⟩
  · exact Or.inr ⟨⟨hy.1, hz⟩, aux ⟨hy.1, hz⟩ hx hyp hyq
      (by rwa [real_inner_comm]) (unitEdge_symm he)⟩

theorem axis_edge_upper {t z : E} (ht : t ∈ axisNeighbors C K) (hz : z ∈ C.upperHalf K)
    (he : UnitEdge t z) : z ∈ equator C K := by
  have h := S.gap ht.1.1.1 hz.1
  rw [show dist t z = 1 from he, show (C.coord t).w = 0 from ht.1.2, inner_zero_left] at h
  refine ⟨hz.1, ?_⟩
  change (C.coord z).xi = 0
  by_contra hn
  have hp := mul_pos (mul_pos (sub_pos.mpr S.beta_bound) (S.axis_neighbor_height ht))
    (lt_of_le_of_ne hz.2 (Ne.symm hn))
  nlinarith only [h, hp, mul_nonneg (S.rightSlack_nonneg ht.1.1.1) (S.rightSlack_nonneg hz.1),
    mul_nonneg (S.leftSlack_nonneg ht.1.1.1) (S.leftSlack_nonneg hz.1)]

theorem nonnegative_of_axis_common {t : E} (ht : t ∈ axisNeighbors C K)
    (hq : UnitEdge t C.right) : K ⊆ C.upperHalf K := by
  intro x hx
  refine ⟨hx, ?_⟩
  have h := S.gap ht.1.1.1 hx
  rw [show (C.coord t).w = 0 from ht.1.2, inner_zero_left,
    (S.rightSlack_zero ht.1.1.1).2 hq,
    (S.leftSlack_zero ht.1.1.1).2 (unitEdge_symm ht.1.1.2)] at h
  have hdist := pow_le_pow_left₀ dist_nonneg (S.dist_le ht.1.1.1 hx) 2
  have hp := mul_pos (sub_pos.mpr S.beta_bound) (S.axis_neighbor_height ht)
  exact nonneg_of_mul_nonneg_right (by linarith only [h, hdist]) hp

theorem axis_edge_right {t z : E} (ht : t ∈ axisNeighbors C K) (hz : z ∈ C.upperHalf K)
    (hp : z ≠ C.left) (he : UnitEdge t z) : UnitEdge t C.right := by
  by_cases hq : z = C.right
  · exact hq ▸ he
  have h := S.gap ht.1.1.1 hz.1
  have hz' := S.axis_edge_upper ht hz he
  rw [show dist t z = 1 from he, show (C.coord t).w = 0 from ht.1.2, inner_zero_left,
    show (C.coord z).xi = 0 from hz'.2,
    (S.leftSlack_zero ht.1.1.1).2 (unitEdge_symm ht.1.1.2)] at h
  apply (S.rightSlack_zero ht.1.1.1).1
  have hp' := (S.equator_slacks hz' hp hq).1
  have hmul : rightSlack C t * rightSlack C z = 0 := by linarith only [h]
  exact (mul_eq_zero.mp hmul).resolve_right hp'.ne'

end ChordSphere
end BorsukFormal.Cospherical

