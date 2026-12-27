module

public import BorsukFormal.Cospherical.NeighborBalance
public import BorsukFormal.Brouwer
public import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

/-- Here the unit-edge threshold for inner products is minus the squared
radius times the parameter. -/
structure MiddleSphere (K : Set (Space 4)) (s c : ℝ) : Prop where
  compact : IsCompact K
  diam_le : diam K ≤ 1
  normSq : ∀ x ∈ K, ‖x‖^2 = s
  radius_pos : 0 < s
  parameter_pos : 0 < c
  parameter_le : c ≤ 2/3
  parameter_eq : s-1/2 = -c*s

def OppositeNeighbors (K : Set (Space 4)) (c : ℝ) (p : Space 4) : Prop :=
  ∃ a b, a ≠ b ∧ unitNeighbors K p = {a,b} ∧ a+b = (-2*c) • p

namespace MiddleSphere

variable {K : Set (Space 4)} {s c : ℝ} (S : MiddleSphere K s c)

include S

theorem inner_bound {x y : Space 4} (hx : x ∈ K) (hy : y ∈ K) : -c*s ≤ ⟪x,y⟫ := by
  have h := pow_le_pow_left₀ dist_nonneg
    ((dist_le_diam_of_mem S.compact.isBounded hx hy).trans S.diam_le) 2
  rw [dist_eq_norm, norm_sub_sq_real, S.normSq _ hx, S.normSq _ hy, one_pow] at h
  linarith only [h, S.parameter_eq]

theorem unitEdge_iff_inner {x y : Space 4} (hx : x ∈ K) (hy : y ∈ K) :
    UnitEdge x y ↔ ⟪x,y⟫ = -c*s := by
  constructor
  · intro he
    have h : dist x y^2 = 1 := by rw [show dist x y = 1 from he, one_pow]
    rw [dist_eq_norm, norm_sub_sq_real, S.normSq _ hx, S.normSq _ hy] at h
    linarith only [h, S.parameter_eq]
  · intro hi
    change dist x y = 1
    apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
    rw [dist_eq_norm, norm_sub_sq_real, S.normSq _ hx, S.normSq _ hy, hi]
    linarith only [S.parameter_eq]

theorem nonisolated_mem {p : Space 4} (hp : p ∈ derivedSet K) : p ∈ K :=
  (isClosed_iff_derivedSet_subset K).mp S.compact.isClosed hp

omit S in
theorem unitNeighbors_swap {p q : Space 4} (hq : q ∈ unitNeighbors K p) (hp : p ∈ K) :
    p ∈ unitNeighbors K q :=
  ⟨hp, by simpa only [UnitEdge, dist_comm] using hq.2⟩

theorem norm_center_ne {p a : Space 4} (hp : p ∈ K) (ha : a ∈ K) :
    (-c) • p ≠ a := by
  intro h
  have hh := congrArg (fun x : Space 4 => ‖x‖^2) h
  simp only [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs,
    S.normSq _ hp, S.normSq _ ha] at hh
  have hc : c^2 < 1 := by
    nlinarith only [S.parameter_pos, S.parameter_le,
      mul_nonneg (sub_nonneg.mpr S.parameter_le) S.parameter_pos.le]
  have hh' := mul_lt_mul_of_pos_right hc S.radius_pos
  linarith only [hh,hh']

omit S in
theorem other_of_opposite {p b : Space 4} (h : OppositeNeighbors K c p)
    (hb : b ∈ unitNeighbors K p) :
    ∃ a, a ≠ b ∧ unitNeighbors K p = {a,b} ∧ a+b = (-2*c) • p := by
  obtain ⟨x,y,hxy,hN,hsum⟩ := h
  rw [hN, mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with rfl | rfl
  · exact ⟨y,hxy.symm,hN.trans (pair_comm _ _), (add_comm _ _).trans hsum⟩
  · exact ⟨x,hxy,hN,hsum⟩

theorem opposite_of_pair_balanced {p a b : Space 4} (hp : p ∈ K) (hne : a ≠ b)
    (hN : unitNeighbors K p = {a,b}) (hbal : balancedAt K c p) :
    OppositeNeighbors K c p := by
  have ha : a ∈ unitNeighbors K p := hN ▸ mem_insert _ _
  have hb : b ∈ unitNeighbors K p := hN ▸ mem_insert_of_mem _ (mem_singleton _)
  have hpa := (S.unitEdge_iff_inner hp ha.1).mp ha.2
  have hpb := (S.unitEdge_iff_inner hp hb.1).mp hb.2
  change (-c) • p ∈ convexHull ℝ (unitNeighbors K p) at hbal
  rw [hN, convexHull_pair, segment_eq_image] at hbal
  obtain ⟨t, _, ht⟩ := hbal
  have he := congrArg (fun x : Space 4 => ⟪x,a-b⟫) ht
  simp only [real_inner_smul_left, inner_add_left, inner_sub_right,
    real_inner_self_eq_norm_sq, S.normSq _ ha.1, S.normSq _ hb.1,
    real_inner_comm b a, hpa, hpb, sub_self] at he
  rw [real_inner_comm a b] at he
  have hne' : s-⟪a,b⟫ ≠ 0 := by
    have hd := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
    rw [norm_sub_sq_real, S.normSq _ ha.1, S.normSq _ hb.1] at hd
    linarith only [hd]
  have ht' : (1-2*t)*(s-⟪a,b⟫) = 0 := by nlinarith only [he]
  have ht'' : t = 1/2 := by
    have := (mul_eq_zero.mp ht').resolve_right hne'
    linarith only [this]
  refine ⟨a,b,hne,hN,?_⟩
  subst t
  have h := congrArg (fun x : Space 4 => (2 : ℝ) • x) ht
  simpa only [show (1:ℝ)-1/2 = 1/2 by norm_num, smul_add, smul_smul,
    show (2:ℝ)*(1/2) = 1 by norm_num, one_smul,
    show (2:ℝ)*(-c) = -2*c by ring] using h

theorem eq_of_two_common_neighbors {p x a b : Space 4} (hp : p ∈ K) (hx : x ∈ K)
    (ha : a ∈ unitNeighbors K x) (hb : b ∈ unitNeighbors K x)
    (h : a+b = (-2*c) • p) : x = p := by
  have hxa := (S.unitEdge_iff_inner hx ha.1).mp ha.2
  have hxb := (S.unitEdge_iff_inner hx hb.1).mp hb.2
  have he := congrArg (fun y : Space 4 => ⟪x,y⟫) h
  simp only [inner_add_right, real_inner_smul_right, hxa, hxb] at he
  have he' : c*(⟪x,p⟫-s) = 0 := by nlinarith only [he]
  have hpx := (mul_eq_zero.mp he').resolve_left S.parameter_pos.ne'
  have hnorm : ‖x-p‖^2 = 0 := by
    rw [norm_sub_sq_real, S.normSq _ hx, S.normSq _ hp, sub_eq_zero.mp hpx]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp
    ((sq_eq_sq₀ (norm_nonneg _) (le_refl (0:ℝ))).mp (by simpa using hnorm)))

theorem eventually_meet_opposite_neighbors {p a b : Space 4} (hp : p ∈ K)
    (hN : unitNeighbors K p = {a,b}) {U : Set (Space 4)} (hU : IsOpen U) (ha : a ∈ U) :
    ∀ᶠ x in 𝓝 p, x ∈ K → balancedAt K c x → (unitNeighbors K x ∩ U).Nonempty := by
  apply eventually_unitNeighbors_meet S.compact c hU
  intro h
  have hsub : unitNeighbors (K \ U) p ⊆ {b} := by
    intro z hz
    have hz' : z ∈ unitNeighbors K p := ⟨hz.1.1,hz.2⟩
    rw [hN, mem_insert_iff] at hz'
    exact hz'.resolve_left (fun he => hz.1.2 (he.symm ▸ ha))
  have he := convexHull_mono hsub h
  rw [convexHull_singleton, mem_singleton_iff] at he
  have hb : b ∈ unitNeighbors K p := hN ▸ mem_insert_of_mem _ (mem_singleton _)
  exact S.norm_center_ne hp hb.1 he

omit S in
theorem exists_open_isolating {E : Type*} [MetricSpace E] {K : Set E} {p : E}
    (hp : p ∈ K) (h : p ∉ derivedSet K) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ U ∩ K = {p} := by
  rw [mem_derivedSet, accPt_iff_nhds] at h
  push Not at h
  obtain ⟨V,hV,h⟩ := h
  obtain ⟨U,hUV,hU,hpU⟩ := _root_.mem_nhds_iff.mp hV
  exact ⟨U,hU,hpU,subset_antisymm (fun x hx => h x ⟨hUV hx.1,hx.2⟩)
    (singleton_subset_iff.mpr ⟨hpU,hp⟩)⟩

theorem exists_nonisolated_neighbor {p : Space 4} (hp : p ∈ derivedSet K)
    (h : OppositeNeighbors K c p) (hbal : ∀ x ∈ K, balancedAt K c x) :
    (unitNeighbors K p ∩ derivedSet K).Nonempty := by
  obtain ⟨a,b,_,hN,hsum⟩ := h
  have ha : a ∈ unitNeighbors K p := hN ▸ mem_insert _ _
  have hb : b ∈ unitNeighbors K p := hN ▸ mem_insert_of_mem _ (mem_singleton _)
  by_contra hn
  obtain ⟨U,hU,haU,ha'⟩ := exists_open_isolating ha.1 (fun h => hn ⟨a,ha,h⟩)
  obtain ⟨V,hV,hbV,hb'⟩ := exists_open_isolating hb.1 (fun h => hn ⟨b,hb,h⟩)
  have hpK := S.nonisolated_mem hp
  have heU := S.eventually_meet_opposite_neighbors hpK hN hU haU
  have heV := S.eventually_meet_opposite_neighbors hpK (hN.trans (pair_comm _ _)) hV hbV
  have hnot : ∀ᶠ x in 𝓝 p, x ≠ p → x ∉ K := by
    filter_upwards [heU, heV] with x haN hbN hxp hx
    obtain ⟨y,hy,hyU⟩ := haN hx (hbal x hx)
    obtain ⟨z,hz,hzV⟩ := hbN hx (hbal x hx)
    have hy' : y = a := mem_singleton_iff.mp (ha' ▸ (show y ∈ U ∩ K from ⟨hyU,hy.1⟩))
    have hz' : z = b := mem_singleton_iff.mp (hb' ▸ (show z ∈ V ∩ K from ⟨hzV,hz.1⟩))
    exact hxp (S.eq_of_two_common_neighbors hpK hx (hy' ▸ hy) (hz' ▸ hz) hsum)
  obtain ⟨x,⟨hxp,hx⟩,hnx⟩ := ((accPt_iff_frequently.mp hp).and_eventually hnot).exists
  exact hnx hxp hx

theorem half_le_of_opposite {p : Space 4} (hp : p ∈ K) (h : OppositeNeighbors K c p) :
    1/2 ≤ c := by
  obtain ⟨a,b,_,hN,hsum⟩ := h
  have ha : a ∈ unitNeighbors K p := hN ▸ mem_insert _ _
  have hb : b ∈ unitNeighbors K p := hN ▸ mem_insert_of_mem _ (mem_singleton _)
  have hn := congrArg (fun x : Space 4 => ‖x‖^2) hsum
  simp only [norm_add_sq_real, S.normSq _ ha.1, S.normSq _ hb.1, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, S.normSq _ hp] at hn
  have h := S.inner_bound ha.1 hb.1
  have h' : 0 ≤ (2*c-1)*(c+1)*s := by nlinarith only [hn,h]
  by_contra! hc
  have hneg := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (show 2*c-1 < 0 by linarith only [hc])
      (show 0 < c+1 by linarith only [S.parameter_pos])) S.radius_pos
  exact hneg.not_ge h'

omit S in
/-- At the critical parameter, adjacent points with opposite neighbors share
their second neighbor and form a unit equilateral triangle. -/
theorem equilateral_of_half {p q : Space 4} (hc : c = 1/2) (hp : p ∈ K)
    (hq : q ∈ unitNeighbors K p) (hP : OppositeNeighbors K c p)
    (hQ : OppositeNeighbors K c q) :
    ∃ a ∈ K, UnitEdge p a ∧ UnitEdge q a ∧
      unitNeighbors K p = {q,a} ∧ unitNeighbors K q = {p,a} := by
  obtain ⟨a,_,ha,hpa⟩ := other_of_opposite hP hq
  obtain ⟨b,_,hb,hqb⟩ := other_of_opposite hQ (unitNeighbors_swap hq hp)
  rw [hc, show (-2:ℝ)*(1/2) = -1 by norm_num, neg_one_smul] at hpa hqb
  have hab : a = b := calc
    a = (a+q)+(-q) := by abel
    _ = (-p)+(-q) := by rw [hpa]
    _ = (b+p)+(-p) := by rw [hqb]; abel
    _ = b := by abel
  subst b
  have ha' : a ∈ unitNeighbors K p := ha ▸ mem_insert _ _
  have hb' : a ∈ unitNeighbors K q := hb ▸ mem_insert _ _
  exact ⟨a,ha'.1,ha'.2,hb'.2,ha.trans (pair_comm _ _),hb.trans (pair_comm _ _)⟩

end MiddleSphere

end BorsukFormal.Cospherical
