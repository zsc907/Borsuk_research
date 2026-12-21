module

public import BorsukFormal.Basic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

open Set Metric Bornology MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def UnitNeighbors (K : Set E) (p : E) : Set E := {q ∈ K | UnitEdge p q}

def NeighborDirections (K : Set E) (p : E) : Set E := (fun q => p - q) '' UnitNeighbors K p

/-- The shorter endpoint of a unit edge can be `p`, and all of its other unit neighbors
are at most as far from `O` as `p` is. -/
def BalancedAt (K : Set E) (O p : E) : Prop :=
  (∃ q ∈ UnitNeighbors K p, ‖q - O‖ = ‖p - O‖) ∧
    ∀ q ∈ UnitNeighbors K p, ‖q - O‖ ≤ ‖p - O‖

def OuterNormal (K : Set E) (p a : E) : Prop := ∀ x ∈ K, ⟪a, x - p⟫ ≤ 0

theorem unitNeighbor_inner_sub_le {K : Set E} (hdiam : diam K ≤ 1) (hK : IsBounded K)
    {p y x : E} (hy : y ∈ UnitNeighbors K p) (hx : x ∈ K) :
    2 * ⟪p - y, x - p⟫ ≤ -‖x - p‖ ^ 2 := by
  have hed := hy.2
  change dist p y = 1 at hed
  rw [dist_eq_norm] at hed
  have hdist := (dist_le_diam_of_mem hK hx hy.1).trans hdiam
  rw [dist_eq_norm] at hdist
  have hsplit : x - y = (p - y) + (x - p) := by abel
  have hsq : ‖x - y‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (x - y)]
  rw [hsplit, norm_add_sq_real, hed] at hsq
  linarith

section Countable

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- Strictly exposing a point of the set makes that point unique for a fixed direction. -/
def ExposedInDirection (K : Set E) (a : E) : Set E :=
  {p ∈ K | ∀ x ∈ K, x ≠ p → ⟪a, x - p⟫ < 0}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem exposedInDirection_subsingleton (K : Set E) (a : E) :
    (ExposedInDirection K a).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have h₁ := hx.2 y hy.1 (fun he => hxy he.symm)
  have h₂ := hy.2 x hx.1 hxy
  rw [show x - y = -(y - x) by abel, inner_neg_right] at h₂
  linarith

@[instance_reducible] private noncomputable def basisFintype {ι : Type*}
    (b : Module.Basis ι ℝ E) : Fintype ι :=
  @Fintype.ofFinite ι (Module.Finite.finite_basis b)

theorem countable_fullRankNeighbors {K : Set E} (hK : IsBounded K) (hd : diam K ≤ 1) :
    {p ∈ K | Submodule.span ℝ (NeighborDirections K p) = ⊤}.Countable := by
  classical
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense E
  refine (hTc.biUnion (fun a _ => (exposedInDirection_subsingleton K a).countable)).mono ?_
  intro p hp
  have hspan : ⊤ ≤ Submodule.span ℝ (NeighborDirections K p) := ge_of_eq hp.2
  let b := Module.Basis.ofSpan hspan
  let := basisFintype b
  let U : Set E := ⋂ i, {a : E | 0 < b.equivFunL a i}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp b.equivFunL.continuous)
  have hUne : U.Nonempty := ⟨b.equivFunL.symm (fun _ => 1), by
    refine mem_iInter.mpr fun i => ?_
    change 0 < b.equivFunL (b.equivFunL.symm fun _ => 1) i
    rw [b.equivFunL.apply_symm_apply]
    exact zero_lt_one⟩
  obtain ⟨a, haU, haT⟩ := hTd.inter_open_nonempty U hU hUne
  refine mem_iUnion₂.mpr ⟨a, haT, hp.1, ?_⟩
  intro x hx hxp
  have ha : ∀ i, 0 < b.repr a i := fun i => mem_iInter.mp haU i
  have hex : ∀ i, ⟪b i, x - p⟫ < 0 := by
    intro i
    obtain ⟨y, hy, hiy⟩ := Module.Basis.ofSpan_subset hspan (mem_range_self i)
    have h := unitNeighbor_inner_sub_le hd hK hy hx
    have hpos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    change p - y = b i at hiy
    rw [hiy] at h
    nlinarith
  rw [← b.sum_repr a, sum_inner]
  have := b.index_nonempty
  exact Finset.sum_neg (fun i _ => by
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg (ha i) (hex i)) Finset.univ_nonempty

end Countable

section Balanced

theorem unitNeighbor_sq (p y O : E) (h : UnitEdge p y) :
    ‖y - O‖ ^ 2 = ‖p - O‖ ^ 2 + 1 - 2 * ⟪p - y, p - O⟫ := by
  change dist p y = 1 at h
  rw [dist_eq_norm] at h
  rw [show y - O = (p - O) - (p - y) by abel, norm_sub_sq_real, h, real_inner_comm]
  ring

/-- The set of centers from which no unit neighbor of `p` is farther than `p`.
It is an intersection of closed half-spaces. -/
def BalanceRegion (K : Set E) (p : E) : Set E :=
  ⋂ q : UnitNeighbors K p, {O : E | ⟪p - q, O⟫ ≤ ⟪p - q, p⟫ - 1 / 2}

theorem convex_balanceRegion (K : Set E) (p : E) : Convex ℝ (BalanceRegion K p) := by
  apply convex_iInter
  intro q
  exact convex_halfSpace_le (innerSL ℝ (p - (q : E))).toLinearMap.isLinear _

theorem balanced_mem_frontier {K : Set E} {p O : E} (h : BalancedAt K O p) :
    O ∈ frontier (BalanceRegion K p) := by
  obtain ⟨⟨q, hq, hEq⟩, hAll⟩ := h
  have hreg : O ∈ BalanceRegion K p := by
    refine mem_iInter.mpr fun y => ?_
    have hy := hAll y y.property
    have hsq := unitNeighbor_sq p y O y.property.2
    rw [inner_sub_right] at hsq
    change ⟪p - (y : E), O⟫ ≤ ⟪p - (y : E), p⟫ - 1 / 2
    have hle : ‖(y : E) - O‖ ^ 2 ≤ ‖p - O‖ ^ 2 := by gcongr
    linarith
  refine ⟨subset_closure hreg, ?_⟩
  intro hO
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp isOpen_interior O hO
  let O' := O + (ε / 2) • (p - q)
  have hnorm : ‖p - q‖ = 1 := by simpa [UnitEdge, dist_eq_norm] using hq.2
  have hOb : O' ∈ ball O ε := by
    rw [mem_ball, dist_eq_norm]
    change ‖O + (ε / 2) • (p - q) - O‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm, mul_one]
    linarith
  have hO'reg := interior_subset (hb hOb)
  have hineq := mem_iInter.mp hO'reg (⟨q, hq⟩ : UnitNeighbors K p)
  change ⟪p - q, O + (ε / 2) • (p - q)⟫ ≤ ⟪p - q, p⟫ - 1 / 2 at hineq
  have hsq := unitNeighbor_sq p q O hq.2
  rw [hEq, inner_sub_right] at hsq
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at hineq
  linarith

theorem balanced_null {K : Set E} (p : E) [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] :
    μ {O | BalancedAt K O p} = 0 :=
  measure_mono_null (fun _ hO => balanced_mem_frontier hO)
    ((convex_balanceRegion K p).addHaar_frontier μ)

theorem balanced_fullRank_null {K : Set E} (hK : IsBounded K) (hd : diam K ≤ 1)
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] :
    μ {O | ∃ p ∈ K, Submodule.span ℝ (NeighborDirections K p) = ⊤ ∧ BalancedAt K O p} = 0 := by
  apply measure_mono_null (t := ⋃ p ∈ {p ∈ K | Submodule.span ℝ (NeighborDirections K p) = ⊤},
      {O | BalancedAt K O p})
  · rintro O ⟨p, hp, hspan, hO⟩
    exact mem_iUnion₂.mpr ⟨p, ⟨hp, hspan⟩, hO⟩
  · exact (measure_biUnion_null_iff (countable_fullRankNeighbors hK hd)).mpr
      (fun p _ => balanced_null p μ)

end Balanced

end BorsukFormal
