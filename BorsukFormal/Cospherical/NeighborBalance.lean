module

public import BorsukFormal.Cospherical.Core
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

open Set Metric Filter Topology

namespace BorsukFormal.Cospherical

section Metric

variable {E : Type*} [MetricSpace E]

def unitNeighbors (K : Set E) (p : E) : Set E :=
  {q ∈ K | UnitEdge p q}

theorem isCompact_unitNeighbors {K : Set E} (hK : IsCompact K) (p : E) :
    IsCompact (unitNeighbors K p) :=
  hK.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)

/-- On a compact set unit neighbors cannot escape their limiting fiber. -/
theorem eventually_unitNeighbors_subset {K U : Set E} (hK : IsCompact K) {p : E}
    (hU : IsOpen U) (hsub : unitNeighbors K p ⊆ U) :
    ∀ᶠ x in 𝓝 p, x ∈ K → unitNeighbors K x ⊆ U := by
  let P := Prod.fst '' ((K ×ˢ (K \ U)) ∩ {r : E × E | dist r.1 r.2 = 1})
  have hc : IsClosed P := by
    exact (((hK.prod (hK.diff hU)).inter_right
      (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)).image
      continuous_fst).isClosed
  have hp : p ∈ Pᶜ := by
    rintro ⟨⟨x,y⟩, ⟨⟨_,hy⟩,he⟩, rfl⟩
    exact hy.2 (hsub ⟨hy.1,he⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds hp] with x hxp hx y hy
  by_contra h
  exact hxp ⟨(x,y), ⟨⟨hx,hy.1,h⟩,hy.2⟩, rfl⟩

end Metric

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The graph of the convex hulls of the unit-neighbor fibers over a compact set
is compact. Finite dimensionality gives a uniform bound on the number of sites. -/
theorem isCompact_unitNeighborHullGraph {P Q : Set E} (hP : IsCompact P) (hQ : IsCompact Q) :
    IsCompact {r : E × E | r.1 ∈ P ∧ r.2 ∈ convexHull ℝ (unitNeighbors Q r.1)} := by
  classical
  let W (n : ℕ) : Set (Fin n → ℝ) :=
    Icc 0 1 ∩ {w | ∑ i, w i = 1}
  have hW (n : ℕ) : IsCompact (W n) :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  let T (n : ℕ) : Set (E × (Fin n → ℝ) × (Fin n → E)) :=
    (P ×ˢ (W n ×ˢ Set.pi univ (fun _ => Q))) ∩
      {a | ∀ i, dist a.1 (a.2.2 i) = 1}
  have hT (n : ℕ) : IsCompact (T n) := by
    refine (hP.prod ((hW n).prod (isCompact_univ_pi fun _ => hQ))).inter_right ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  let f (n : ℕ) (a : E × (Fin n → ℝ) × (Fin n → E)) : E × E :=
    (a.1, ∑ i, a.2.1 i • a.2.2 i)
  have hForm :
      {r : E × E | r.1 ∈ P ∧ r.2 ∈ convexHull ℝ (unitNeighbors Q r.1)} =
        ⋃ n ∈ Finset.range (Module.finrank ℝ E+2), f n '' T n := by
    ext r
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hr, h⟩
      obtain ⟨ι, hι, z, w, hz, hind, hpos, hsum, hmean⟩ := eq_pos_convex_span_of_mem_convexHull h
      let := hι
      let e := Fintype.equivFin ι
      have hcard := hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let wf := w ∘ e.symm
      let zf := z ∘ e.symm
      have hz' (i : Fin (Fintype.card ι)) : zf i ∈ unitNeighbors Q r.1 :=
        hz (mem_range_self (e.symm i))
      refine ⟨Fintype.card ι, Finset.mem_range.mpr (by omega),
        ⟨(r.1,wf,zf), ⟨⟨hr,⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩, ?_⟩, ?_⟩⟩
      · exact fun i => (hpos (e.symm i)).le
      · intro i
        change w (e.symm i) ≤ 1
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ _)
      · exact (Fintype.sum_equiv e.symm _ w fun _ => rfl).trans hsum
      · exact fun i _ => (hz' i).1
      · exact fun i => (hz' i).2
      · exact Prod.ext rfl ((Fintype.sum_equiv e.symm _ (fun i => w i • z i)
          fun _ => rfl).trans hmean)
    · rintro ⟨n, _, ⟨⟨p,w,z⟩, ⟨⟨hp,⟨hw,hz⟩⟩,he⟩, rfl⟩⟩
      exact ⟨hp, mem_convexHull_of_exists_fintype w z hw.1.1 hw.2
        (fun i => ⟨hz i (mem_univ _), he i⟩) rfl⟩
  rw [hForm]
  exact Finset.isCompact_biUnion _ fun n _ => (hT n).image (by fun_prop)

def balancedAt (K : Set E) (c : ℝ) (p : E) : Prop :=
  (-c) • p ∈ convexHull ℝ (unitNeighbors K p)

theorem isClosed_balancedAt {P Q : Set E} (hP : IsCompact P) (hQ : IsCompact Q)
    (c : ℝ) : IsClosed {p ∈ P | balancedAt Q c p} := by
  change IsClosed ((fun p : E => (p, (-c) • p)) ⁻¹'
      {r : E × E | r.1 ∈ P ∧ r.2 ∈ convexHull ℝ (unitNeighbors Q r.1)})
  exact (isCompact_unitNeighborHullGraph hP hQ).isClosed.preimage (by fun_prop)

/-- Balance and compactness force a nearby balanced point to have a neighbor
in any open set which contains all but an unbalanced part of the limiting fiber. -/
theorem eventually_unitNeighbors_meet {K U : Set E} (hK : IsCompact K) (c : ℝ)
    {p : E} (hU : IsOpen U) (hnot : ¬ balancedAt (K \ U) c p) :
    ∀ᶠ x in 𝓝 p, x ∈ K → balancedAt K c x → (unitNeighbors K x ∩ U).Nonempty := by
  have hp : p ∈ {x ∈ K | balancedAt (K \ U) c x}ᶜ := fun h => hnot h.2
  filter_upwards [(isClosed_balancedAt hK (hK.diff hU) c).isOpen_compl.mem_nhds hp]
    with x hxC hx hbal
  by_contra hn
  refine hxC ⟨hx, convexHull_mono ?_ hbal⟩
  intro y hy
  exact ⟨⟨hy.1, fun h => hn ⟨y,hy,h⟩⟩,hy.2⟩

end Convex

end BorsukFormal.Cospherical
