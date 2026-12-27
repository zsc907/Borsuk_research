module

public import BorsukFormal.Cospherical.MiddleAccumulation
import Mathlib.Topology.DiscreteSubset

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.MiddleSphere

variable {K : Set (Space 4)} {s c : ℝ} (S : MiddleSphere K s c)

include S

/-- Three consecutive opposite-neighbor equations in a path of four unit edges violate
the pairwise inner-product bound when the parameter exceeds one half. -/
theorem no_four_edge_recurrence (hc : 1 / 2 < c) {x₀ x₁ x₂ x₃ x₄ : Space 4}
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K) (hx₄ : x₄ ∈ K) (he : UnitEdge x₀ x₁)
    (h₁ : x₀ + x₂ = (-2*c) • x₁) (h₂ : x₁ + x₃ = (-2*c) • x₂)
    (h₃ : x₂ + x₄ = (-2*c) • x₃) : False := by
  have ht₀ : ⟪x₀, x₀⟫ = s := (real_inner_self_eq_norm_sq _).trans (S.normSq _ hx₀)
  have ht₁ := (S.unitEdge_iff_inner hx₀ hx₁).mp he
  have hstep {x y z : Space 4} (h : x + z = (-2*c) • y) :
      ⟪x₀, z⟫ = (-2*c) * ⟪x₀, y⟫ - ⟪x₀, x⟫ := by
    have hh := congrArg (fun v : Space 4 => ⟪x₀, v⟫) h
    simp only [inner_add_right, real_inner_smul_right] at hh
    linarith only [hh]
  have ht₂ : ⟪x₀, x₂⟫ = (2*c^2 - 1)*s := by rw [hstep h₁, ht₀, ht₁]; ring
  have ht₃ : ⟪x₀, x₃⟫ = (-4*c^3 + 3*c)*s := by rw [hstep h₂, ht₁, ht₂]; ring
  have ht₄ : ⟪x₀, x₄⟫ + c*s = (2*c-1)*(c+1)*(4*c^2-2*c-1)*s := by
    rw [hstep h₃, ht₂, ht₃]
    ring
  have hlast : 4*c^2-2*c-1 < 0 := by
    nlinarith only [S.parameter_le, mul_nonneg S.parameter_pos.le (sub_nonneg.mpr S.parameter_le)]
  have hneg := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (show 0 < 2*c-1 by linarith only [hc])
      (show 0 < c+1 by linarith only [hc])) hlast) S.radius_pos
  have hb := S.inner_bound hx₀ hx₄
  linarith only [ht₄, hneg, hb]

omit S in
private theorem opposite_sum_of_mem {p a b : Space 4} (h : OppositeNeighbors K c p)
    (ha : a ∈ unitNeighbors K p) (hb : b ∈ unitNeighbors K p) (hne : a ≠ b) :
    unitNeighbors K p = {a,b} ∧ a+b = (-2*c) • p := by
  obtain ⟨a', _, hN, hsum⟩ := other_of_opposite h hb
  have h : a = a' := by simpa [hN, hne] using ha
  subst a'
  exact ⟨hN, hsum⟩

/-- The restriction of the unit-edge relation to nonisolated points has degree at most one. -/
theorem nonisolated_neighbors_subsingleton (hc : 1 / 2 < c)
    (hopp : ∀ p ∈ derivedSet K, OppositeNeighbors K c p) {p : Space 4}
    (hp : p ∈ derivedSet K) : (unitNeighbors K p ∩ derivedSet K).Subsingleton := by
  intro a ha q hq
  by_contra hne
  have hpK := S.nonisolated_mem hp
  have hpA := unitNeighbors_swap ha.1 hpK
  have hpQ := unitNeighbors_swap hq.1 hpK
  obtain ⟨a', _, hNA, ha'⟩ := other_of_opposite (hopp a ha.2) hpA
  obtain ⟨q', _, hNQ, hq'⟩ := other_of_opposite (hopp q hq.2) hpQ
  have ha'A : a' ∈ unitNeighbors K a := hNA ▸ mem_insert _ _
  have hq'Q : q' ∈ unitNeighbors K q := hNQ ▸ mem_insert _ _
  have hcenter := (opposite_sum_of_mem (hopp p hp) ha.1 hq.1 hne).2
  exact S.no_four_edge_recurrence hc ha'A.1 ha.1.1 hq'Q.1
    (unitNeighbors_swap ha'A ha.1.1).2 ha' hcenter ((add_comm _ _).trans hq')

private theorem eventually_neighbor_of_isolated {p a b : Space 4} (hp : p ∈ K)
    (hN : unitNeighbors K p = {a,b}) {U : Set (Space 4)}
    (hU : IsOpen U) (ha : a ∈ U) (hiso : U ∩ K = {a})
    (hbal : ∀ x ∈ K, balancedAt K c x) :
    ∀ᶠ x in 𝓝 p, x ∈ K → a ∈ unitNeighbors K x := by
  filter_upwards [S.eventually_meet_opposite_neighbors hp hN hU ha] with x hx hxK
  obtain ⟨y, hyN, hyU⟩ := hx hxK (hbal x hxK)
  have hy' : y ∈ ({a} : Set (Space 4)) := hiso ▸ (show y ∈ U ∩ K from ⟨hyU,hyN.1⟩)
  have he := mem_singleton_iff.mp hy'
  exact he ▸ hyN

private theorem matching_pair (hc : 1 / 2 < c)
    (hopp : ∀ p ∈ derivedSet K, OppositeNeighbors K c p)
    (hbal : ∀ x ∈ K, balancedAt K c x) {p : Space 4} (hp : p ∈ derivedSet K) :
    ∃ q ∈ derivedSet K, ∃ a b, a ∉ derivedSet K ∧ b ∉ derivedSet K ∧
      a ≠ q ∧ b ≠ p ∧ unitNeighbors K p = {a,q} ∧ unitNeighbors K q = {b,p} ∧
      a+q = (-2*c) • p ∧ b+p = (-2*c) • q := by
  obtain ⟨q, hq, hqL⟩ := S.exists_nonisolated_neighbor hp (hopp p hp) hbal
  have hpN := unitNeighbors_swap hq (S.nonisolated_mem hp)
  obtain ⟨a, haq, hNp, ha⟩ := other_of_opposite (hopp p hp) hq
  obtain ⟨b, hbp, hNq, hb⟩ := other_of_opposite (hopp q hqL) hpN
  have haN : a ∈ unitNeighbors K p := hNp ▸ mem_insert _ _
  have hbN : b ∈ unitNeighbors K q := hNq ▸ mem_insert _ _
  refine ⟨q, hqL, a, b, ?_, ?_, haq, hbp, hNp, hNq, ha, hb⟩
  · exact fun haL => haq (S.nonisolated_neighbors_subsingleton hc hopp hp ⟨haN,haL⟩ ⟨hq,hqL⟩)
  · exact fun hbL => hbp (S.nonisolated_neighbors_subsingleton hc hopp hqL ⟨hbN,hbL⟩ ⟨hpN,hp⟩)

omit S in
private theorem eq_of_matching_equations (hc : 1 / 2 < c) {a b p q x y : Space 4}
    (hp : a+q = (-2*c) • p) (hq : b+p = (-2*c) • q)
    (hx : a+y = (-2*c) • x) (hy : b+x = (-2*c) • y) : x = p := by
  let k := -2*c
  have h₁ : y-q = k • (x-p) := calc
    y-q = (a+y)-(a+q) := by abel
    _ = k • (x-p) := by rw [hx, hp]; exact (smul_sub _ _ _).symm
  have h₂ : x-p = k • (y-q) := calc
    x-p = (b+x)-(b+p) := by abel
    _ = k • (y-q) := by rw [hy, hq]; exact (smul_sub _ _ _).symm
  have h₃ : x-p = (k*k) • (x-p) := calc
    x-p = k • (y-q) := h₂
    _ = (k*k) • (x-p) := by rw [h₁, smul_smul]
  have hz : (k*k-1) • (x-p) = 0 := by
    rw [sub_smul, one_smul, ← h₃, sub_self]
  have hk : k*k-1 ≠ 0 := by
    have hpos := mul_pos (show 0 < 2*c-1 by linarith only [hc])
      (show 0 < 2*c+1 by linarith only [hc])
    dsimp [k]
    nlinarith only [hpos]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hk)

private theorem eventually_eq_of_nonisolated (hc : 1 / 2 < c)
    (hopp : ∀ p ∈ derivedSet K, OppositeNeighbors K c p)
    (hbal : ∀ x ∈ K, balancedAt K c x) {p : Space 4} (hp : p ∈ derivedSet K) :
    ∀ᶠ x in 𝓝 p, x ∈ derivedSet K → x = p := by
  obtain ⟨q, hq, a, b, ha, hb, _, _, hNp, hNq, hP, hQ⟩ := S.matching_pair hc hopp hbal hp
  have haN : a ∈ unitNeighbors K p := hNp ▸ mem_insert _ _
  have hbN : b ∈ unitNeighbors K q := hNq ▸ mem_insert _ _
  obtain ⟨U, hU, haU, hUK⟩ := exists_open_isolating haN.1 ha
  obtain ⟨W, hW, hbW, hWK⟩ := exists_open_isolating hbN.1 hb
  have haevt := S.eventually_neighbor_of_isolated (S.nonisolated_mem hp) hNp hU haU hUK hbal
  have hbevt := S.eventually_neighbor_of_isolated (S.nonisolated_mem hq) hNq hW hbW hWK hbal
  obtain ⟨V, hVsub, hV, hqV⟩ := _root_.mem_nhds_iff.mp hbevt
  have hs : unitNeighbors K p ⊆ U ∪ V := by
    rw [hNp]
    exact pair_subset (Or.inl haU) (Or.inr hqV)
  have hsub := eventually_unitNeighbors_subset S.compact (hU.union hV) hs
  filter_upwards [haevt, hsub] with x hax hxsub hxL
  have hx := S.nonisolated_mem hxL
  obtain ⟨y, hyN, hyL⟩ := S.exists_nonisolated_neighbor hxL (hopp x hxL) hbal
  have hy := S.nonisolated_mem hyL
  have hay : a ≠ y := fun h => ha (h.symm ▸ hyL)
  have hbx : b ≠ x := fun h => hb (h.symm ▸ hxL)
  have hyV : y ∈ V := (hxsub hx hyN).resolve_left fun hyU => by
    have hy' : y ∈ ({a} : Set (Space 4)) := hUK ▸ (show y ∈ U ∩ K from ⟨hyU,hy⟩)
    exact hay (mem_singleton_iff.mp hy').symm
  have hby : b ∈ unitNeighbors K y := hVsub hyV hy
  have hxsum := (opposite_sum_of_mem (hopp x hxL) (hax hx) hyN hay).2
  have hysum := (opposite_sum_of_mem (hopp y hyL) hby (unitNeighbors_swap hyN hx) hbx).2
  exact eq_of_matching_equations hc hP hQ hxsum hysum

/-- For parameters above one half, the nonisolated points form a compact discrete set. -/
theorem derivedSet_finite_of_half_lt (hc : 1 / 2 < c)
    (hopp : ∀ p ∈ derivedSet K, OppositeNeighbors K c p)
    (hbal : ∀ x ∈ K, balancedAt K c x) : (derivedSet K).Finite := by
  have hcomp : IsCompact (derivedSet K) :=
    S.compact.of_isClosed_subset (isClosed_derivedSet K) (fun _ hx => S.nonisolated_mem hx)
  refine hcomp.finite (isDiscrete_iff_discreteTopology.mpr (discreteTopology_of_noAccPts ?_))
  intro p hp hacc
  have hnear := S.eventually_eq_of_nonisolated hc hopp hbal hp
  obtain ⟨x, ⟨hxne, hx⟩, heq⟩ := ((accPt_iff_frequently.mp hacc).and_eventually hnear).exists
  exact hxne (heq hx)

private theorem finite_unitNeighbors_of_avoids_derivedSet {x : Space 4}
    (h : ∀ y ∈ unitNeighbors K x, y ∉ derivedSet K) : (unitNeighbors K x).Finite := by
  refine (isCompact_unitNeighbors S.compact x).finite
    (isDiscrete_iff_discreteTopology.mpr (discreteTopology_of_noAccPts ?_))
  intro y hy hy'
  exact h y hy (derivedSet_mono _ _ (fun _ hyN => hyN.1) hy')

/-- Near any nonisolated point, isolated points with finite neighbor sets come arbitrarily
close. One neighbor is fixed, and the remaining neighbors lie in any prescribed open
neighborhood of the point's nonisolated partner. -/
theorem exists_matching_approximants (hc : 1 / 2 < c)
    (hopp : ∀ p ∈ derivedSet K, OppositeNeighbors K c p)
    (hbal : ∀ x ∈ K, balancedAt K c x) {p : Space 4} (hp : p ∈ derivedSet K) :
    ∃ q ∈ derivedSet K, ∃ a b, a ∉ derivedSet K ∧ b ∉ derivedSet K ∧
      a ≠ q ∧ b ≠ p ∧ unitNeighbors K p = {a,q} ∧ unitNeighbors K q = {b,p} ∧
      a+q = (-2*c) • p ∧ b+p = (-2*c) • q ∧
      ∀ V : Set (Space 4), IsOpen V → q ∈ V →
        ∃ᶠ x in 𝓝 p, x ∈ K ∧ x ∉ derivedSet K ∧ x ≠ p ∧
          (unitNeighbors K x).Finite ∧ a ∈ unitNeighbors K x ∧
          (unitNeighbors K x \ {a}).Nonempty ∧ unitNeighbors K x \ {a} ⊆ V := by
  obtain ⟨q, hq, a, b, ha, hb, haq, hbp, hNp, hNq, hP, hQ⟩ := S.matching_pair hc hopp hbal hp
  have hfin := S.derivedSet_finite_of_half_lt hc hopp hbal
  refine ⟨q, hq, a, b, ha, hb, haq, hbp, hNp, hNq, hP, hQ, fun V hV hqV => ?_⟩
  have hpK := S.nonisolated_mem hp
  have haN : a ∈ unitNeighbors K p := hNp ▸ mem_insert _ _
  obtain ⟨U, hU, haU, hUK⟩ := exists_open_isolating haN.1 ha
  have haevt := S.eventually_neighbor_of_isolated hpK hNp hU haU hUK hbal
  have hqevt := S.eventually_meet_opposite_neighbors hpK (hNp.trans (pair_comm _ _))
    (hV.sdiff isClosed_singleton) (show q ∈ V \ {a} from ⟨hqV, haq.symm⟩)
  have hNsub : unitNeighbors K p ⊆ U ∪ V := by
    rw [hNp]
    exact pair_subset (Or.inl haU) (Or.inr hqV)
  have hsub := eventually_unitNeighbors_subset S.compact (hU.union hV) hNsub
  let D (z : Space 4) := (derivedSet K \ {z})ᶜ
  have hDo (z : Space 4) : IsOpen (D z) := (hfin.subset sdiff_subset).isClosed.isOpen_compl
  have hNsubD : unitNeighbors K p ⊆ D q := by
    rw [hNp]
    simp [D, Set.pair_subset_iff, ha]
  have hsubD := eventually_unitNeighbors_subset S.compact (hDo q) hNsubD
  have hpi : p ∈ D p := by simp [D]
  have hevt : ∀ᶠ x in 𝓝 p, x ≠ p → x ∈ K → x ∈ K ∧ x ∉ derivedSet K ∧ x ≠ p ∧
      (unitNeighbors K x).Finite ∧ a ∈ unitNeighbors K x ∧
      (unitNeighbors K x \ {a}).Nonempty ∧ unitNeighbors K x \ {a} ⊆ V := by
    filter_upwards [haevt, hqevt, hsub, hsubD, (hDo p).mem_nhds hpi]
      with x hax hqx hxsub hxD hxL hxne hx
    have haN' := hax hx
    have hno (y : Space 4) (hy : y ∈ unitNeighbors K x) : y ∉ derivedSet K := by
      intro hyL
      have h : y = q := by
        by_contra hyq
        exact hxD hx hy ⟨hyL,hyq⟩
      have hqN : q ∈ unitNeighbors K x := h ▸ hy
      exact hxne (S.eq_of_two_common_neighbors hpK hx haN' hqN hP)
    refine ⟨hx, fun h => hxL ⟨h,hxne⟩, hxne, S.finite_unitNeighbors_of_avoids_derivedSet hno,
      haN', ?_, ?_⟩
    · obtain ⟨y, hyN, _, hya⟩ := hqx hx (hbal x hx)
      exact ⟨y, hyN, hya⟩
    · intro y hy
      refine (hxsub hx hy.1).resolve_left fun hyU => hy.2 ?_
      rw [← hUK]
      exact ⟨hyU, hy.1.1⟩
  exact ((accPt_iff_frequently.mp hp).and_eventually hevt).mono fun x hx => hx.2 hx.1.1 hx.1.2

end BorsukFormal.Cospherical.MiddleSphere
