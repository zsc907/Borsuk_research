module

public import BorsukFormal.Cospherical.MiddleMatching
public import BorsukFormal.Cospherical.TangentNeighbors

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.MiddleSphere

variable {K : Set (Space 4)} {s c : ℝ} (S : MiddleSphere K s c)

include S

/-- Nearby isolated points with a finite cap of neighbors give a plane through an edge.
All neighbors other than a designated possible exception lie strictly on one side of the plane. -/
theorem exists_cap_normal (hc : 1 / 2 < c)
    (hopp : ∀ p ∈ derivedSet K, OppositeNeighbors K c p)
    (hbal : ∀ x ∈ K, balancedAt K c x) {p : Space 4} (hp : p ∈ derivedSet K) :
    ∃ x ∈ K, x ∉ derivedSet K ∧ (unitNeighbors K x).Finite ∧
      ∃ a ∈ unitNeighbors K x, ∃ q ∈ unitNeighbors K x,
      q ≠ a ∧ ∃ u : Space 4, ⟪u,x⟫ = 0 ∧ ⟪u,q⟫ = 0 ∧
        ∀ y ∈ unitNeighbors K x, y ≠ a → y ≠ q → ⟪u,y⟫ < 0 := by
  obtain ⟨b, _, a, _, _, _, _, _, hNp, _, _, _, hnear⟩ :=
    S.exists_matching_approximants hc hopp hbal hp
  have hb : b ∈ unitNeighbors K p := hNp ▸ mem_insert_of_mem _ (mem_singleton _)
  let w₀ := b + c • p
  let F (z : Space 4 × Space 4) := ⟪w₀,z.2 + c • z.1⟫
  have hF : Continuous F :=
    continuous_const.inner (continuous_snd.add (continuous_fst.const_smul c))
  have hpos : 0 < F (p,b) := by
    change 0 < ⟪w₀,w₀⟫
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (S.shift_ne_zero (S.nonisolated_mem hp) hb)) _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hF) (p,b) hpos
  have hevt : ∀ᶠ x in 𝓝 p, x ∈ ball p ε := ball_mem_nhds p hε
  obtain ⟨x, ⟨hx, hxi, _, hfin, ha, hne, hcap⟩, hxball⟩ :=
    ((hnear (ball b ε) isOpen_ball (mem_ball_self hε)).and_eventually hevt).exists
  let C := unitNeighbors K x \ {a}
  have hC : IsCompact C := (hfin.subset sdiff_subset).isCompact
  have hFC (y : Space 4) (hy : y ∈ C) : 0 < F (x,y) := by
    apply hball
    simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hxball (hcap hy)
  have hFx : Continuous fun y => F (x,y) := hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn hne hFx.continuousOn
  let z := q + c • x
  let w := w₀ - (⟪w₀,x⟫ / s) • x
  let t := F (x,q) / ‖z‖^2
  let u := t • z - w
  have hz : 0 < ‖z‖^2 := pow_pos (norm_pos_iff.mpr (S.shift_ne_zero hx hq.1)) _
  have ht : 0 < t := div_pos (hFC q hq) hz
  have htEq : t * ‖z‖^2 = F (x,q) := div_mul_cancel₀ _ hz.ne'
  have hwx : ⟪w,x⟫ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, S.normSq x hx,
      div_mul_cancel₀ _ S.radius_pos.ne', sub_self]
  have hwF (y : Space 4) (hy : y ∈ unitNeighbors K x) : ⟪w,y + c • x⟫ = F (x,y) := by
    have hp : ⟪x,y + c • x⟫ = 0 := (real_inner_comm _ _).trans (S.shift_perp hx hy)
    change ⟪w₀ - (⟪w₀,x⟫ / s) • x, y + c • x⟫ = ⟪w₀,y + c • x⟫
    rw [inner_sub_left, real_inner_smul_left, hp, mul_zero, sub_zero]
  have hux : ⟪u,x⟫ = 0 := by
    change ⟪t • (q+c • x)-w,x⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, S.shift_perp hx hq.1, hwx, mul_zero, sub_zero]
  have huShift (y : Space 4) : ⟪u,y + c • x⟫ = ⟪u,y⟫ := by
    rw [inner_add_right, real_inner_smul_right, hux, mul_zero, add_zero]
  have huq : ⟪u,q⟫ = 0 := by
    rw [← huShift q]
    change ⟪t • z - w,z⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, htEq, hwF q hq.1,
      sub_self]
  refine ⟨x, hx, hxi, hfin, a, ha, q, hq.1, hq.2, u, hux, huq, ?_⟩
  intro y hy hya hyq
  let z' := y + c • x
  have hnorm : ‖z'‖^2 = ‖z‖^2 := (S.shift_normSq hx hy).trans (S.shift_normSq hx hq.1).symm
  have hcross : ⟪z,z'⟫ < ‖z‖^2 := by
    have hne' : z ≠ z' := by
      intro he
      exact hyq (add_right_cancel he.symm)
    have hd := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne')) 2
    rw [norm_sub_sq_real, hnorm] at hd
    linarith only [hd]
  have hmin' : F (x,q) ≤ F (x,y) := hmin (show y ∈ C from ⟨hy,hya⟩)
  have hlt := mul_lt_mul_of_pos_left hcross ht
  rw [← huShift y]
  change ⟪t • z - w,z'⟫ < 0
  rw [inner_sub_left, real_inner_smul_left, hwF y hy]
  linarith only [hlt, htEq, hmin']

end BorsukFormal.Cospherical.MiddleSphere
