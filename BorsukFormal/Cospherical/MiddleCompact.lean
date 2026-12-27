module

public import BorsukFormal.Cospherical.Core
public import BorsukFormal.Brouwer
import BorsukFormal.Cospherical.MiddleDirections
import BorsukFormal.Cospherical.MiddleCap
import BorsukFormal.Cospherical.MiddlePlanarOrientation
import BorsukFormal.Cospherical.DegreeDensity
import BorsukFormal.Cospherical.MinimalCompact
import BorsukFormal.Cospherical.Equilateral
import BorsukFormal.Cospherical.Finite
import Mathlib.Topology.DiscreteSubset

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

private theorem compactCover_of_cap_normal {K : Set (Space 4)} {s c : ℝ}
    (S : MiddleSphere K s c) {x a q u : Space 4} (hx : x ∈ K) (hxi : x ∉ derivedSet K)
    (hfin : (unitNeighbors K x).Finite) (hq : q ∈ unitNeighbors K x)
    (hux : ⟪u,x⟫ = 0) (huq : ⟪u,q⟫ = 0)
    (hstrict : ∀ y ∈ unitNeighbors K x, y ≠ a → y ≠ q → ⟪u,y⟫ < 0) :
    CompactCover K 5 1 := by
  obtain ⟨C,hl,hr,T⟩ := S.exists_chord hx hq
  let v (y : Space 4) : C.axes.transverse := ‖(C.coord y).w‖⁻¹ • (C.coord y).w
  let u' : C.axes.transverse := ⟨u,MiddleSphere.mem_transverse_of_endpoint_inner_zero T
    (hl.symm ▸ hux) (hr.symm ▸ huq)⟩
  have hD : (C.projectedNeighborDirections K).Finite := by
    apply (hfin.image v).subset
    rintro _ ⟨y,hy,_,rfl⟩
    exact mem_image_of_mem v (hl ▸ hy)
  have h0 : 0 ∉ C.projectedNeighborDirections K :=
    fun h => MiddleSphere.zero_not_mem_closed_projectedNeighbors C (subset_closure h)
  have hinner : ∀ d ∈ C.projectedNeighborDirections K, d ≠ v a → ⟪u',d⟫ < 0 := by
    rintro _ ⟨y,hy,hyw,rfl⟩ hne
    have hya : y ≠ a := fun he => hne (congrArg v he)
    have hyq : y ≠ q := by
      intro he
      rw [he, ← hr, C.coord_right] at hyw
      exact hyw rfl
    rw [real_inner_smul_right, ← C.inner_transverse_delta, inner_sub_right]
    change ‖(C.coord y).w‖⁻¹ * (⟪u,y⟫-⟪u,C.left⟫) < 0
    rw [hl,hux,sub_zero]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hyw))
      (hstrict y (hl ▸ hy) hya hyq)
  obtain ⟨f,i,hi⟩ := exists_quadrant_avoiding_finite_with_exception
    (MiddleSphere.transverse_finrank C) hD h0 hinner
  exact T.compactCover_of_no_transverse_secants f hi
    (MiddleSphere.pureLimitDirections_empty_of_isolated hl hxi)

private theorem compactCover_of_centered_middle_sphere {K : Set (Space 4)} {R : ℝ}
    (hK : IsCompact K) (hd : diam K ≤ 1) (hS : K ⊆ sphere 0 R)
    (hl : 3/10 ≤ R^2) (hu : R^2 < 1/2) : CompactCover K 5 1 := by
  classical
  by_contra hbad
  obtain ⟨M,hMK,hM,hMd,hMbad,hmin⟩ := exists_minimal_without_cover hK hd hbad
  have hMd' := hMd.le
  have hMS := hMK.trans hS
  have hRs : 0 < R^2 := by linarith only [hl]
  have hR : 0 < R := by
    rcases M.eq_empty_or_nonempty with h | ⟨p,hp⟩
    · simp [h] at hMd
    · have hn := mem_sphere_zero_iff_norm.mp (hMS hp)
      have h := norm_nonneg p
      rw [hn] at h
      exact lt_of_le_of_ne h (fun he => hRs.ne' (by simp [← he]))
  let c := 1/(2*R^2)-1
  have hcs : c*R^2 = 1/2-R^2 := by
    dsimp [c]
    field_simp [hRs.ne']
  have hc₁ : 0 < c := (mul_pos_iff_of_pos_right hRs).mp (by linarith only [hcs,hu])
  have hc₂ : c ≤ 2/3 := le_of_mul_le_mul_right (by nlinarith only [hcs,hl]) hRs
  let S : MiddleSphere M (R^2) c :=
    ⟨hM,hMd',fun x hx => by rw [mem_sphere_zero_iff_norm.mp (hMS hx)],
      hRs,hc₁,hc₂,by linarith only [hcs]⟩
  have hdense := closure_multiUnitEndpoints_eq_of_minimal (by simp [Space]) hR hMS hM hMd' hMbad hmin
  obtain ⟨hbal,hopp⟩ := S.balanced_and_opposite_for_derived hMbad hdense
  have hD : ∀ p : Space 4, p ∉ derivedSet M := by
    intro p hp
    have hpM := S.nonisolated_mem hp
    rcases (S.half_le_of_opposite hpM (hopp p hp)).eq_or_lt with hc | hc
    · obtain ⟨q,hq,hqD⟩ := S.exists_nonisolated_neighbor hp (hopp p hp) hbal
      obtain ⟨a,ha,hpa,hqa,hNp,hNq⟩ :=
        MiddleSphere.equilateral_of_half hc.symm hpM hq (hopp p hp) (hopp q hqD)
      have hR' : R^2 = 1/3 := by rw [← hc] at hcs; linarith only [hcs]
      apply hMbad (compactCover_of_equilateral_low_degree hM hMd' hMS hR'
        hpM hq.1 ha hq.2 hpa hqa ?_ ?_)
      · intro y hy hpy
        have h : y ∈ unitNeighbors M p := ⟨hy,hpy⟩
        simpa only [hNp,mem_insert_iff,mem_singleton_iff] using h
      · intro y hy hqy
        have h : y ∈ unitNeighbors M q := ⟨hy,hqy⟩
        simpa only [hNq,mem_insert_iff,mem_singleton_iff] using h
    · obtain ⟨x,hx,hxi,hfin,a,_,q,hq,_,u,hux,huq,hstrict⟩ :=
        S.exists_cap_normal hc hopp hbal hp
      exact hMbad (compactCover_of_cap_normal S hx hxi hfin hq hux huq hstrict)
  have hMf : M.Finite := hM.finite (isDiscrete_iff_discreteTopology.mpr
    (discreteTopology_of_noAccPts fun x _ => hD x))
  exact hMbad (compactCover_of_finite_middle_sphere hMf hMd' hMS hl hu)

/-- Compact sets on the middle-radius spheres admit five compact blocks with
diameter strictly below one. -/
theorem compactCover_of_middle_sphere {K : Set (Space 4)} {o : Space 4} {R : ℝ}
    (hK : IsCompact K) (hd : diam K ≤ 1) (hS : K ⊆ sphere o R)
    (hl : 3/10 ≤ R^2) (hu : R^2 < 1/2) : CompactCover K 5 1 := by
  let f (x : Space 4) := x-o
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    dsimp [f]
    abel
  have hs : f '' K ⊆ sphere 0 R := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_sphere_zero_iff_norm.mpr ((dist_eq_norm x o).symm.trans (mem_sphere.mp (hS hx)))
  obtain ⟨C,hC,hc⟩ := compactCover_of_centered_middle_sphere (hK.image hf.continuous)
    ((hf.diam_image K).trans_le hd) hs hl hu
  refine compactCover_of_closed_cover hK hd (fun i => f ⁻¹' C i)
    (fun i => (hC i).1.isClosed.preimage hf.continuous) ?_ ?_
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc ▸ mem_image_of_mem f hx)
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro i x hx y hy hxy
    have h := dist_le_diam_of_mem (hC i).1.isBounded hx.2 hy.2
    rw [hf.dist_eq, show dist x y = 1 from hxy] at h
    exact (hC i).2.not_ge h

end BorsukFormal.Cospherical
