module

public import BorsukFormal.Cospherical.MiddleCompact
public import BorsukFormal.Cospherical.SmallRadius
public import BorsukFormal.Cospherical.LargeRadius

@[expose] public section

open Set Metric
open scoped Pointwise

namespace BorsukFormal.Cospherical

/-- A compact set on a sphere in four dimensions and of diameter at most one
admits a cover by five compact sets of diameter strictly below one. -/
theorem compactCover_of_sphere {K : Set (Space 4)} {o : Space 4} {R : ℝ}
    (hK : IsCompact K) (hd : diam K ≤ 1) (hs : K ⊆ sphere o R) : CompactCover K 5 1 := by
  by_cases hl : R^2 < 3/10
  · exact compactCover_of_small_sphere hK hs hl
  · by_cases hu : R^2 < 1/2
    · exact compactCover_of_middle_sphere hK hd hs (le_of_not_gt hl) hu
    · exact compactCover_of_large_sphere hK hd hs (le_of_not_gt hu)

/-- In a normalized compact set it suffices for the endpoints of the unit
edges to lie on one sphere. -/
theorem compactCover_of_cospherical_unitEndpoints {K : Set (Space 4)} {o : Space 4} {R : ℝ}
    (hK : IsCompact K) (hd : diam K ≤ 1) (hs : unitEndpoints K ⊆ sphere o R) :
    CompactCover K 5 1 :=
  compactCover_of_unitEndpoints hK hd (compactCover_of_sphere
    (isCompact_unitEndpoints hK)
    ((diam_mono (unitEndpoints_subset K) hK.isBounded).trans hd) hs)

/-- Points of a set belonging to a pair that attains its diameter. -/
def diameterEndpoints {E : Type*} [MetricSpace E] (K : Set E) : Set E :=
  {x ∈ K | ∃ y ∈ K, dist x y = diam K}

/-- A positive-diameter compact set in four dimensions has a strict compact
five-cover if all the endpoints of its diameter pairs lie on one sphere. -/
theorem compactCover_of_cospherical_diameterEndpoints {K : Set (Space 4)}
    {o : Space 4} {R : ℝ} (hK : IsCompact K) (hpos : 0 < diam K)
    (hs : diameterEndpoints K ⊆ sphere o R) : CompactCover K 5 (diam K) := by
  let a := diam K
  have ha : 0 < a := hpos
  let L : Set (Space 4) := a⁻¹ • K
  have hL : IsCompact L := hK.smul _
  have hdL : diam L = 1 := by
    change diam (a⁻¹ • K) = 1
    rw [diam_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
    exact inv_mul_cancel₀ ha.ne'
  have hSL : unitEndpoints L ⊆ sphere (a⁻¹ • o) (‖a⁻¹‖ * R) := by
    rintro _ ⟨⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, he⟩
    have hh : ‖a⁻¹‖ * dist x y = 1 := by
      change dist (a⁻¹ • x) (a⁻¹ • y) = 1 at he
      simpa only [dist_eq_norm,← smul_sub,norm_smul] using he
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)] at hh
    have hxy : dist x y = a := by
      rw [← div_eq_inv_mul] at hh
      exact ((div_eq_iff ha.ne').mp hh).trans (one_mul a)
    have he' : x ∈ diameterEndpoints K := ⟨hx,y,hy,hxy⟩
    rw [← smul_sphere' (inv_ne_zero ha.ne')]
    exact ⟨x,hs he',rfl⟩
  obtain ⟨C,hC,hcov⟩ := compactCover_of_cospherical_unitEndpoints hL hdL.le hSL
  refine ⟨fun i => a • C i, fun i => ⟨(hC i).1.smul a,?_⟩, ?_⟩
  · rw [diam_smul₀,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_lt_mul_of_pos_left (hC i).2 ha).trans_eq (mul_one a)
  · rw [← smul_set_iUnion,hcov]
    change a • (a⁻¹ • K) = K
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

/-- Any bounded positive-diameter cospherical set in four dimensions has a
partition into at most five strictly smaller-diameter sets. -/
theorem strictPartition_of_bounded_cospherical {K : Set (Space 4)}
    {o : Space 4} {R : ℝ} (hK : Bornology.IsBounded K) (hpos : 0 < diam K)
    (hS : K ⊆ sphere o R) : StrictPartition K 5 := by
  have hcl : diam (closure K) = diam K := congrArg ENNReal.toReal (ediam_closure K)
  have hs : diameterEndpoints (closure K) ⊆ sphere o R :=
    (show diameterEndpoints (closure K) ⊆ closure K from fun _ hx => hx.1).trans
      (closure_minimal hS isClosed_sphere)
  obtain ⟨C,hC,hcov⟩ := compactCover_of_cospherical_diameterEndpoints hK.isCompact_closure
    (hcl.symm ▸ hpos) hs
  refine partition_of_strictCover (C := fun i => C i ∩ K)
    (fun i => (hC i).1.isBounded.subset inter_subset_left) ?_ ?_
  · intro i
    exact (diam_mono inter_subset_left (hC i).1.isBounded).trans_lt ((hC i).2.trans_eq hcl)
  · rw [← iUnion_inter,hcov,inter_eq_right.mpr subset_closure]

end BorsukFormal.Cospherical
