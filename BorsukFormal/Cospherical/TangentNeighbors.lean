module

public import BorsukFormal.Cospherical.MiddleAccumulation
import BorsukFormal.Cospherical.LargeRadiusSupport
import BorsukFormal.TransverseLimits
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.Compact

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace BorsukFormal.Cospherical.MiddleSphere

variable {K : Set (Space 4)} {s c : ℝ} (S : MiddleSphere K s c)

include S

theorem parameterSq_lt_one : c^2 < 1 := by
  nlinarith only [S.parameter_pos, S.parameter_le,
    mul_nonneg (sub_nonneg.mpr S.parameter_le) S.parameter_pos.le]

theorem shift_perp {p y : Space 4} (hp : p ∈ K) (hy : y ∈ unitNeighbors K p) :
    ⟪y+c • p,p⟫ = 0 := by
  have hi := (S.unitEdge_iff_inner hp hy.1).mp hy.2
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, S.normSq _ hp,
    real_inner_comm p y, hi]
  ring

theorem shift_normSq {p y : Space 4} (hp : p ∈ K) (hy : y ∈ unitNeighbors K p) :
    ‖y+c • p‖^2 = s*(1-c^2) := by
  have hi := (S.unitEdge_iff_inner hp hy.1).mp hy.2
  rw [norm_add_sq_real, S.normSq _ hy.1, real_inner_smul_right, real_inner_comm p y, hi,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, S.normSq _ hp]
  ring

theorem shift_ne_zero {p y : Space 4} (hp : p ∈ K) (hy : y ∈ unitNeighbors K p) :
    y+c • p ≠ 0 := by
  intro h
  have hpos := mul_pos S.radius_pos (sub_pos.mpr S.parameterSq_lt_one)
  have he := S.shift_normSq hp hy
  simp only [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  exact hpos.ne he

set_option maxHeartbeats 800000 in
/-- If the support function in the tangent plane is nonpositive in any
nonzero direction, some tangent supporting plane contains a neighbor. -/
theorem exists_tangent_support {p : Space 4} (hp : p ∈ K)
    (hne : (unitNeighbors K p).Nonempty) {v : Space 4} (hv : v ≠ 0) (hvp : ⟪v,p⟫ = 0)
    (hside : ∀ y ∈ unitNeighbors K p, ⟪v,y⟫ ≤ 0) :
    ∃ u ≠ 0, ⟪u,p⟫ = 0 ∧ ∃ q ∈ unitNeighbors K p, ⟪u,q⟫ = 0 ∧
      ∀ y ∈ unitNeighbors K p, ⟪u,y⟫ ≤ 0 := by
  let P : Submodule ℝ (Space 4) := (ℝ ∙ p)ᗮ
  have hp0 : p ≠ 0 := by
    intro h
    have hn := S.normSq p hp
    rw [h, norm_zero, zero_pow (by decide)] at hn
    linarith only [hn,S.radius_pos]
  let _ : Fact (Module.finrank ℝ (Space 4) = 3+1) := ⟨by simp [Space]⟩
  have hdim : Module.finrank ℝ P = 3 := Submodule.finrank_orthogonal_span_singleton hp0
  have hcon : IsPreconnected (sphere (0 : P) 1) :=
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by rw [hdim]; decide))
      _ (by norm_num)).isPreconnected
  let peak (u : P) := sSup ((fun y : Space 4 => ⟪(u : Space 4),y⟫) '' unitNeighbors K p)
  have hc := isCompact_unitNeighbors S.compact p
  have hcont : Continuous peak := hc.continuous_sSup
    ((continuous_subtype_val.comp continuous_fst).inner continuous_snd)
  have hmax (u : P) : ∃ y ∈ unitNeighbors K p, ⟪(u : Space 4),y⟫ = peak u ∧
      ∀ z ∈ unitNeighbors K p, ⟪(u : Space 4),z⟫ ≤ peak u := by
    obtain ⟨y,hy,he,hge⟩ := hc.exists_sSup_image_eq_and_ge hne
      (show ContinuousOn (fun z => ⟪(u : Space 4),z⟫) _ from
        (continuous_const.inner continuous_id).continuousOn)
    exact ⟨y,hy,he.symm,fun z hz => (hge z hz).trans_eq he.symm⟩
  let v₀ : P := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hvp⟩
  let v₁ : P := ‖v‖⁻¹ • v₀
  have hvn : ‖v₁‖ = 1 :=
    norm_smul_inv_norm (𝕜 := ℝ) (x := v₀) (fun h => hv (congrArg Subtype.val h))
  have hvneg : peak v₁ ≤ 0 := by
    obtain ⟨y,hy,hval,_⟩ := hmax v₁
    rw [← hval]
    change ⟪‖v‖⁻¹ • v,y⟫ ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hside y hy)
  obtain ⟨y,hy⟩ := hne
  let w := y+c • p
  let w₀ : P := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (S.shift_perp hp hy)⟩
  let w₁ : P := ‖w‖⁻¹ • w₀
  have hwn : ‖w₁‖ = 1 :=
    norm_smul_inv_norm (𝕜 := ℝ) (x := w₀)
      (fun h => S.shift_ne_zero hp hy (congrArg Subtype.val h))
  have hwpos : 0 < peak w₁ := by
    have hinner : ⟪w,y⟫ = ‖w‖^2 := by
      have he := S.shift_perp hp hy
      rw [← real_inner_self_eq_norm_sq, show w = y+c • p from rfl, inner_add_right,
        real_inner_smul_right, he, mul_zero, add_zero]
    obtain ⟨_,_,_,hge⟩ := hmax w₁
    refine lt_of_lt_of_le ?_ (hge y hy)
    change 0 < ⟪‖w‖⁻¹ • w,y⟫
    rw [real_inner_smul_left, hinner]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (S.shift_ne_zero hp hy)))
      (pow_pos (norm_pos_iff.mpr (S.shift_ne_zero hp hy)) _)
  have hvS : v₁ ∈ sphere (0:P) 1 := mem_sphere_zero_iff_norm.mpr hvn
  have hwS : w₁ ∈ sphere (0:P) 1 := mem_sphere_zero_iff_norm.mpr hwn
  obtain ⟨u,hu,hu₀⟩ := hcon.intermediate_value hvS hwS hcont.continuousOn
    (show (0:ℝ) ∈ Icc (peak v₁) (peak w₁) from ⟨hvneg,hwpos.le⟩)
  have hun : ‖(u : Space 4)‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  obtain ⟨q,hq,hval,hge⟩ := hmax u
  refine ⟨u, fun he => by rw [he,norm_zero] at hun; norm_num at hun,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2,
    q,hq,hval.trans hu₀, fun z hz => (hge z hz).trans_eq hu₀⟩

theorem balanced_of_positive_tangent_support {p : Space 4} (hp : p ∈ K)
    (hne : (unitNeighbors K p).Nonempty)
    (hpos : ∀ u : Space 4, u ≠ 0 → ⟪u,p⟫ = 0 → ∃ y ∈ unitNeighbors K p, 0 < ⟪u,y⟫) :
    balancedAt K c p := by
  let Z := (fun y => y + c • p) '' unitNeighbors K p
  have hZ : IsCompact Z := (isCompact_unitNeighbors S.compact p).image (continuous_id.add continuous_const)
  obtain ⟨m,hm,h⟩ := closest_support hZ (hne.image _)
  have hm0 : m = 0 := by
    by_contra hne'
    let P : Submodule ℝ (Space 4) := (ℝ ∙ p)ᗮ
    have hP : Z ⊆ P := by
      rintro _ ⟨y,hy,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (S.shift_perp hp hy)
    have hmP : m ∈ P := convexHull_min hP P.convex hm
    have hmp : ⟪m,p⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmP
    obtain ⟨y,hy,hypos⟩ := hpos (-m) (neg_ne_zero.mpr hne') (by rw [inner_neg_left,hmp,neg_zero])
    have hyge := h (y+c • p) (mem_image_of_mem _ hy)
    rw [inner_add_right, real_inner_smul_right, hmp, mul_zero, add_zero] at hyge
    rw [inner_neg_left] at hypos
    linarith only [hypos, hyge, sq_nonneg ‖m‖]
  change (-c) • p ∈ convexHull ℝ (unitNeighbors K p)
  have hZeq : Z = unitNeighbors K p + {c • p} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mem_add.mpr ⟨y,hy,_,mem_singleton _,rfl⟩
    · intro hx
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
      rw [mem_singleton_iff] at hz
      exact ⟨y,hy,by rw [hz]⟩
  rw [hm0, hZeq, convexHull_add, convexHull_singleton] at hm
  obtain ⟨y,hy,z,hz,he⟩ := mem_add.mp hm
  rw [mem_singleton_iff] at hz
  rw [hz, add_eq_zero_iff_eq_neg] at he
  simpa only [he, neg_smul] using hy

theorem isolated_of_positive_tangent_support {p : Space 4} (hp : p ∈ K)
    (hpos : ∀ u : Space 4, u ≠ 0 → ⟪u,p⟫ = 0 → ∃ y ∈ unitNeighbors K p, 0 < ⟪u,y⟫) :
    p ∉ derivedSet K := by
  intro hp'
  have hcl : p ∈ closure (K \ {p}) :=
    mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hp')
  obtain ⟨X,hX,hXp⟩ := mem_closure_iff_seq_limit.mp hcl
  have hx (n : ℕ) : X n ∈ K ∧ X n ≠ p := ⟨(hX n).1, (hX n).2⟩
  have hu (n : ℕ) : unitDisplacement p (X n) ∈ sphere (0 : Space 4) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_unitDisplacement (hx n).2)
  obtain ⟨v,hv,φ,hφ,hl⟩ := (isCompact_sphere (0 : Space 4) 1).tendsto_subseq hu
  have hvn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have hφp := hXp.comp hφ.tendsto_atTop
  have hdv (n : ℕ) : 2*⟪unitDisplacement p (X n),p⟫ = -‖X n-p‖ := by
    have he := S.normSq _ (hx n).1
    rw [show X n = (X n-p)+p by abel, norm_add_sq_real, S.normSq _ hp] at he
    change 2*⟪‖X n-p‖⁻¹ • (X n-p),p⟫ = -‖X n-p‖
    rw [real_inner_smul_left]
    have hne : ‖X n-p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n).2)
    field_simp
    nlinarith only [he]
  have hvp : ⟪v,p⟫ = 0 := by
    have hL : Tendsto (fun n => 2*⟪unitDisplacement p (X (φ n)),p⟫) atTop
        (𝓝 (2*⟪v,p⟫)) := tendsto_const_nhds.mul (hl.inner tendsto_const_nhds)
    have hR : Tendsto (fun n => -‖X (φ n)-p‖) atTop (𝓝 (0:ℝ)) := by
      have hconst : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
      simpa only [sub_self,norm_zero,neg_zero,Function.comp_apply] using (hφp.sub hconst).norm.neg
    have h := tendsto_nhds_unique hL (hR.congr fun n => (hdv (φ n)).symm)
    linarith only [h]
  have hv0 : v ≠ 0 := fun h => by rw [h,norm_zero] at hvn; norm_num at hvn
  obtain ⟨y,hy,hypos⟩ := hpos (-v) (neg_ne_zero.mpr hv0) (by rw [inner_neg_left,hvp,neg_zero])
  have hL : Tendsto (fun n => 2*⟪unitDisplacement p (X (φ n)),y-p⟫) atTop
      (𝓝 (2*⟪v,y-p⟫)) := tendsto_const_nhds.mul (hl.inner tendsto_const_nhds)
  have hn : 0 ≤ 2*⟪v,y-p⟫ := ge_of_tendsto' hL fun n =>
    (norm_nonneg _).trans (unitDisplacement_inner_lower (hx (φ n)).2 hy.2
      ((dist_le_diam_of_mem S.compact.isBounded (hx (φ n)).1 hy.1).trans S.diam_le))
  rw [inner_sub_right,hvp,sub_zero] at hn
  rw [inner_neg_left] at hypos
  linarith only [hypos,hn]

end BorsukFormal.Cospherical.MiddleSphere
