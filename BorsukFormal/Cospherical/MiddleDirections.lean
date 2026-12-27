module

public import BorsukFormal.Cospherical.TangentNeighbors
public import BorsukFormal.Cospherical.ClosedQuadrantsGeometry
import BorsukFormal.TransverseLimits
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import BorsukFormal.Cospherical.DegreeDensityExtension
import BorsukFormal.Cospherical.DegreeDensity
import BorsukFormal.Cospherical.MiddlePlanarOrientation

@[expose] public section

section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.MiddleSphere

variable {K : Set (Space 4)} {s c : ℝ} (S : MiddleSphere K s c)

include S

theorem exists_chord {p q : Space 4} (hp : p ∈ K) (hq : q ∈ unitNeighbors K p) :
    ∃ C : Chord (Space 4), C.left = p ∧ C.right = q ∧ ChordSphere C K := by
  have hs₁ : 1/4 < s := by
    have h := mul_le_mul_of_nonneg_right S.parameter_le S.radius_pos.le
    linarith only [h,S.parameter_eq]
  have hs₂ : s < 1/2 := by
    have h := mul_pos S.parameter_pos S.radius_pos
    linarith only [h,S.parameter_eq]
  exact exists_chordSphere (by simp [Space]) S.compact S.diam_le hs₁ hs₂ S.normSq hp hq.1 hq.2

omit S in
theorem mem_transverse_of_endpoint_inner_zero {C : Chord (Space 4)} (T : ChordSphere C K)
    {u : Space 4} (hp : ⟪u,C.left⟫ = 0) (hq : ⟪u,C.right⟫ = 0) :
    u ∈ C.axes.transverse := by
  simp only [Chord.left, Chord.right, Chord.midpoint, T.midpoint_height, zero_smul, add_zero,
    inner_add_right, inner_sub_right, real_inner_smul_right] at hp hq
  have he : C.β * ⟪u,C.axes.e⟫ = 0 := by linarith only [hp,hq]
  have hn : ⟪u,C.axes.n⟫ = 0 := by linarith only [hp,hq]
  refine C.axes.mem_transverse.mpr ⟨?_,?_⟩
  · rw [← real_inner_comm C.axes.e u]
    exact (mul_eq_zero.mp he).resolve_left T.beta_pos.ne'
  · rw [← real_inner_comm C.axes.n u]
    exact hn

omit S in
theorem mem_chordPlane_of_coord_zero {C : Chord (Space 4)} {y : Space 4}
    (hw : (C.coord y).w = 0) : y ∈ C.axes.plane := by
  have he : C.axes.e ∈ C.axes.plane := Submodule.subset_span (mem_insert _ _)
  have hn : C.axes.n ∈ C.axes.plane := Submodule.subset_span
    (mem_insert_of_mem _ (mem_singleton _))
  have hm : C.midpoint ∈ C.axes.plane :=
    C.axes.plane.add_mem (C.axes.plane.smul_mem _ he) (C.axes.plane.smul_mem _ hn)
  have hsub : y-C.midpoint ∈ C.axes.plane := by
    rw [← C.axes.assemble_coord C.midpoint y]
    change C.axes.assemble (C.coord y) ∈ C.axes.plane
    rw [ChordAxes.assemble, hw, Submodule.coe_zero, add_zero]
    exact C.axes.plane.add_mem (C.axes.plane.smul_mem _ he) (C.axes.plane.smul_mem _ hn)
  simpa only [sub_add_cancel] using C.axes.plane.add_mem hsub hm

theorem shift_eq_or_eq_neg_of_coord_zero {C : Chord (Space 4)} (T : ChordSphere C K)
    {y : Space 4} (hy : y ∈ unitNeighbors K C.left) (hw : (C.coord y).w = 0) :
    y = C.right ∨ y+c • C.left = -(C.right+c • C.left) := by
  let P := C.axes.plane
  have hP' := P.finrank_add_finrank_orthogonal
  have hT := C.axes.finrank_transverse
  have hP : Module.finrank ℝ P = 2 := by
    change Module.finrank ℝ P + Module.finrank ℝ C.axes.transverse =
      Module.finrank ℝ (Space 4) at hP'
    have h4 : Module.finrank ℝ (Space 4) = 4 := by simp [Space]
    rw [h4] at hP' hT
    omega
  let p : P := ⟨C.left,mem_chordPlane_of_coord_zero (by simp [C.coord_left,ChordPoint.leftEndpoint])⟩
  let q : P := ⟨C.right,mem_chordPlane_of_coord_zero (by simp [C.coord_right,ChordPoint.rightEndpoint])⟩
  let z : P := ⟨y,mem_chordPlane_of_coord_zero hw⟩
  have hp0 : p ≠ 0 := by
    intro hp'
    have hp'' : C.left = 0 := congrArg Subtype.val hp'
    have h := S.normSq _ T.left_mem
    rw [hp'', norm_zero] at h
    nlinarith only [h,S.radius_pos]
  let V : Submodule ℝ P := (ℝ ∙ p)ᗮ
  let _ : Fact (Module.finrank ℝ P = 1+1) := ⟨hP⟩
  have hV : Module.finrank ℝ V = 1 := Submodule.finrank_orthogonal_span_singleton hp0
  have hq : C.right ∈ unitNeighbors K C.left := ⟨T.right_mem,C.unitEdge_endpoints⟩
  have hqV : q+c • p ∈ V :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (S.shift_perp T.left_mem hq)
  have hzV : z+c • p ∈ V :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (S.shift_perp T.left_mem hy)
  have hq0 : q+c • p ≠ 0 := fun he =>
    S.shift_ne_zero T.left_mem hq (congrArg Subtype.val he)
  have hVspan := eq_span_singleton_of_mem_of_finrank_eq_one hV hqV hq0
  rw [hVspan, Submodule.mem_span_singleton] at hzV
  obtain ⟨t,ht⟩ := hzV
  have ht' : t • (C.right+c • C.left) = y+c • C.left := congrArg Subtype.val ht
  have hn := congrArg (fun x : Space 4 => ‖x‖^2) ht'
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    S.shift_normSq T.left_mem hq, S.shift_normSq T.left_mem hy] at hn
  have hpos := mul_pos S.radius_pos (sub_pos.mpr S.parameterSq_lt_one)
  have ht2 : t^2 = 1 := (mul_right_cancel₀ hpos.ne') (hn.trans (one_mul _).symm)
  have hfact : (t-1)*(t+1) = 0 := by nlinarith only [ht2]
  rcases mul_eq_zero.mp hfact with h | h
  · have ht1 := sub_eq_zero.mp h
    rw [ht1,one_smul] at ht'
    exact Or.inl (add_right_cancel ht'.symm)
  · have htn : t = -1 := by linarith only [h]
    rw [htn,neg_one_smul] at ht'
    exact Or.inr ht'.symm

theorem opposite_of_projectedNeighbors_empty {C : Chord (Space 4)} (T : ChordSphere C K)
    (hA : C.projectedNeighborDirections K = ∅)
    (hmulti : (unitNeighbors K C.left).Nontrivial) :
    OppositeNeighbors K c C.left := by
  have hw {y : Space 4} (hy : y ∈ unitNeighbors K C.left) : (C.coord y).w = 0 := by
    by_contra hne
    have ha : ‖(C.coord y).w‖⁻¹ • (C.coord y).w ∈ C.projectedNeighborDirections K :=
      ⟨y,hy,hne,rfl⟩
    rw [hA] at ha
    exact notMem_empty _ ha
  let q := C.right
  have hq : q ∈ unitNeighbors K C.left := ⟨T.right_mem,C.unitEdge_endpoints⟩
  obtain ⟨a,ha,haq⟩ : ∃ a ∈ unitNeighbors K C.left, a ≠ q := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hmulti
    by_cases h : x = q
    · exact ⟨y,hy,fun h' => hxy (h.trans h'.symm)⟩
    · exact ⟨x,hx,h⟩
  have ha' := (S.shift_eq_or_eq_neg_of_coord_zero T ha (hw ha)).resolve_left haq
  refine ⟨a,q,haq,subset_antisymm ?_ (pair_subset ha hq),?_⟩
  · intro y hy
    rcases S.shift_eq_or_eq_neg_of_coord_zero T hy (hw hy) with he | he
    · exact Or.inr he
    · exact Or.inl (add_right_cancel (he.trans ha'.symm))
  · have h := congrArg (fun x : Space 4 => x-c • C.left) ha'
    change (a+c • C.left)-c • C.left =
      -(q+c • C.left)-c • C.left at h
    calc
      a+q = ((a+c • C.left)-c • C.left)+q := by abel
      _ = (-(q+c • C.left)-c • C.left)+q := by rw [h]
      _ = (-2*c) • C.left := by module

omit S in
theorem pureLimitDirections_empty_of_isolated {p : Space 4} {C : Chord (Space 4)}
    (hl : C.left = p) (hp : p ∉ derivedSet K) : C.pureLimitDirections K = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨X,hX,hXp,_⟩
  apply hp
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt, ← hl]
  exact mem_closure_iff_seq_limit.mpr ⟨X,fun n => ⟨(hX n).1,(hX n).2⟩,hXp⟩

end BorsukFormal.Cospherical.MiddleSphere

end

section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.MiddleSphere

theorem transverse_finrank (C : Chord (Space 4)) :
    Module.finrank ℝ C.axes.transverse = 2 := by
  rw [C.axes.finrank_transverse]
  simp [Space]

theorem nonempty_transverse_isometry (C : Chord (Space 4)) :
    Nonempty (C.axes.transverse ≃ₗᵢ[ℝ] Space 2) := by
  rw [← transverse_finrank C]
  exact ⟨(stdOrthonormalBasis ℝ C.axes.transverse).repr⟩

theorem zero_not_mem_closed_projectedNeighbors {K : Set (Space 4)} (C : Chord (Space 4)) :
    0 ∉ closure (C.projectedNeighborDirections K) := by
  have hsub : closure (C.projectedNeighborDirections K) ⊆
      sphere (0 : C.axes.transverse) 1 := closure_minimal
        (fun _ h => mem_sphere_zero_iff_norm.mpr (C.norm_projectedDirection h)) isClosed_sphere
  exact fun h => by simpa using hsub h

theorem inner_projectedNeighbors_nonpos {K : Set (Space 4)} {C : Chord (Space 4)}
    (u : C.axes.transverse)
    (hside : ∀ y ∈ unitNeighbors K C.left, ⟪(u : Space 4),y⟫ ≤ 0) :
    ∀ w ∈ C.projectedNeighborDirections K, ⟪u,w⟫ ≤ 0 := by
  rintro _ ⟨y,hy,_,rfl⟩
  rw [real_inner_smul_right, ← C.inner_transverse_delta, inner_sub_right]
  have hleft : ⟪(u : Space 4),C.left⟫ = 0 := by
    obtain ⟨he,hn⟩ := C.axes.mem_transverse.mp u.2
    rw [real_inner_comm (u : Space 4) C.axes.e] at he
    rw [real_inner_comm (u : Space 4) C.axes.n] at hn
    simp [Chord.left, Chord.midpoint, inner_add_right, inner_sub_right,
      real_inner_smul_right,he,hn]
  rw [hleft,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hside y hy)

theorem balanced_of_oppositeNeighbors {K : Set (Space 4)} {c : ℝ} {p : Space 4}
    (h : OppositeNeighbors K c p) : balancedAt K c p := by
  obtain ⟨a,b,_,hN,hsum⟩ := h
  change (-c) • p ∈ convexHull ℝ (unitNeighbors K p)
  rw [hN, convexHull_pair, segment_eq_image]
  refine ⟨1/2,by norm_num,?_⟩
  change (1-1/2 : ℝ) • a + (1/2 : ℝ) • b = (-c) • p
  rw [show (1-1/2:ℝ) = 1/2 by norm_num, ← smul_add, hsum, smul_smul]
  congr 1
  ring

variable {K : Set (Space 4)} {s c : ℝ} (S : MiddleSphere K s c)

include S

theorem nontrivial_neighbors_of_balanced {p : Space 4} (hp : p ∈ K)
    (h : balancedAt K c p) : (unitNeighbors K p).Nontrivial := by
  have hne : (unitNeighbors K p).Nonempty := by
    rcases (unitNeighbors K p).eq_empty_or_nonempty with he | hn
    · change (-c) • p ∈ convexHull ℝ (unitNeighbors K p) at h
      rw [he,convexHull_empty] at h
      exact (notMem_empty _ h).elim
    · exact hn
  by_contra hn
  obtain ⟨a,ha⟩ := hne
  have he : unitNeighbors K p = {a} := by
    refine subset_antisymm (fun y hy => mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr ha)
    by_contra hya
    exact hn ⟨y,hy,a,ha,hya⟩
  change (-c) • p ∈ convexHull ℝ (unitNeighbors K p) at h
  rw [he,convexHull_singleton,mem_singleton_iff] at h
  exact S.norm_center_ne hp ha.1 h

theorem positive_tangent_support_of_no_cover (hbad : ¬ CompactCover K 5 1)
    {p : Space 4} (hp : p ∈ K) (hmulti : (unitNeighbors K p).Nontrivial)
    (hopp : ¬ OppositeNeighbors K c p) :
    ∀ v : Space 4, v ≠ 0 → ⟪v,p⟫ = 0 → ∃ y ∈ unitNeighbors K p, 0 < ⟪v,y⟫ := by
  intro v hv hvp
  by_contra hn
  have hside (y) (hy : y ∈ unitNeighbors K p) : ⟪v,y⟫ ≤ 0 :=
    le_of_not_gt (fun h => hn ⟨y,hy,h⟩)
  obtain ⟨u,hu,hup,q,hq,huq,hside⟩ := S.exists_tangent_support hp hmulti.nonempty hv hvp hside
  obtain ⟨C,hl,hr,T⟩ := S.exists_chord hp hq
  obtain ⟨f⟩ := nonempty_transverse_isometry C
  have hA : (C.projectedNeighborDirections K).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    exact hopp (hl ▸ S.opposite_of_projectedNeighbors_empty T he (hl.symm ▸ hmulti))
  have hB : C.pureLimitDirections K = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun hb =>
      hbad (T.compactCover_of_nonempty_transverse_directions f hA hb)
  let u' : C.axes.transverse := ⟨u,mem_transverse_of_endpoint_inner_zero T
    (hl.symm ▸ hup) (hr.symm ▸ huq)⟩
  have hu' : u' ≠ 0 := fun h => hu (congrArg Subtype.val h)
  have hinner := inner_projectedNeighbors_nonpos u' (hl.symm ▸ hside)
  obtain ⟨g,i,hi⟩ := exists_quadrant_avoiding_weak_halfspace (transverse_finrank C)
    (zero_not_mem_closed_projectedNeighbors (K := K) C) hu' hinner
  exact hbad (T.compactCover_of_no_transverse_secants g hi hB)

theorem balanced_and_opposite_for_derived (hbad : ¬ CompactCover K 5 1)
    (hdense : closure (multiUnitEndpoints K) = K) :
    (∀ p ∈ K, balancedAt K c p) ∧ (∀ p ∈ derivedSet K, OppositeNeighbors K c p) := by
  have hclosed := isClosed_balancedAt S.compact S.compact c
  have hbal : ∀ p ∈ K, balancedAt K c p := by
    suffices h : K ⊆ {p ∈ K | balancedAt K c p} from fun p hp => (h hp).2
    refine hdense.ge.trans (closure_minimal ?_ hclosed)
    rintro p ⟨hp,a,ha,b,hb,hab,hpa,hpb⟩
    refine ⟨hp,?_⟩
    by_cases h : OppositeNeighbors K c p
    · exact balanced_of_oppositeNeighbors h
    · have hn : (unitNeighbors K p).Nontrivial := ⟨a,⟨ha,hpa⟩,b,⟨hb,hpb⟩,hab⟩
      exact S.balanced_of_positive_tangent_support hp hn.nonempty
        (S.positive_tangent_support_of_no_cover hbad hp hn h)
  refine ⟨hbal,fun p hp => ?_⟩
  by_contra h
  have hpK := S.nonisolated_mem hp
  exact S.isolated_of_positive_tangent_support hpK
    (S.positive_tangent_support_of_no_cover hbad hpK
      (S.nontrivial_neighbors_of_balanced hpK (hbal p hpK)) h) hp

end BorsukFormal.Cospherical.MiddleSphere

end
