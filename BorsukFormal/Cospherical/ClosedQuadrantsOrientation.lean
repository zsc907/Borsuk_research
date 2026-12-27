module

public import BorsukFormal.Cospherical.ClosedQuadrants
public import BorsukFormal.ReservedCone
public import BorsukFormal.Orthants

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

def quadrantPositiveCoordinate (i : Fin 4) (j : Fin 2) : Bool :=
  if j = 0 then decide (i.val < 2) else decide (i.val % 2 = 0)

/-- The four closed coordinate quadrants. The first
two use a nonnegative first coordinate, and even indices use a nonnegative second. -/
def coordinateQuadrants : AcuteConeCover (Space 2) 4 where
  cone i := {x | ∀ j, if quadrantPositiveCoordinate i j then 0 ≤ x j else x j ≤ 0}
  closed i := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    cases h : quadrantPositiveCoordinate i j
    · simpa [h] using
        (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j) continuous_const)
    · simpa [h] using
        (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j))
  zero_mem i := by
    intro j
    cases quadrantPositiveCoordinate i j <;> simp
  smul_mem i t ht x hx := by
    intro j
    have hj := hx j
    cases h : quadrantPositiveCoordinate i j
    · simp only [h, Bool.false_eq_true, ite_false] at hj ⊢
      simpa only [PiLp.smul_apply, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos ht hj
    · simp only [h, ite_true] at hj ⊢
      simpa only [PiLp.smul_apply, smul_eq_mul] using mul_nonneg ht hj
  acute i x hx y hy := by
    rw [space_inner_eq_sum]
    apply Finset.sum_nonneg
    intro j _
    have hxj := hx j
    have hyj := hy j
    cases h : quadrantPositiveCoordinate i j
    · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [h] using hxj) (by simpa [h] using hyj)
    · exact mul_nonneg (by simpa [h] using hxj) (by simpa [h] using hyj)
  cover x := by
    by_cases hx : 0 ≤ x 0 <;> by_cases hy : 0 ≤ x 1
    · exact ⟨0, by intro j; fin_cases j <;> simpa [quadrantPositiveCoordinate]⟩
    · exact ⟨1, by intro j; fin_cases j <;> simp [quadrantPositiveCoordinate, hx, (le_of_not_ge hy)]⟩
    · exact ⟨2, by intro j; fin_cases j <;> simp [quadrantPositiveCoordinate, hy, (le_of_not_ge hx)]⟩
    · exact ⟨3, by intro j; fin_cases j <;> simp [quadrantPositiveCoordinate, (le_of_not_ge hx), (le_of_not_ge hy)]⟩

theorem mem_quadrant_zero (x : Space 2) :
    x ∈ coordinateQuadrants.cone 0 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  change (∀ j, if quadrantPositiveCoordinate 0 j then 0 ≤ x j else x j ≤ 0) ↔ _
  rw [Fin.forall_fin_two]
  simp [quadrantPositiveCoordinate]

theorem mem_quadrant_one (x : Space 2) :
    x ∈ coordinateQuadrants.cone 1 ↔ 0 ≤ x 0 ∧ x 1 ≤ 0 := by
  change (∀ j, if quadrantPositiveCoordinate 1 j then 0 ≤ x j else x j ≤ 0) ↔ _
  rw [Fin.forall_fin_two]
  simp [quadrantPositiveCoordinate]

theorem mem_quadrant_two (x : Space 2) :
    x ∈ coordinateQuadrants.cone 2 ↔ x 0 ≤ 0 ∧ 0 ≤ x 1 := by
  change (∀ j, if quadrantPositiveCoordinate 2 j then 0 ≤ x j else x j ≤ 0) ↔ _
  rw [Fin.forall_fin_two]
  simp [quadrantPositiveCoordinate]

theorem mem_quadrant_three (x : Space 2) :
    x ∈ coordinateQuadrants.cone 3 ↔ x 0 ≤ 0 ∧ x 1 ≤ 0 := by
  change (∀ j, if quadrantPositiveCoordinate 3 j then 0 ≤ x j else x j ≤ 0) ↔ _
  rw [Fin.forall_fin_two]
  simp [quadrantPositiveCoordinate]

set_option maxHeartbeats 1200000 in
private theorem isOpen_avoiding {P Q : Set (Space 2)} (hP : IsCompact P) (hQ : IsClosed Q) :
    IsOpen {g : Ortho 2 | ∀ x ∈ P, orthoIsometry g x ∉ Q} := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let Z : Set (Ortho 2 × P) := (fun p => orthoIsometry p.1 p.2.1) ⁻¹' Q
  have hc : Continuous fun p : Ortho 2 × P => orthoIsometry p.1 p.2.1 :=
    (continuous_orthoIsometry (d := 2)).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  have h := (isClosedMap_fst_of_compactSpace Z (hQ.preimage hc)).isOpen_compl
  convert h using 1
  ext g
  constructor
  · intro hg
    rintro ⟨⟨g',x⟩, hx, rfl⟩
    exact hg x x.2 hx
  · intro hg x hx hq
    exact hg ⟨(g, ⟨x,hx⟩), hq, rfl⟩

private theorem inner_two (x y : Space 2) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [space_inner_eq_sum, Fin.sum_univ_two]

private theorem two_coordinates_zero {x : Space 2} (h₀ : x 0 = 0) (h₁ : x 1 = 0) : x = 0 := by
  ext j
  fin_cases j
  · exact h₀
  · exact h₁

private theorem exists_two_avoiding_quadrants {A B : Set (Space 2)}
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hA : ∀ x ∈ A, ‖x‖ = 1)
    (hB : ∀ x ∈ B, ‖x‖ = 1) (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ ⟪a,b⟫) :
    ∃ f : Space 2 ≃ₗᵢ[ℝ] Space 2, ∃ i j : Fin 4, i ≠ j ∧
      Disjoint A ((coordinateQuadrants.pullback f).cone i) ∧
      Disjoint B ((coordinateQuadrants.pullback f).cone j) := by
  classical
  by_cases he : ∃ a ∈ A, ∃ b ∈ B, ⟪a,b⟫ = 0
  · obtain ⟨a,ha,b,hb,hab⟩ := he
    let d : Space 2 := WithLp.toLp 2 ![1,1]
    have hd : d ≠ 0 := by
      intro h
      have hh := congrArg (fun x : Space 2 => x 0) h
      norm_num [d] at hh
    let e := (‖d‖⁻¹ : ℝ) • d
    let f := ((ℝ ∙ (a-e))ᗮ.reflection)
    have he₁ : ‖e‖ = 1 := norm_smul_inv_norm hd
    have hf : f a = e := Submodule.reflection_sub ((hA a ha).trans he₁.symm)
    have ht : 0 < ‖d‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hd)
    have h₀ : f a 0 = ‖d‖⁻¹ := by simp [hf, e, d, PiLp.smul_apply]
    have h₁ : f a 1 = ‖d‖⁻¹ := by simp [hf, e, d, PiLp.smul_apply]
    have hb₀ : f b 0 + f b 1 = 0 := by
      have h := (f.inner_map_map a b).trans hab
      rw [inner_two, h₀, h₁, ← mul_add] at h
      exact (mul_eq_zero.mp h).resolve_left ht.ne'
    have hb₁ : f b 0 ≠ 0 := by
      intro h
      have hz := two_coordinates_zero (x := f b) h (by linarith only [hb₀,h])
      have hbn := (f.norm_map b).trans (hB b hb)
      rw [hz, norm_zero] at hbn
      norm_num at hbn
    have hneg : Disjoint B ((coordinateQuadrants.pullback f).cone 3) := by
      apply Set.disjoint_left.mpr
      intro x hx hxc
      obtain ⟨hx₀,hx₁⟩ := (mem_quadrant_three _).1 hxc
      have hh := hAB a ha x hx
      rw [← f.inner_map_map, inner_two, h₀, h₁, ← mul_add] at hh
      have hsum : 0 ≤ f x 0 + f x 1 := nonneg_of_mul_nonneg_right hh ht
      have hz := two_coordinates_zero (x := f x) (by linarith only [hx₀,hx₁,hsum])
        (by linarith only [hx₀,hx₁,hsum])
      have hxn := (f.norm_map x).trans (hB x hx)
      rw [hz, norm_zero] at hxn
      norm_num at hxn
    rcases lt_or_gt_of_ne hb₁ with hbneg | hbpos
    · refine ⟨f,1,3,by decide,Set.disjoint_left.mpr ?_,hneg⟩
      intro x hx hxc
      obtain ⟨hx₀,hx₁⟩ := (mem_quadrant_one _).1 hxc
      have hh := hAB x hx b hb
      rw [← f.inner_map_map, inner_two, show f b 1 = -(f b 0) by linarith only [hb₀],
        show f x 0 * f b 0 + f x 1 * -(f b 0) = -(f b 0) * (f x 1 - f x 0) by ring] at hh
      have hsum : 0 ≤ f x 1 - f x 0 := nonneg_of_mul_nonneg_right hh (neg_pos.mpr hbneg)
      have hz := two_coordinates_zero (x := f x) (by linarith only [hx₀,hx₁,hsum])
        (by linarith only [hx₀,hx₁,hsum])
      have hxn := (f.norm_map x).trans (hA x hx)
      rw [hz, norm_zero] at hxn
      norm_num at hxn
    · refine ⟨f,2,3,by decide,Set.disjoint_left.mpr ?_,hneg⟩
      intro x hx hxc
      obtain ⟨hx₀,hx₁⟩ := (mem_quadrant_two _).1 hxc
      have hh := hAB x hx b hb
      rw [← f.inner_map_map, inner_two, show f b 1 = -(f b 0) by linarith only [hb₀],
        show f x 0 * f b 0 + f x 1 * -(f b 0) = f b 0 * (f x 0 - f x 1) by ring] at hh
      have hsum : 0 ≤ f x 0 - f x 1 := nonneg_of_mul_nonneg_right hh hbpos
      have hz := two_coordinates_zero (x := f x) (by linarith only [hx₀,hx₁,hsum])
        (by linarith only [hx₀,hx₁,hsum])
      have hxn := (f.norm_map x).trans (hA x hx)
      rw [hz, norm_zero] at hxn
      norm_num at hxn
  · obtain ⟨a,ha⟩ := hAn
    obtain ⟨b,hb⟩ := hBn
    have hP : ∀ x ∈ A, ∀ y ∈ B, 0 < ⟪x,y⟫ := by
      intro x hx y hy
      exact lt_of_le_of_ne (hAB x hx y hy) fun h => he ⟨x,hx,y,hy,h.symm⟩
    let e : Space 2 := EuclideanSpace.single 0 1
    let f := ((ℝ ∙ (a-e))ᗮ.reflection)
    have hf : f a = e := Submodule.reflection_sub (by rw [hA a ha]; simp [e])
    have h₀ : f a 0 = 1 := by simp [hf,e]
    have h₁ : f a 1 = 0 := by simp [hf,e]
    have hx : ∀ x ∈ B, 0 < f x 0 := by
      intro x hx
      have h := hP a ha x hx
      rw [← f.inner_map_map, inner_two, h₀,h₁,one_mul,zero_mul,add_zero] at h
      exact h
    have h₂ : Disjoint B ((coordinateQuadrants.pullback f).cone 2) :=
      Set.disjoint_left.mpr fun x hx' hc => (hx x hx').not_ge ((mem_quadrant_two _).1 hc).1
    have h₃ : Disjoint B ((coordinateQuadrants.pullback f).cone 3) :=
      Set.disjoint_left.mpr fun x hx' hc => (hx x hx').not_ge ((mem_quadrant_three _).1 hc).1
    by_cases hby : 0 ≤ f b 1
    · refine ⟨f,3,2,by decide,Set.disjoint_left.mpr ?_,h₂⟩
      intro x hx' hc
      obtain ⟨hx₀,hx₁⟩ := (mem_quadrant_three _).1 hc
      have h := hP x hx' b hb
      rw [← f.inner_map_map, inner_two] at h
      exact h.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hx₀ (hx b hb).le)
        (mul_nonpos_of_nonpos_of_nonneg hx₁ hby))
    · refine ⟨f,2,3,by decide,Set.disjoint_left.mpr ?_,h₃⟩
      intro x hx' hc
      obtain ⟨hx₀,hx₁⟩ := (mem_quadrant_two _).1 hc
      have h := hP x hx' b hb
      rw [← f.inner_map_map, inner_two] at h
      exact h.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hx₀ (hx b hb).le)
        (mul_nonpos_of_nonneg_of_nonpos hx₁ (le_of_not_ge hby)))

namespace ChordSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {C : Chord E} {K : Set E} (S : ChordSphere C K)

include S

/-- Two distinct closed quadrants missing the indicated compact direction sets suffice. The
orientation is perturbed inside the open set preserving the two separations. -/
theorem compactCover_of_avoiding_closed_quadrants (f : C.axes.transverse ≃ₗᵢ[ℝ] Space 2)
    {i j : Fin 4} (hij : i ≠ j)
    (hA : Disjoint (closure (C.projectedNeighborDirections K)) ((coordinateQuadrants.pullback f).cone i))
    (hB : Disjoint (C.pureLimitDirections K) ((coordinateQuadrants.pullback f).cone j)) :
    CompactCover K 5 1 := by
  classical
  let A := f '' closure (C.projectedNeighborDirections K)
  let B := f '' C.pureLimitDirections K
  let O := {g : Ortho 2 | ∀ x ∈ A, orthoIsometry g x ∉ coordinateQuadrants.cone i} ∩
    {g : Ortho 2 | ∀ x ∈ B, orthoIsometry g x ∉ coordinateQuadrants.cone j}
  have hAo : IsCompact A := (isCompact_closed_projectedDirections
    (C := C) (UnitNeighbors K C.left)).image f.continuous
  have hBo : IsCompact B := (isCompact_pureLimitDirections (C := C) (K := K)).image f.continuous
  have hO : IsOpen O := (isOpen_avoiding hAo (coordinateQuadrants.closed i)).inter
    (isOpen_avoiding hBo (coordinateQuadrants.closed j))
  have hone : ∀ x : Space 2, orthoIsometry (1 : Ortho 2) x = x := by
    intro x
    change (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = x
    simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hOne : O.Nonempty := by
    refine ⟨1, ?_, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [hone]
      exact Set.disjoint_left.mp hA hx
    · rintro _ ⟨x,hx,rfl⟩
      rw [hone]
      exact Set.disjoint_left.mp hB hx
  let U (b : Bool) := f '' (if b then C.projectedDirections (equator C K) else C.pureLimitDirections K)
  let V (b : Bool) := f '' (if b then C.projectedDirections (commonNeighbors C K) else
    C.projectedNeighborDirections K)
  have huv : ∀ b, ∀ u ∈ U b, ∀ v ∈ V b, 0 ≤ ⟪u,v⟫ := by
    rintro b _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [f.inner_map_map]
    cases b
    · exact C.pureLimit_mixed_nonneg S.compact S.diameter u hu v hv
    · obtain ⟨x,hx,hxn,rfl⟩ : u ∈ C.projectedDirections (equator C K) := hu
      obtain ⟨y,hy,hyn,rfl⟩ : v ∈ C.projectedDirections (commonNeighbors C K) := hv
      rw [real_inner_smul_left, real_inner_smul_right]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (S.common_nonneg hx hy))
  obtain ⟨g,hg,hgO⟩ := exists_rotation_avoiding_orthogonal_pairs (by decide : 2 ≤ 2)
    U V coordinateQuadrants.cone huv coordinateQuadrants.acute hO hOne
  let G := coordinateQuadrants.pullback (f.trans (orthoIsometry g))
  have hAg : Disjoint (C.projectedNeighborDirections K) (G.cone i) := by
    exact Set.disjoint_left.mpr fun x hx => hg.1 (f x) ⟨x,subset_closure hx,rfl⟩
  have hBg : Disjoint (C.pureLimitDirections K) (G.cone j) := by
    exact Set.disjoint_left.mpr fun x hx => hg.2 (f x) ⟨x,hx,rfl⟩
  apply S.compactCover_of_avoiding_cones G ?_ hij hAg hBg
  refine ⟨?_,?_⟩
  · intro l u hu hui v hv hvi he
    exact hgO false l (f u) ⟨u,hu,rfl⟩ (f v) ⟨v,hv,rfl⟩
      ⟨(f.norm_map _).trans (norm_pureLimitDirection hu),
        (f.norm_map _).trans (C.norm_projectedDirection hv), (f.inner_map_map _ _).trans he⟩ ⟨hui,hvi⟩
  · intro l x hx hxi hxn y hy hyi hyn he
    let u : C.axes.transverse := (‖(C.coord x).w‖⁻¹ : ℝ) • (C.coord x).w
    let v : C.axes.transverse := (‖(C.coord y).w‖⁻¹ : ℝ) • (C.coord y).w
    have h : ⟪u,v⟫ = 0 := by
      change ⟪(‖(C.coord x).w‖⁻¹ : ℝ) • (C.coord x).w,
        (‖(C.coord y).w‖⁻¹ : ℝ) • (C.coord y).w⟫ = 0
      rw [real_inner_smul_left, real_inner_smul_right, he, mul_zero, mul_zero]
    exact hgO true l (f u) ⟨u,⟨x,hx,hxn,rfl⟩,rfl⟩ (f v) ⟨v,⟨y,hy,hyn,rfl⟩,rfl⟩
      ⟨(f.norm_map _).trans (norm_smul_inv_norm hxn),
        (f.norm_map _).trans (norm_smul_inv_norm hyn), (f.inner_map_map _ _).trans h⟩
      ⟨G.smul_mem l (by positivity) hxi, G.smul_mem l (by positivity) hyi⟩

/-- Nonempty neighbor and transverse secant directions guarantee a compact five-cover. -/
theorem compactCover_of_nonempty_transverse_directions (f : C.axes.transverse ≃ₗᵢ[ℝ] Space 2)
    (hA : (C.projectedNeighborDirections K).Nonempty) (hB : (C.pureLimitDirections K).Nonempty) :
    CompactCover K 5 1 := by
  let A := f '' closure (C.projectedNeighborDirections K)
  let B := f '' C.pureLimitDirections K
  have hAB : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ ⟪a,b⟫ := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [f.inner_map_map, real_inner_comm]
    have hclosed : IsClosed {x : C.axes.transverse | 0 ≤ ⟪b,x⟫} :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    exact closure_minimal (C.pureLimit_mixed_nonneg S.compact S.diameter b hb) hclosed ha
  have hAu : ∀ x ∈ A, ‖x‖ = 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [f.norm_map]
    have hsub : closure (C.projectedNeighborDirections K) ⊆ sphere (0 : C.axes.transverse) 1 :=
      closure_minimal (fun x hx => by
        simpa only [mem_sphere, dist_zero_right] using C.norm_projectedDirection hx) isClosed_sphere
    simpa only [mem_sphere, dist_zero_right] using hsub hx
  have hBu : ∀ x ∈ B, ‖x‖ = 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact (f.norm_map _).trans (norm_pureLimitDirection hx)
  obtain ⟨g,i,j,hij,hai,hbj⟩ := exists_two_avoiding_quadrants
    ((hA.mono subset_closure).image f) (hB.image f) hAu hBu hAB
  apply S.compactCover_of_avoiding_closed_quadrants (f.trans g) hij
  · exact Set.disjoint_left.mpr fun x hx h => Set.disjoint_left.mp hai ⟨x,hx,rfl⟩ h
  · exact Set.disjoint_left.mpr fun x hx h => Set.disjoint_left.mp hbj ⟨x,hx,rfl⟩ h

/-- If the secants have no pure transverse limit, only the neighbor directions need to
miss a closed quadrant. -/
theorem compactCover_of_no_transverse_secants (f : C.axes.transverse ≃ₗᵢ[ℝ] Space 2)
    {i : Fin 4} (hA : Disjoint (closure (C.projectedNeighborDirections K))
      ((coordinateQuadrants.pullback f).cone i)) (hB : C.pureLimitDirections K = ∅) :
    CompactCover K 5 1 := by
  obtain ⟨j, hji⟩ := exists_ne i
  exact S.compactCover_of_avoiding_closed_quadrants f hji.symm hA (by simp [hB])

end ChordSphere
end BorsukFormal.Cospherical
