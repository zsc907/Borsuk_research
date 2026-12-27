module

public import BorsukFormal.Cospherical.ClosedQuadrantsTransfer
public import BorsukFormal.ClosedRearrangement

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.ChordSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {C : Chord E} {K : Set E} (S : ChordSphere C K)
  (D : AcuteConeCover C.axes.transverse 4)

include S

private theorem axis_neighborhood {i : Fin 4} (hB : Disjoint (C.pureLimitDirections K) (D.cone i))
    {W : Set E} (hW : IsCompact W) (hWK : W ⊆ K)
    (hWedge : ∀ t ∈ axisNeighbors C K, ∀ z ∈ W, z ∈ conePoints C D i → UnitEdge t z → z = C.left) :
    ∃ V U : Set E, IsCompact V ∧ IsOpen U ∧ axisNeighbors C K ⊆ U ∧ U ∩ K ⊆ V ∧
      V ⊆ K ∧ C.left ∉ V ∧ diam V < 1 ∧
      ∀ x ∈ V, ∀ y ∈ W, y ≠ C.left → y ∈ conePoints C D i → ¬ UnitEdge x y := by
  classical
  by_cases hT : (axisNeighbors C K).Nonempty
  · obtain ⟨t, ht⟩ := hT
    have hev : ∀ᶠ n in atTop, ∀ x ∈ K ∩ closedBall t (transferRadius n),
        ∀ y ∈ W, y ≠ C.left → y ∈ conePoints C D i → ¬ UnitEdge x y := by
      by_contra! hbad
      rw [Filter.frequently_atTop] at hbad
      choose g hg X hX Y hY hYp hYi hXY using hbad
      obtain ⟨y, hy, x, hx, v, φ, hφ, hYlim, hXlim, hv⟩ := subseq_unitDisplacement hW S.compact
        (fun n => ⟨hY n, hYp n⟩) (fun n => (hX n).1)
      have hgφ : Tendsto (g ∘ φ) atTop atTop :=
        tendsto_atTop_mono (fun n => hg (φ n)) hφ.tendsto_atTop
      have hXt : Tendsto (X ∘ φ) atTop (𝓝 t) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hX (φ n)).2)
          (tendsto_transferRadius.comp hgφ)
      have hye : UnitEdge t y := tendsto_nhds_unique (hXt.dist hYlim)
        (tendsto_const_nhds.congr fun n => (hXY (φ n)).symm)
      have hyi : y ∈ conePoints C D i := (isClosed_conePoints D i).mem_of_tendsto hYlim
        (Eventually.of_forall fun n => hYi (φ n))
      have hp := hWedge t ht y hy hyi hye
      subst y
      have hYm (n : ℕ) : Y (φ n) ∈ K ∧ Y (φ n) ≠ C.left := ⟨hWK (hY (φ n)), hYp (φ n)⟩
      have horth := (unitDisplacement_limit_orthogonal S.compact.isBounded S.diameter S.left_mem
        ht.1.1.1 hYm (fun n => (hX (φ n)).1) (fun n => unitEdge_symm (hXY (φ n)))
        hYlim hXt hv).2
      have hV := S.transverse_of_tangent_axis ht (S.displacement_limit_tangent hYm hYlim hv) horth
      let u : C.axes.transverse := ⟨v, hV⟩
      have hu : u ∈ C.pureLimitDirections K := ⟨Y ∘ φ, hYm, hYlim, hv⟩
      exact Set.disjoint_left.mp hB hu (limit_mem_cone D i hV hv fun n => hYi (φ n))
    have hs : ∀ᶠ n in atTop, transferRadius n < (1/2 : ℝ) :=
      tendsto_transferRadius.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, hn, hr⟩ := (hev.and hs).exists
    let V := K ∩ closedBall t (transferRadius n)
    let U := ball t (transferRadius n)
    -- The ambient open ball is intersected with K only when applying it.
    have hpV : C.left ∉ V := by
      intro h
      have hd : dist C.left t ≤ transferRadius n := h.2
      rw [show dist C.left t = 1 from ht.1.1.2] at hd
      linarith only [hd, hr]
    have hV : IsCompact V := S.compact.inter_right isClosed_closedBall
    have hdiam : diam V < 1 := by
      apply compact_diam_lt_one hV inter_subset_left S.compact.isBounded S.diameter
      intro x hx y hy he
      have hxy := dist_triangle x t y
      rw [show dist x y = 1 from he, dist_comm t y] at hxy
      linarith only [hxy, (show dist x t ≤ transferRadius n from hx.2),
        (show dist y t ≤ transferRadius n from hy.2), hr]
    refine ⟨V, U, hV, isOpen_ball, ?_, fun _ h => ⟨h.2, ball_subset_closedBall h.1⟩,
      inter_subset_left, hpV, hdiam, hn⟩
    intro z hz
    rw [S.axisNeighbors_subsingleton hz ht]
    exact mem_ball_self (transferRadius_pos n)
  · have he : axisNeighbors C K = ∅ := not_nonempty_iff_eq_empty.mp hT
    refine ⟨∅, ∅, isCompact_empty, isOpen_empty, by simp [he], by simp, empty_subset _,
      by simp, by simp, ?_⟩
    simp

private theorem cover_after_transfer {i j : Fin 4} (hij : i ≠ j)
    (hA : Disjoint (C.projectedNeighborDirections K) (D.cone i))
    {ε : ℝ} (hε : 0 < ε)
    (hdiam : diam (nearSet K (reserved C K D j) ε) < 1)
    {U V : Set E} (hU : IsOpen U) (hV : IsCompact V)
    (hTU : axisNeighbors C K ⊆ U) (hUV : U ∩ K ⊆ V) (hVd : diam V < 1)
    (hpV : C.left ∉ V)
    (hVs : ∀ x ∈ V, ∀ y ∈ remainder C K (reserved C K D j) ε,
      y ≠ C.left → y ∈ conePoints C D j → ¬ UnitEdge x y)
    (hconflict : ∀ l x y, x ∈ remainder C K (reserved C K D j) ε →
      y ∈ remainder C K (reserved C K D j) ε → x ≠ C.left → y ≠ C.left →
      x ∈ conePoints C D l → y ∈ conePoints C D l → UnitEdge x y → x ∈ U ∨ y ∈ U) :
    CompactCover K 5 1 := by
  classical
  let T := reserved C K D j
  let M := remainder C K T ε
  let blocks (l : Fin 4) := ((M \ U) ∩ conePoints C D l) ∪ if l = j then V ∩ M else ∅
  have hM := S.compact_remainder T ε
  have hMK := remainder_subset (C := C) (K := K) T ε
  have hpM := S.left_mem_remainder D j ε
  have hqM := S.right_not_mem_remainder D j ε hε hdiam
  have hpc : C.left ∉ U := fun h => hpV (hUV ⟨h, S.left_mem⟩)
  have hbc (l : Fin 4) : IsCompact (blocks l) := by
    apply ((hM.diff hU).inter_right (isClosed_conePoints D l)).union
    by_cases h : l = j
    · rw [ite_eq_left h]
      exact hV.inter_right hM.isClosed
    · simp [h]
  have hbsub (l : Fin 4) : blocks l ⊆ M := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1.1
    · by_cases h : l = j
      · exact (show x ∈ V ∩ M from by simpa only [ite_eq_left h] using hx).2
      · simp [h] at hx
  have hcover : ⋃ l, blocks l = M := by
    apply Subset.antisymm (iUnion_subset hbsub)
    intro x hx
    by_cases hu : x ∈ U
    · exact mem_iUnion.mpr ⟨j, Or.inr (by simpa using
        (show x ∈ V ∩ M from ⟨hUV ⟨hu, hMK hx⟩, hx⟩))⟩
    · obtain ⟨l, hl⟩ := D.cover (C.coord x).w
      exact mem_iUnion.mpr ⟨l, Or.inl ⟨⟨hx, hu⟩, hl⟩⟩
  have hp : C.left ∈ blocks i := Or.inl ⟨⟨hpM, hpc⟩, by
    simpa [conePoints, ChordPoint.leftEndpoint] using D.zero_mem i⟩
  have hno : ∀ l x, x ∈ blocks l → ∀ y ∈ blocks l,
      x ≠ C.left → y ≠ C.left → ¬ UnitEdge x y := by
    intro l x hx y hy hxp hyp he
    have hVedge : ∀ a ∈ V, ∀ b ∈ V, ¬ UnitEdge a b := fun a ha b hb he =>
      hVd.not_ge ((show dist a b = 1 from he) ▸ dist_le_diam_of_mem hV.isBounded ha hb)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hconflict l x y hx.1.1 hy.1.1 hxp hyp hx.2 hy.2 he).elim hx.1.2 hy.1.2
    · by_cases hl : l = j
      · subst l
        have hy' : y ∈ V ∩ M := by simpa using hy
        exact hVs y hy'.1 x hx.1.1 hxp hx.2 (unitEdge_symm he)
      · simp [hl] at hy
    · by_cases hl : l = j
      · subst l
        have hx' : x ∈ V ∩ M := by simpa using hx
        exact hVs x hx'.1 y hy.1.1 hyp hy.2 he
      · simp [hl] at hx
    · by_cases hl : l = j
      · subst l
        have hx' : x ∈ V ∩ M := by simpa using hx
        have hy' : y ∈ V ∩ M := by simpa using hy
        exact hVedge x hx'.1 y hy'.1 he
      · simp [hl] at hx
  have hpno : ∀ y ∈ blocks i, ¬ UnitEdge C.left y := by
    intro y hy he
    have hy' : y ∈ (M \ U) ∩ conePoints C D i := by simpa [blocks, hij] using hy
    by_cases hn : (C.coord y).w = 0
    · have hyT : y ∈ axisNeighbors C K := ⟨⟨⟨hMK hy'.1.1, he⟩, hn⟩, fun h => hqM (h ▸ hy'.1.1)⟩
      exact hy'.1.2 (hTU hyT)
    · let w := (‖(C.coord y).w‖⁻¹ : ℝ) • (C.coord y).w
      have hw : w ∈ C.projectedNeighborDirections K := ⟨y, ⟨hMK hy'.1.1, he⟩, hn, rfl⟩
      exact Set.disjoint_left.mp hA hw (D.smul_mem i (by positivity) hy'.2)
  have hno₀ : ∀ x ∈ blocks i, ∀ y ∈ blocks i, ¬ UnitEdge x y := by
    intro x hx y hy he
    by_cases hxp : x = C.left
    · exact hpno y hy (hxp ▸ he)
    by_cases hyp : y = C.left
    · exact hpno x hx (hyp ▸ unitEdge_symm he)
    exact hno i x hx y hy hxp hyp he
  have hMcover : CompactCover M 4 1 := rearrange_at_point hM
    ((diam_mono hMK S.compact.isBounded).trans S.diameter) blocks hbc hbsub hcover hp hno₀ hno
  have hFH : K ⊆ C.lowerHalf K ∪ C.upperHalf K := by
    intro x hx
    exact (le_total (C.coord x).xi 0).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  exact closed_rearrangement_finish (B := transfer C K T ε)
    S.compact S.diameter (C.isCompact_lowerHalf S.compact)
    (S.compact.inter_right isClosed_cthickening) inter_subset_left inter_subset_left inter_subset_left
    hFH isOpen_thickening (fun _ h => ⟨h.2, thickening_subset_cthickening _ _ h.1⟩) hdiam
    (fun x hx y hy he => ⟨hx, y, hy, he⟩)
    (fun x hx y hy he => ⟨hx.1, le_of_eq (S.lower_edge hx hy he).1.2.symm⟩)
    hMcover (fun _ h => h.1)

/-- The compact closed-quadrant argument once the quadrant boundaries avoid the two
possible orthogonal pairs of transverse directions. -/
theorem compactCover_of_avoiding_cones (hD : AvoidsOrthogonalPairs C K D)
    {i j : Fin 4} (hij : i ≠ j)
    (hA : Disjoint (C.projectedNeighborDirections K) (D.cone i))
    (hB : Disjoint (C.pureLimitDirections K) (D.cone j)) : CompactCover K 5 1 := by
  classical
  let T := reserved C K D j
  have hA₀ := S.eventually_nearSet_strict D j hB
  have hB₀ := S.eventually_transfer_avoids D j hB
  by_cases hcommon : ∃ t ∈ axisNeighbors C K, UnitEdge t C.right
  · obtain ⟨t, ht, htq⟩ := hcommon
    have hKH := S.nonnegative_of_axis_common ht htq
    obtain ⟨n, hdiam, hav⟩ := (hA₀.and hB₀).exists
    let ε := transferRadius n
    let M := remainder C K T ε
    have hM := S.compact_remainder T ε
    have hMK := remainder_subset (C := C) (K := K) T ε
    have hMq := S.right_not_mem_remainder D j ε (transferRadius_pos n) hdiam
    have hMed t (ht : t ∈ axisNeighbors C K) z (hz : z ∈ M)
        (hzi : z ∈ conePoints C D j) (he : UnitEdge t z) : z = C.left := by
      by_contra hp
      have hzP := S.axis_edge_upper ht (hKH (hMK hz)) he
      rcases hz with h | h
      · exact h.2 (self_subset_thickening (transferRadius_pos n) T ⟨⟨hzP,hzi⟩,hp⟩)
      · exact hav z h hp hzi
    obtain ⟨V, U, hV, hU, hTU, hUV, _, hpV, hVd, hVs⟩ :=
      S.axis_neighborhood D hB hM hMK hMed
    apply S.cover_after_transfer D hij hA (transferRadius_pos n) hdiam hU hV hTU hUV hVd hpV hVs
    intro l x y hx hy hxp hyp hxl hyl he
    rcases S.upper_same_cone D hD (hKH (hMK hx)) (hKH (hMK hy)) hxl hyl hxp
      (fun h => hMq (h ▸ hx)) hyp (fun h => hMq (h ▸ hy)) he with h | h
    · exact Or.inr (hTU h.2)
    · exact Or.inl (hTU h.2)
  · have hHed t (ht : t ∈ axisNeighbors C K) z (hz : z ∈ C.upperHalf K)
        (_ : z ∈ conePoints C D j) (he : UnitEdge t z) : z = C.left := by
      by_contra hp
      exact hcommon ⟨t, ht, S.axis_edge_right ht hz hp he⟩
    obtain ⟨V, U, hV, hU, hTU, hUV, _, hpV, hVd, hVs⟩ :=
      S.axis_neighborhood D hB (C.isCompact_upperHalf S.compact) inter_subset_left hHed
    have hconf := S.eventually_conflicts_near_axis D hD j hB hU hTU
    obtain ⟨n, hdiam, hav, hc⟩ := (hA₀.and (hB₀.and hconf)).exists
    let ε := transferRadius n
    let M := remainder C K T ε
    have hMK := remainder_subset (C := C) (K := K) T ε
    have hMq := S.right_not_mem_remainder D j ε (transferRadius_pos n) hdiam
    have hVs' : ∀ x ∈ V, ∀ y ∈ M, y ≠ C.left → y ∈ conePoints C D j → ¬ UnitEdge x y := by
      intro x hx y hy hyp hyj he
      rcases hy with hy | hy
      · exact hVs x hx y hy.1 hyp hyj he
      · exact hav y hy hyp hyj
    apply S.cover_after_transfer D hij hA (transferRadius_pos n) hdiam hU hV hTU hUV hVd hpV hVs'
    intro l x y hx hy hxp hyp hxl hyl he
    have hxq : x ≠ C.right := fun h => hMq (h ▸ hx)
    have hyq : y ≠ C.right := fun h => hMq (h ▸ hy)
    have hxK := hMK hx
    have hyK := hMK hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rcases S.upper_same_cone D hD hx.1 hy.1 hxl hyl hxp hxq hyp hyq he with h | h
      · exact Or.inr (hTU h.2)
      · exact Or.inl (hTU h.2)
    · exact Or.inl (hc l y hy hyp x hxK hyl hxl (unitEdge_symm he))
    · exact Or.inr (hc l x hx hxp y hyK hxl hyl he)
    · exact Or.inr (hc l x hx hxp y hyK hxl hyl he)

end BorsukFormal.Cospherical.ChordSphere
