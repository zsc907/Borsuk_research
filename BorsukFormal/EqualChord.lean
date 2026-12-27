module

public import BorsukFormal.ExceptionalDirections
public import BorsukFormal.ClosedRearrangement

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E]

namespace Chord

variable (C : Chord E)

/-- Lemma 3, equal-radius branch. -/
theorem equal_cover {K A : Set E} (hK : IsCompact K) (hd : diam K ≤ 1)
    (hA : IsCompact A) (hAK : A ⊆ K) (hp : C.left ∈ A) (hq : C.right ∈ A)
    (hh : C.h = 0) (hb : 4 * C.β ^ 2 < 1)
    (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h)
    (hrank : Submodule.span ℝ (NeighborDirections K C.left) ≠ ⊤)
    (hnormal : ¬ OuterNormal K C.left C.left)
    {k N : ℕ} (hk : 2 ≤ k) (f : C.axes.transverse ≃ₗᵢ[ℝ] Space k) (D : AcuteConeCover (Space k) N) :
    CompactCover A (N + 1) 1 := by
  classical
  have hAd : diam A ≤ 1 := (diam_mono hAK hK.isBounded).trans hd
  have hβ := C.beta_pos_of_not_normal hK.isBounded hd (hAK hq) hh hnormal
  let T := C.planarNeighbors A
  have hT : IsCompact T := C.isCompact_planarNeighbors hA
  have hqT : C.right ∈ T := C.right_mem_planarNeighbors hq
  have ha : ∀ y ∈ T, (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2) :=
    fun _ hy => C.planar_neighbor_angle hK.isBounded hd hAK (hAK hq) hh hβ hnormal hCut hy
  have hTO : T ⊆ C.planarNeighborhood C.β := C.planarNeighbors_subset_neighborhood hβ hb hh hCut ha
  have hTd : diam T < 1 := C.planar_neighbors_shrink hA hAd hh hβ hb hCut ha
  obtain ⟨i₀, _⟩ := D.cover 0
  let U : Fin 2 → Set C.axes.transverse :=
    ![C.projectedDirections (C.firstExceptional A), C.pureLimitDirections A]
  let V : Fin 2 → Set C.axes.transverse :=
    ![C.projectedDirections (C.secondExceptional A), C.projectedNeighborDirections A]
  have hmixed (i : Fin 2) : ∀ u ∈ U i, ∀ v ∈ V i, 0 ≤ ⟪u, v⟫ := by
    fin_cases i
    · exact C.firstSecond_mixed_nonneg hA.isBounded hAd
    · exact C.pureLimit_mixed_nonneg hA hAd
  obtain ⟨G, hreserve, havoid⟩ := D.exists_oriented_via hk f i₀
    (fun _ hw => C.norm_projectedDirection hw)
    (C.projectedNeighbors_hemisphere hAK (hAK hq) hh hβ hCut hrank) U V hmixed
  have htransfer := C.eventually_transferred_no_edge hA hAd hp hh hβ hCut ha hTO G
    (fun i u hu v hv hu' hv' huv => havoid 1 i u hu v hv ⟨hu', hv', huv⟩)
  have hsmall : ∀ᶠ n in atTop, transferRadius n < (1 - diam T) / 2 :=
    tendsto_transferRadius.eventually (gt_mem_nhds (by linarith only [hTd]))
  obtain ⟨n, hno, hn⟩ := (htransfer.and hsmall).exists
  let ε := transferRadius n
  have hε : 0 < ε := transferRadius_pos n
  let Q := C.transferZone A ε
  let B := C.transferred A ε
  let O := thickening ε T
  have hQ : IsCompact Q := C.isCompact_transferZone hA ε
  have hB : IsCompact B := C.isCompact_transferred hA ε
  have hTQ : T ⊆ Q := fun x hx => ⟨hx.1.1, self_subset_cthickening T hx⟩
  have hOQ : O ∩ A ⊆ Q := fun x hx => ⟨hx.2, thickening_subset_cthickening _ _ hx.1⟩
  have hQd : diam Q < 1 := by
    have hdQ := (diam_mono (show Q ⊆ cthickening ε T from inter_subset_right)
      hT.isBounded.cthickening).trans (diam_cthickening_le T hε.le)
    change ε < (1 - diam T) / 2 at hn
    linarith only [hdQ, hn]
  have hBT : Disjoint B T := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨_, y, hy, he⟩ hx
    have h := dist_le_diam_of_mem hQ.isBounded (hTQ hx) hy
    change dist x y = 1 at he
    linarith only [h, hQd, he]
  have hpB : C.left ∈ B := by
    refine ⟨⟨hp, ?_⟩, C.right, hTQ hqT, C.unitEdge_endpoints⟩
    simp [C.coord_left, ChordPoint.leftEndpoint]
  let P (i : Fin N) : Set E := (fun x => (C.coord x).w) ⁻¹' G.cone i
  refine closed_rearrangement hA hAd (C.isCompact_lowerHalf hA) (C.isCompact_upperHalf hA) hQ hB
    inter_subset_left inter_subset_left inter_subset_left (fun _ h => h.1) ?_
    isOpen_thickening (self_subset_thickening hε _) hOQ hBT hQd (fun x hx y hy he => ⟨hx, y, hy, he⟩)
    ?_ P (fun i => (G.closed i).preimage (C.axes.continuous_w C.midpoint)) ?_ (i₀ := i₀) hpB ?_ ?_ ?_ hno
  · intro x hx
    rcases le_total (C.coord x).xi 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro x ⟨hx, hxf⟩ y ⟨hy, hyf⟩ he
    have hb₁ := ChordPoint.nonpos_normSq_le C.β_nonneg C.h_nonneg (hCut x hx) hxf
    have hb₂ := ChordPoint.nonpos_normSq_le C.β_nonneg C.h_nonneg (hCut y hy) hyf
    have hxc := hCut x hx
    rw [hh] at hxc
    exact ⟨hx, (ChordPoint.nonpos_boundary_xi_eq_zero hβ hxc hxf (C.midpoint_boundary hb₁ hb₂ he).1).ge⟩
  · intro x _
    obtain ⟨i, hi⟩ := G.cover (C.coord x).w
    exact mem_iUnion.mpr ⟨i, hi⟩
  · change (C.coord C.left).w ∈ G.cone i₀
    rw [C.coord_left]
    exact G.zero_mem i₀
  · intro y hy hyT hyG he
    have hW : (C.coord y).w ≠ 0 := fun hz => hyT ⟨⟨hy, he⟩, hz⟩
    let v := (‖(C.coord y).w‖⁻¹ : ℝ) • (C.coord y).w
    have hv : v ∈ C.projectedNeighborDirections A := ⟨y, ⟨hy, he⟩, hW, rfl⟩
    exact Set.disjoint_left.mp hreserve hv (G.smul_mem i₀ (by positivity) hyG)
  · intro i x hx y hy hxT hyT hxp hyp hxG hyG
    exact C.upperHalf_no_edge hh hβ hb hCut hTO G (havoid 0) i hx hy hxp hyp
      (fun h => hxT (h.symm ▸ hqT)) (fun h => hyT (h.symm ▸ hqT)) hxG hyG

end Chord

end BorsukFormal
