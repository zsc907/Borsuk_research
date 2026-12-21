module

public import BorsukFormal.UnequalChord
public import BorsukFormal.ExceptionalDirections

@[expose] public section

open Set Metric

namespace BorsukFormal

variable {E : Type*} [MetricSpace E]

/-- Absorb a distinguished point into one compact block and remove its open neighborhood
from the other blocks. -/
private theorem rearrange_at_point {A : Set E} (hA : IsCompact A) (hd : diam A ≤ 1)
    {N : ℕ} (C : Fin N → Set E) (hc : ∀ i, IsCompact (C i)) (hsub : ∀ i, C i ⊆ A)
    (hcov : ⋃ i, C i = A) {p : E} {i₀ : Fin N} (hp : p ∈ C i₀)
    (h₀ : ∀ x ∈ C i₀, ∀ y ∈ C i₀, ¬ UnitEdge x y)
    (hno : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ p → y ≠ p → ¬ UnitEdge x y) :
    CompactCover A N 1 := by
  classical
  have hdiam := compact_diam_lt_one (hc i₀) (hsub i₀) hA.isBounded hd h₀
  obtain ⟨C₀, U₀, hC₀, hC₀d, hC₀A, hU₀, hCU, hUC⟩ := compact_thickening_within hA (hsub i₀) hdiam
  let G (i : Fin N) := if i = i₀ then C₀ else C i \ U₀
  refine ⟨G, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · simp [G, hi, hC₀, hC₀d]
    · simp only [G, ite_eq_right hi]
      have hG := (hc i).diff hU₀
      refine ⟨hG, compact_diam_lt_one hG (sdiff_subset.trans (hsub i)) hA.isBounded hd ?_⟩
      intro x hx y hy
      have hx' : x ≠ p := fun h => hx.2 (h ▸ hCU hp)
      have hy' : y ≠ p := fun h => hy.2 (h ▸ hCU hp)
      exact hno i x hx.1 y hy.1 hx' hy'
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases he : i = i₀
      · exact hC₀A (by simpa [G, he] using hi)
      · exact hsub i ((show x ∈ C i \ U₀ from by simpa [G, he] using hi).1)
    · intro hx
      by_cases hu : x ∈ U₀
      · exact ⟨i₀, by simpa [G] using hUC ⟨hu, hx⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ hx)
        have he : i ≠ i₀ := fun he => hu (hCU (he ▸ hi))
        exact ⟨i, by simpa [G, he] using (show x ∈ C i \ U₀ from ⟨hi, hu⟩)⟩

/-- The compact rearrangement at the end of the equal-radius argument. `T` lies in the
relative interior of `Q`, and `B` contains every lower-half point joined to `Q` by a unit edge. -/
theorem closed_rearrangement {A F H T Q B O : Set E} (hA : IsCompact A) (hd : diam A ≤ 1)
    (hF : IsCompact F) (hH : IsCompact H) (hQ : IsCompact Q) (hB : IsCompact B)
    (hFA : F ⊆ A) (hHA : H ⊆ A) (hQA : Q ⊆ A) (hBF : B ⊆ F) (hFH : A ⊆ F ∪ H)
    (hO : IsOpen O) (hTO : T ⊆ O) (hOQ : O ∩ A ⊆ Q) (hBT : Disjoint B T) (hQd : diam Q < 1)
    (hBQ : ∀ x ∈ F, ∀ y ∈ Q, UnitEdge x y → x ∈ B)
    (hFedge : ∀ x ∈ F, ∀ y ∈ F, UnitEdge x y → x ∈ H) {N : ℕ}
    (C : Fin N → Set E) (hc : ∀ i, IsClosed (C i)) (hcov : A ⊆ ⋃ i, C i)
    {p : E} {i₀ : Fin N} (hpB : p ∈ B) (hpC : p ∈ C i₀)
    (hpNo : ∀ y ∈ A, y ∉ T → y ∈ C i₀ → ¬ UnitEdge p y)
    (hHedge : ∀ i, ∀ x ∈ H, ∀ y ∈ H, x ∉ T → y ∉ T → x ≠ p → y ≠ p →
      x ∈ C i → y ∈ C i → ¬ UnitEdge x y)
    (hBedge : ∀ i, ∀ x ∈ B, x ≠ p → ∀ y ∈ A, x ∈ C i → y ∈ C i → ¬ UnitEdge x y) :
    CompactCover A (N + 1) 1 := by
  classical
  have symm {x y : E} (h : UnitEdge x y) : UnitEdge y x := by simpa only [UnitEdge, dist_comm] using h
  let M := (H \ O) ∪ B
  let P (i : Fin N) := M ∩ C i
  have hM : IsCompact M := (hH.diff hO).union hB
  have hMA : M ⊆ A := union_subset (sdiff_subset.trans hHA) (hBF.trans hFA)
  have hMT : Disjoint M T := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) ht
    · exact hx.2 (hTO ht)
    · exact Set.disjoint_left.mp hBT hx ht
  have hPc : ∀ i, IsCompact (P i) := fun i => hM.inter_right (hc i)
  have hPM : ∀ i, P i ⊆ M := fun _ => inter_subset_left
  have hPCov : ⋃ i, P i = M := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi.1
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hMA hx))
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hPEdge : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, x ≠ p → y ≠ p → ¬ UnitEdge x y := by
    intro i x hx y hy hxp hyp he
    rcases hx.1 with hxM | hxB
    · rcases hy.1 with hyM | hyB
      · exact hHedge i x hxM.1 y hyM.1 (Set.disjoint_left.mp hMT hx.1)
          (Set.disjoint_left.mp hMT hy.1) hxp hyp hx.2 hy.2 he
      · exact hBedge i y hyB hyp x (hMA hx.1) hy.2 hx.2 (symm he)
    · exact hBedge i x hxB hxp y (hMA hy.1) hx.2 hy.2 he
  have hP₀ : ∀ x ∈ P i₀, ∀ y ∈ P i₀, ¬ UnitEdge x y := by
    intro x hx y hy he
    by_cases hx' : x = p
    · exact hpNo y (hMA hy.1) (Set.disjoint_left.mp hMT hy.1) hy.2 (hx' ▸ he)
    by_cases hy' : y = p
    · exact hpNo x (hMA hx.1) (Set.disjoint_left.mp hMT hx.1) hx.2 (hy' ▸ symm he)
    exact hPEdge i₀ x hx y hy hx' hy' he
  obtain ⟨G, hG, hGc⟩ := rearrange_at_point hM ((diam_mono hMA hA.isBounded).trans hd)
    P hPc hPM hPCov (show p ∈ P i₀ from ⟨Or.inr hpB, hpC⟩) hP₀ hPEdge
  have hGsub (i : Fin N) : G i ⊆ A := fun x hx => hMA (hGc ▸ mem_iUnion.mpr ⟨i, hx⟩)
  choose D U hD hDd hDA hU hGU hUD using fun i =>
    compact_thickening_within hA (hGsub i) (hG i).2
  let V := ⋃ i, U i
  have hV : IsOpen V := isOpen_iUnion hU
  have hMV : M ⊆ V := by
    rw [← hGc]
    exact iUnion_mono hGU
  have hBV : B ⊆ V := subset_union_right.trans hMV
  have hHQ : H \ V ⊆ Q := by
    rintro x ⟨hx, hxV⟩
    have hxO : x ∈ O := by
      by_contra h
      exact hxV (hMV (Or.inl ⟨hx, h⟩))
    exact hOQ ⟨hxO, hHA hx⟩
  let R := Q ∪ (F \ V)
  have hR : IsCompact R := hQ.union (hF.diff hV)
  have hRA : R ⊆ A := union_subset hQA (sdiff_subset.trans hFA)
  have hRd : diam R < 1 := by
    apply compact_diam_lt_one hR hRA hA.isBounded hd
    intro x hx y hy he
    have hQedge : ∀ a ∈ Q, ∀ b ∈ Q, ¬ UnitEdge a b := by
      intro a ha b hb he
      exact hQd.not_ge (he ▸ dist_le_diam_of_mem hQ.isBounded ha hb)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hQedge x hx y hy he
    · exact hy.2 (hBV (hBQ y hy.1 x hx (symm he)))
    · exact hx.2 (hBV (hBQ x hx.1 y hy he))
    · exact hQedge x (hHQ ⟨hFedge x hx.1 y hy.1 he, hx.2⟩) y
        (hHQ ⟨hFedge y hy.1 x hx.1 (symm he), hy.2⟩) he
  let J : Fin (N + 1) → Set E := Fin.cases R D
  refine ⟨J, Fin.cases ⟨hR, hRd⟩ (fun i => ⟨hD i, hDd i⟩), ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.cases (fun hx => hRA hx) (fun i hx => hDA i hx) i hi
  · intro hx
    by_cases hxV : x ∈ V
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxV
      exact ⟨i.succ, hUD i ⟨hi, hx⟩⟩
    · rcases hFH hx with h | h
      · exact ⟨0, Or.inr ⟨h, hxV⟩⟩
      · exact ⟨0, Or.inl (hHQ ⟨h, hxV⟩)⟩

end BorsukFormal

end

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

end
