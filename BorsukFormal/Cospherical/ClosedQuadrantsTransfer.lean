module

public import BorsukFormal.Cospherical.ClosedQuadrantsLimits

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.ChordSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {C : Chord E} {K : Set E} (S : ChordSphere C K) {N : ℕ}
  (D : AcuteConeCover C.axes.transverse N)

def conePoints (C : Chord E) {N : ℕ} (D : AcuteConeCover C.axes.transverse N) (i : Fin N) : Set E :=
  {x | (C.coord x).w ∈ D.cone i}

omit [ProperSpace E] in
theorem isClosed_conePoints (i : Fin N) : IsClosed (conePoints C D i) :=
  (D.closed i).preimage (C.axes.continuous_w C.midpoint)

def reserved (C : Chord E) (K : Set E) {N : ℕ} (D : AcuteConeCover C.axes.transverse N)
    (i : Fin N) : Set E := (equator C K ∩ conePoints C D i) \ {C.left}

def nearSet (K T : Set E) (ε : ℝ) : Set E := K ∩ cthickening ε T

def transfer (C : Chord E) (K T : Set E) (ε : ℝ) : Set E :=
  {x ∈ C.lowerHalf K | ∃ y ∈ nearSet K T ε, UnitEdge x y}

def remainder (C : Chord E) (K T : Set E) (ε : ℝ) : Set E :=
  (C.upperHalf K \ thickening ε T) ∪ transfer C K T ε

/-- A simultaneous subsequence of two points and a normalized displacement. -/
theorem subseq_unitDisplacement {F : Type*} [TopologicalSpace F] [FirstCountableTopology F]
    {L : Set E} {M : Set F} (hL : IsCompact L) (hM : IsCompact M)
    {p : E} {X : ℕ → E} {Y : ℕ → F} (hx : ∀ n, X n ∈ L ∧ X n ≠ p) (hy : ∀ n, Y n ∈ M) :
    ∃ x ∈ L, ∃ y ∈ M, ∃ v : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (X ∘ φ) atTop (𝓝 x) ∧ Tendsto (Y ∘ φ) atTop (𝓝 y) ∧
      Tendsto (fun n => unitDisplacement p (X (φ n))) atTop (𝓝 v) := by
  let seq (n : ℕ) := (X n, Y n, unitDisplacement p (X n))
  have hseq (n : ℕ) : seq n ∈ L ×ˢ (M ×ˢ sphere (0 : E) 1) :=
    ⟨(hx n).1, hy n, by simpa only [mem_sphere, dist_zero_right] using norm_unitDisplacement (hx n).2⟩
  obtain ⟨⟨x, y, v⟩, hz, φ, hφ, hl⟩ := (hL.prod (hM.prod (isCompact_sphere _ _))).tendsto_subseq hseq
  have hr := (continuous_snd.tendsto (x, y, v)).comp hl
  exact ⟨x, hz.1, y, hz.2.1, v, φ, hφ, (continuous_fst.tendsto (x,y,v)).comp hl,
    (continuous_fst.tendsto (y,v)).comp hr, (continuous_snd.tendsto (y,v)).comp hr⟩

omit [InnerProductSpace ℝ E] [ProperSpace E] in
theorem mem_of_tendsto_cthickening {L : Set E} (hL : IsCompact L) {ε : ℕ → ℝ} {Y : ℕ → E} {y : E}
    (hε : Tendsto ε atTop (𝓝 0)) (hε₀ : ∀ n, 0 ≤ ε n)
    (hY : ∀ n, Y n ∈ cthickening (ε n) L) (hy : Tendsto Y atTop (𝓝 y)) : y ∈ L := by
  have hne : L.Nonempty := by
    by_contra! hn
    simpa only [hn, cthickening_empty, notMem_empty] using hY 0
  have hlevel (n : ℕ) : infDist (Y n) L ≤ ε n := by
    have hn := hY n
    rw [hL.cthickening_eq_biUnion_closedBall (hε₀ n)] at hn
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hn
    exact (infDist_le_dist_of_mem ht).trans hyt
  have hlim := ((continuous_infDist_pt (s := L)).tendsto y).comp hy
  exact (hL.isClosed.mem_iff_infDist_zero hne).2
    (le_antisymm (le_of_tendsto_of_tendsto' hlim hε hlevel) infDist_nonneg)

include S

omit [ProperSpace E] in
theorem right_mem_reserved (i : Fin N) : C.right ∈ reserved C K D i := by
  refine ⟨⟨S.right_equator, ?_⟩, fun h => left_ne_right (C := C) h.symm⟩
  simpa [conePoints, ChordPoint.rightEndpoint] using D.zero_mem i

theorem compact_reserved (i : Fin N) (hB : Disjoint (C.pureLimitDirections K) (D.cone i)) :
    IsCompact (reserved C K D i) := by
  let Q := equator C K ∩ conePoints C D i
  have hQ := S.compact_equator.inter_right (isClosed_conePoints D i)
  apply hQ.of_isClosed_subset _ (show reserved C K D i ⊆ Q from sdiff_subset)
  have hsub : closure (reserved C K D i) ⊆ Q := closure_minimal sdiff_subset hQ.isClosed
  apply isClosed_of_closure_subset
  intro x hx
  refine ⟨hsub hx, ?_⟩
  change x ≠ C.left
  rintro rfl
  obtain ⟨X, hXs, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  have hxV (n : ℕ) : unitDisplacement C.left (X n) ∈ sphere (0 : E) 1 := by
    simpa only [mem_sphere, dist_zero_right] using norm_unitDisplacement (show X n ≠ C.left from (hXs n).2)
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_sphere _ _).tendsto_subseq hxV
  have hX (n : ℕ) : X (φ n) ∈ equator C K ∧ X (φ n) ≠ C.left :=
    ⟨(hXs (φ n)).1.1, (hXs (φ n)).2⟩
  have hlim' := hlim.comp hφ.tendsto_atTop
  have hW := S.transverse_of_equator_secants hX hlim' hv
  let u : C.axes.transverse := ⟨v, hW⟩
  have hu : u ∈ C.pureLimitDirections K := ⟨X ∘ φ, fun n => ⟨(hX n).1.1, (hX n).2⟩, hlim', hv⟩
  exact (Set.disjoint_left.mp hB) hu (limit_mem_cone D i hW hv fun n => (hXs (φ n)).1.2)

omit [ProperSpace E] in
theorem lower_same_cone {x y : E} (hx : x ∈ C.lowerHalf K) (hy : y ∈ C.lowerHalf K)
    (he : UnitEdge x y) {i : Fin N} (hxc : x ∈ conePoints C D i) (hyc : y ∈ conePoints C D i) :
    (x = C.left ∧ y = C.right) ∨ (x = C.right ∧ y = C.left) := by
  obtain ⟨hxP, hyP, hop⟩ := S.lower_edge hx hy he
  have hp := opposite_projections hop
  have hn := D.acute i _ hxc _ hyc
  rw [hp, inner_neg_left, real_inner_self_eq_norm_sq] at hn
  have hw : (C.coord y).w = 0 := norm_eq_zero.mp (by
    have hz : ‖(C.coord y).w‖^2 = 0 := by nlinarith only [hn, sq_nonneg ‖(C.coord y).w‖]
    simpa using hz)
  rcases S.eq_endpoint_of_equator_proj_zero hyP hw with rfl | rfl
  · exact Or.inr ⟨by
      have h' : C.right - C.midpoint = -(C.left - C.midpoint) := by
        unfold Chord.left Chord.right
        abel
      exact sub_left_injective (hop.trans h'.symm), rfl⟩
  · exact Or.inl ⟨S.lower_right_edge hx he, rfl⟩

theorem reserved_strict (i : Fin N) (hB : Disjoint (C.pureLimitDirections K) (D.cone i)) :
    diam (reserved C K D i) < 1 := by
  apply compact_diam_lt_one (S.compact_reserved D i hB) (fun _ h => h.1.1.1)
    S.compact.isBounded S.diameter
  intro x hx y hy he
  rcases S.lower_same_cone D ⟨hx.1.1.1, le_of_eq hx.1.1.2⟩ ⟨hy.1.1.1, le_of_eq hy.1.1.2⟩
    he hx.1.2 hy.1.2 with h | h
  · exact hx.2 h.1
  · exact hy.2 h.2

omit [ProperSpace E] in
theorem compact_transfer (T : Set E) (ε : ℝ) : IsCompact (transfer C K T ε) := by
  let P := (C.lowerHalf K ×ˢ nearSet K T ε) ∩ {p : E × E | UnitEdge p.1 p.2}
  have hP : IsCompact P := ((C.isCompact_lowerHalf S.compact).prod
    (S.compact.inter_right isClosed_cthickening)).inter_right
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  have he : transfer C K T ε = Prod.fst '' P := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, he⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, he⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact ⟨h.1.1, y, h.1.2, h.2⟩
  rw [he]
  exact hP.image continuous_fst

theorem compact_remainder (T : Set E) (ε : ℝ) : IsCompact (remainder C K T ε) :=
  ((C.isCompact_upperHalf S.compact).diff isOpen_thickening).union (S.compact_transfer T ε)

omit S [ProperSpace E] in
theorem remainder_subset (T : Set E) (ε : ℝ) : remainder C K T ε ⊆ K :=
  union_subset (fun _ h => h.1.1) (fun _ h => h.1.1)

theorem left_mem_remainder (i : Fin N) (ε : ℝ) :
    C.left ∈ remainder C K (reserved C K D i) ε := by
  refine Or.inr ⟨⟨S.left_mem, le_of_eq S.left_equator.2⟩, C.right,
    ⟨S.right_mem, self_subset_cthickening (δ := ε) (reserved C K D i) (S.right_mem_reserved D i)⟩,
    C.unitEdge_endpoints⟩

theorem right_not_mem_remainder (i : Fin N) (ε : ℝ) (hε : 0 < ε)
    (hdiam : diam (nearSet K (reserved C K D i) ε) < 1) :
    C.right ∉ remainder C K (reserved C K D i) ε := by
  intro h
  rcases h with h | h
  · exact h.2 (self_subset_thickening hε _ (S.right_mem_reserved D i))
  · obtain ⟨y, hy, he⟩ := h.2
    have hq : C.right ∈ nearSet K (reserved C K D i) ε :=
      ⟨S.right_mem, self_subset_cthickening (δ := ε) (reserved C K D i) (S.right_mem_reserved D i)⟩
    have hcomp := S.compact.inter_right (t := cthickening ε (reserved C K D i)) isClosed_cthickening
    exact hdiam.not_ge ((show dist C.right y = 1 from he) ▸
      dist_le_diam_of_mem hcomp.isBounded hq hy)

theorem eventually_nearSet_strict (i : Fin N)
    (hB : Disjoint (C.pureLimitDirections K) (D.cone i)) :
    ∀ᶠ n in atTop, diam (nearSet K (reserved C K D i) (transferRadius n)) < 1 := by
  let Q := reserved C K D i
  let ε := (1 - diam Q) / 4
  have hε : 0 < ε := by dsimp [ε, Q]; linarith only [S.reserved_strict D i hB]
  filter_upwards [tendsto_transferRadius.eventually (gt_mem_nhds hε)] with n hn
  have hb : Bornology.IsBounded (cthickening (transferRadius n) Q) :=
    (S.compact_reserved D i hB).isBounded.cthickening
  have hd := (diam_mono (show nearSet K Q (transferRadius n) ⊆ _ from inter_subset_right) hb).trans
    (diam_cthickening_le Q (transferRadius_pos n).le)
  change transferRadius n < ε at hn
  change diam (nearSet K Q (transferRadius n)) < 1
  dsimp [ε] at hn hε
  linarith only [hd, hn, hε]

theorem eventually_transfer_avoids (i : Fin N)
    (hB : Disjoint (C.pureLimitDirections K) (D.cone i)) :
    ∀ᶠ n in atTop, ∀ x ∈ transfer C K (reserved C K D i) (transferRadius n),
      x ≠ C.left → x ∉ conePoints C D i := by
  classical
  by_contra! hn
  rw [Filter.frequently_atTop] at hn
  choose g hg X hX hXp hXi using hn
  choose Y hY hXY using fun n => (hX n).2
  obtain ⟨x, hx, y, hy, v, φ, hφ, hXlim, hYlim, hv⟩ := subseq_unitDisplacement
    (C.isCompact_lowerHalf S.compact) S.compact (fun n => ⟨(hX n).1, hXp n⟩)
    (fun n => (hY n).1)
  have hgφ : Tendsto (g ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun n => hg (φ n)) hφ.tendsto_atTop
  have hyQ := mem_of_tendsto_cthickening (S.compact_reserved D i hB)
    (tendsto_transferRadius.comp hgφ) (fun n => (transferRadius_pos _).le)
    (fun n => (hY (φ n)).2) hYlim
  have hxy : UnitEdge x y :=
    tendsto_nhds_unique (hXlim.dist hYlim)
      (tendsto_const_nhds.congr fun n => (hXY (φ n)).symm)
  have hxi : x ∈ conePoints C D i := (isClosed_conePoints D i).mem_of_tendsto hXlim
    (Eventually.of_forall fun n => hXi (φ n))
  have hxp : x = C.left := by
    rcases S.lower_same_cone D hx ⟨hy, le_of_eq hyQ.1.1.2⟩ hxy hxi hyQ.1.2 with h | h
    · exact h.1
    · exact (hyQ.2 h.2).elim
  subst x
  have hyq : y = C.right := by
    have hop := (S.lower_edge hx ⟨hy, le_of_eq hyQ.1.1.2⟩ hxy).2.2
    have hop' : C.left - C.midpoint = -(C.right - C.midpoint) := by
      unfold Chord.left Chord.right
      abel
    have hh := neg_injective (hop.symm.trans hop')
    exact sub_left_injective hh
  subst y
  have hXm (n : ℕ) : X (φ n) ∈ K ∧ X (φ n) ≠ C.left := ⟨(hX (φ n)).1.1, hXp (φ n)⟩
  have horth := (unitDisplacement_limit_orthogonal S.compact.isBounded S.diameter S.left_mem
    S.right_mem hXm (fun n => (hY (φ n)).1) (fun n => hXY (φ n)) hXlim hYlim hv).2
  have hW := S.transverse_of_tangent_right (S.displacement_limit_tangent hXm hXlim hv) horth
  let u : C.axes.transverse := ⟨v, hW⟩
  have hu : u ∈ C.pureLimitDirections K := ⟨X ∘ φ, hXm, hXlim, hv⟩
  exact Set.disjoint_left.mp hB hu (limit_mem_cone D i hW hv fun n => hXi (φ n))

/-- The two orthogonality obstructions excluded by a choice of quadrant boundaries. -/
structure AvoidsOrthogonalPairs (C : Chord E) (K : Set E) {N : ℕ}
    (D : AcuteConeCover C.axes.transverse N) : Prop where
  secants : ∀ i u, u ∈ C.pureLimitDirections K → u ∈ D.cone i →
    ∀ v, v ∈ C.projectedNeighborDirections K → v ∈ D.cone i → ⟪u,v⟫ ≠ 0
  equator : ∀ i x, x ∈ equator C K → x ∈ conePoints C D i → (C.coord x).w ≠ 0 →
    ∀ y, y ∈ commonNeighbors C K → y ∈ conePoints C D i → (C.coord y).w ≠ 0 →
    ⟪(C.coord x).w, (C.coord y).w⟫ ≠ 0

omit [ProperSpace E] in
theorem upper_same_cone (hD : AvoidsOrthogonalPairs C K D) {i : Fin N} {x y : E}
    (hx : x ∈ C.upperHalf K) (hy : y ∈ C.upperHalf K) (hxi : x ∈ conePoints C D i)
    (hyi : y ∈ conePoints C D i) (hxp : x ≠ C.left) (hxq : x ≠ C.right)
    (hyp : y ≠ C.left) (hyq : y ≠ C.right) (he : UnitEdge x y) :
    (x ∈ equator C K ∧ y ∈ axisNeighbors C K) ∨
    (y ∈ equator C K ∧ x ∈ axisNeighbors C K) := by
  have aux {a b : E} (ha : a ∈ equator C K) (hb : b ∈ commonNeighbors C K)
      (hai : a ∈ conePoints C D i) (hbi : b ∈ conePoints C D i)
      (hap : a ≠ C.left) (haq : a ≠ C.right) (hbq : b ≠ C.right)
      (hw : ⟪(C.coord a).w, (C.coord b).w⟫ = 0) : b ∈ axisNeighbors C K := by
    have han : (C.coord a).w ≠ 0 := fun h => (S.eq_endpoint_of_equator_proj_zero ha h).elim hap haq
    exact ⟨⟨⟨hb.1, hb.2.1⟩, by_contra fun hbn => hD.equator i a ha hai han b hb hbi hbn hw⟩, hbq⟩
  rcases S.upper_edge hx hy hxp hxq hyp hyq (D.acute i _ hxi _ hyi) he with h | h
  · exact Or.inl ⟨h.1, aux h.1 h.2.1 hxi hyi hxp hxq hyq h.2.2⟩
  · exact Or.inr ⟨h.1, aux h.1 h.2.1 hyi hxi hyp hyq hxq h.2.2⟩

theorem eventually_conflicts_near_axis (hD : AvoidsOrthogonalPairs C K D)
    (j : Fin N) (hB : Disjoint (C.pureLimitDirections K) (D.cone j))
    {U : Set E} (hU : IsOpen U) (hTU : axisNeighbors C K ⊆ U) :
    ∀ᶠ n in atTop, ∀ i x, x ∈ transfer C K (reserved C K D j) (transferRadius n) →
      x ≠ C.left → ∀ z ∈ K, x ∈ conePoints C D i → z ∈ conePoints C D i →
      UnitEdge x z → z ∈ U := by
  classical
  rw [eventually_all]
  intro i
  by_contra! hn
  rw [Filter.frequently_atTop] at hn
  choose g hg X hX hXp Z hZ hXi hZi hXZ hZU using hn
  choose Y hY hXY using fun n => (hX n).2
  let W (n : ℕ) := (Y n, Z n)
  obtain ⟨x, hx, ⟨y, z⟩, hyz, v, φ, hφ, hXlim, hWlim, hv⟩ := subseq_unitDisplacement
    (C.isCompact_lowerHalf S.compact) (S.compact.prod S.compact)
    (fun n => ⟨(hX n).1, hXp n⟩) (show ∀ n, W n ∈ K ×ˢ K from fun n => ⟨(hY n).1, hZ n⟩)
  have hYlim : Tendsto (Y ∘ φ) atTop (𝓝 y) := (continuous_fst.tendsto (y,z)).comp hWlim
  have hZlim : Tendsto (Z ∘ φ) atTop (𝓝 z) := (continuous_snd.tendsto (y,z)).comp hWlim
  have hgφ : Tendsto (g ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun n => hg (φ n)) hφ.tendsto_atTop
  have hyQ := mem_of_tendsto_cthickening (S.compact_reserved D j hB)
    (tendsto_transferRadius.comp hgφ) (fun n => (transferRadius_pos _).le)
    (fun n => (hY (φ n)).2) hYlim
  have hxy : UnitEdge x y := tendsto_nhds_unique (hXlim.dist hYlim)
    (tendsto_const_nhds.congr fun n => (hXY (φ n)).symm)
  have hxz : UnitEdge x z := tendsto_nhds_unique (hXlim.dist hZlim)
    (tendsto_const_nhds.congr fun n => (hXZ (φ n)).symm)
  have hxi : x ∈ conePoints C D i :=
    (isClosed_conePoints D i).mem_of_tendsto hXlim (Eventually.of_forall fun n => hXi (φ n))
  have hzi : z ∈ conePoints C D i :=
    (isClosed_conePoints D i).mem_of_tendsto hZlim (Eventually.of_forall fun n => hZi (φ n))
  have hzq : z ≠ C.right := by
    rintro rfl
    have hright : C.right ∈ C.planarNeighborhood C.β := by norm_num [Chord.planarNeighborhood,
      ChordPoint.rightEndpoint]
    obtain ⟨n, hn⟩ := (hZlim.eventually ((C.isOpen_planarNeighborhood C.β).mem_nhds hright)).exists
    exact C.nonpos_planar_neighborhood_no_edge S.beta_pos S.midpoint_height
      (S.cut (hX (φ n)).1.1) (hX (φ n)).1.2 (hXp (φ n)) hn
      (S.dist_le S.left_mem (hZ (φ n))) (D.acute i _ (hXi (φ n)) _ (hZi (φ n))) (hXZ (φ n))
  suffices hz : z ∈ axisNeighbors C K by
    obtain ⟨n, hn⟩ := (hZlim.eventually (hU.mem_nhds (hTU hz))).exists
    exact hZU (φ n) hn
  by_cases hxp : x = C.left
  · subst x
    have hyq : y = C.right := by
      obtain ⟨_, _, hop⟩ := S.lower_edge hx ⟨hyz.1, le_of_eq hyQ.1.1.2⟩ hxy
      have hop' : C.left - C.midpoint = -(C.right - C.midpoint) := by
        unfold Chord.left Chord.right
        abel
      exact sub_left_injective (neg_injective (hop.symm.trans hop'))
    subst y
    have hXm (n : ℕ) : X (φ n) ∈ K ∧ X (φ n) ≠ C.left := ⟨(hX (φ n)).1.1, hXp (φ n)⟩
    have horth := (unitDisplacement_limit_orthogonal S.compact.isBounded S.diameter S.left_mem
      S.right_mem hXm (fun n => (hY (φ n)).1) (fun n => hXY (φ n)) hXlim hYlim hv).2
    have hzorth := (unitDisplacement_limit_orthogonal S.compact.isBounded S.diameter S.left_mem
      hyz.2 hXm (fun n => hZ (φ n)) (fun n => hXZ (φ n)) hXlim hZlim hv).2
    have hW := S.transverse_of_tangent_right (S.displacement_limit_tangent hXm hXlim hv) horth
    let u : C.axes.transverse := ⟨v, hW⟩
    have hu : u ∈ C.pureLimitDirections K := ⟨X ∘ φ, hXm, hXlim, hv⟩
    have hui := limit_mem_cone D i hW hv fun n => hXi (φ n)
    refine ⟨⟨⟨hyz.2, hxz⟩, ?_⟩, hzq⟩
    by_contra hw
    let w := (‖(C.coord z).w‖⁻¹ : ℝ) • (C.coord z).w
    have hw' : w ∈ C.projectedNeighborDirections K := ⟨z, ⟨hyz.2, hxz⟩, hw, rfl⟩
    have hwi : w ∈ D.cone i := D.smul_mem i (by positivity) hzi
    have hz' : ⟪u,(C.coord z).w⟫ = 0 := (C.inner_transverse_delta u z).symm.trans hzorth
    exact hD.secants i u hu hui w hw' hwi (by change ⟪u, ‖(C.coord z).w‖⁻¹ • (C.coord z).w⟫ = 0; rw [real_inner_smul_right, hz', mul_zero])
  · have hxq : x ≠ C.right := by
      rintro rfl
      exact hyQ.2 (S.lower_right_edge ⟨hyz.1, le_of_eq hyQ.1.1.2⟩ (unitEdge_symm hxy))
    have hxP := (S.lower_edge hx ⟨hyz.1, le_of_eq hyQ.1.1.2⟩ hxy).1
    by_cases hzL : z ∈ C.lowerHalf K
    · exact ((S.lower_same_cone D hx hzL hxz hxi hzi).elim (fun h => hxp h.1) (fun h => hxq h.1)).elim
    have hzpos : 0 < (C.coord z).xi := lt_of_not_ge fun h => hzL ⟨hyz.2,h⟩
    have hzH : z ∈ C.upperHalf K := ⟨hyz.2, hzpos.le⟩
    have hzp : z ≠ C.left := fun h => hzL (h ▸ ⟨S.left_mem, le_of_eq S.left_equator.2⟩)
    rcases S.upper_same_cone D hD ⟨hx.1, le_of_eq hxP.2.symm⟩ hzH hxi hzi
      hxp hxq hzp hzq hxz with h | h
    · exact h.2
    · have hp := S.axis_neighbor_height h.2
      exact (hp.ne' hxP.2).elim

end BorsukFormal.Cospherical.ChordSphere
