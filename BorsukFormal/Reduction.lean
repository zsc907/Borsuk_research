module

public import BorsukFormal.EqualChord

@[expose] public section

open Set Metric Bornology MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

namespace BorsukFormal

private theorem isometry_translate_sub {d : ℕ} (O : Space d) :
    Isometry (fun x : Space d => x - O) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [dist_eq_norm]
  congr 1
  abel

private theorem translation_goodCenter {d : ℕ} {K : Set (Space d)} {O : Space d}
    (hO : GoodCenter K O) : GoodCenter ((fun x => x - O) '' K) 0 := by
  let f (x : Space d) := x - O
  let L := f '' K
  have hf : Isometry f := isometry_translate_sub O
  have hunit (x y : Space d) : UnitEdge (f x) (f y) ↔ UnitEdge x y := by
    simp only [UnitEdge, hf.dist_eq]
  have hneighbor {p q : Space d} : q ∈ UnitNeighbors K p ↔ f q ∈ UnitNeighbors L (f p) := by
    constructor
    · rintro ⟨hq, he⟩
      exact ⟨mem_image_of_mem _ hq, (hunit _ _).2 he⟩
    · rintro ⟨⟨y, hy, hyq⟩, he⟩
      exact ⟨hf.injective hyq ▸ hy, (hunit _ _).1 he⟩
  have hdir (p : Space d) : NeighborDirections L (f p) = NeighborDirections K p := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨y, _, rfl⟩ := hq.1
      exact ⟨y, hneighbor.2 hq, by dsimp [f]; abel⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨f q, hneighbor.1 hq, by dsimp [f]; abel⟩
  have hbalanced (p : Space d) (hb : BalancedAt L 0 (f p)) : BalancedAt K O p := by
    constructor
    · obtain ⟨q, hq, he⟩ := hb.1
      obtain ⟨y, _, rfl⟩ := hq.1
      exact ⟨y, hneighbor.2 hq, by simpa only [sub_zero] using he⟩
    · intro q hq
      simpa only [sub_zero] using hb.2 (f q) (hneighbor.1 hq)
  constructor
  · rintro y ⟨x, hx, rfl⟩
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hO.inside hx
  · rintro y ⟨x, hx, rfl⟩ hb
    rw [hdir]
    exact hO.neighbor_rank x hx (hbalanced x hb)
  · rintro y ⟨x, hx, rfl⟩ hb hnormal
    apply hO.not_normal x hx (hbalanced x hb)
    intro z hz
    have h := hnormal (f z) (mem_image_of_mem _ hz)
    change ⟪f x - 0, f z - f x⟫ ≤ 0 at h
    have he : f z - f x = z - x := by dsimp [f]; abel
    rw [he, sub_zero] at h
    exact h

private theorem exists_transverse_isometry {d k : ℕ} (C : Chord (Space d))
    (hk : Module.finrank ℝ C.axes.transverse = k) :
    Nonempty (C.axes.transverse ≃ₗᵢ[ℝ] Space k) := by
  subst k
  exact ⟨(stdOrthonormalBasis ℝ C.axes.transverse).repr⟩

private theorem centered_cut_cover {d N : ℕ} (hd : 4 ≤ d) (D : AcuteConeCover (Space (d - 2)) N)
    {K : Set (Space d)} (hK : IsCompact K) (hKdiam : diam K = 1) (hO : GoodCenter K 0) :
    CompactCover K (N + 2) 1 := by
  obtain ⟨r, hr⟩ := exists_activeCut hK hKdiam
  let A := CentralCut K r
  have hA : IsCompact A := isCompact_centralCut hK r
  have hAK : A ⊆ K := inter_subset_left
  have hAd : diam A ≤ 1 := (diam_mono hAK hK.isBounded).trans hKdiam.le
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space, finrank_euclideanSpace]
  have hd' : 2 ≤ Module.finrank ℝ (Space d) := by omega
  have hn (x : Space d) (hx : x ∈ K) : ‖x‖ ^ 2 < 1 / 2 := by
    have hp : ‖x‖ < Real.sqrt (1 / 2) := by simpa only [mem_ball, dist_zero_right] using hO.inside hx
    have hs := pow_lt_pow_left₀ (n := 2) hp (norm_nonneg _) (by decide)
    rwa [Real.sq_sqrt (by norm_num)] at hs
  have hmenu (C : Chord (Space d)) (hp : C.left ∈ K) (hq : C.right ∈ K) (hpr : ‖C.left‖ ^ 2 = r) :
      (∀ x ∈ A, (C.coord x).InCut C.β C.h) ∧ 4 * C.β ^ 2 < 1 := by
    refine ⟨?_, C.beta_bound (hn C.left hp) (hn C.right hq)⟩
    rintro x ⟨hx, hxr⟩
    exact C.coord_inCut ((dist_le_diam_of_mem hK.isBounded hx hp).trans hKdiam.le)
      ((dist_le_diam_of_mem hK.isBounded hx hq).trans hKdiam.le) (hpr.symm ▸ hxr)
  have hchart {p q : Space d} (hp : p ∈ K) (hq : q ∈ K) (he : UnitEdge p q)
      (hmin : min (‖p‖ ^ 2) (‖q‖ ^ 2) = r) : ∃ C : Chord (Space d), C.left ∈ K ∧ C.right ∈ K ∧
        ‖C.left‖ ^ 2 = r ∧ (‖C.left‖ = ‖C.right‖ ↔ ‖p‖ = ‖q‖) := by
    rcases le_total ‖p‖ ‖q‖ with hpq | hpq
    · obtain ⟨C, hCp, hCq⟩ := Chord.exists_of_unitEdge hd' he hpq
      refine ⟨C, hCp ▸ hp, hCq ▸ hq, ?_, by rw [hCp, hCq]⟩
      rwa [hCp, ← min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hpq 2)]
    · have he' : UnitEdge q p := by simpa only [UnitEdge, dist_comm] using he
      obtain ⟨C, hCq, hCp⟩ := Chord.exists_of_unitEdge hd' he' hpq
      refine ⟨C, hCq ▸ hq, hCp ▸ hp, ?_, by rw [hCp, hCq, eq_comm]⟩
      rwa [hCq, ← min_eq_right (pow_le_pow_left₀ (norm_nonneg _) hpq 2)]
  apply hr.extend_cover hK hKdiam.le
  by_cases hUnequal : ∃ p ∈ K, ∃ q ∈ K, UnitEdge p q ∧ min (‖p‖ ^ 2) (‖q‖ ^ 2) = r ∧ ‖p‖ ≠ ‖q‖
  · obtain ⟨p, hp, q, hq, he, hmin, hne⟩ := hUnequal
    obtain ⟨C, hCp, hCq, hCr, hCne⟩ := hchart hp hq he hmin
    obtain ⟨hC, hβ⟩ := hmenu C hCp hCq hCr
    have hh : 0 < C.h := by
      by_contra! h
      have hzero : C.h = 0 := le_antisymm h C.h_nonneg
      have hcp := C.normSq_left
      have hcq := C.normSq_right
      have hsq : ‖C.left‖ ^ 2 = ‖C.right‖ ^ 2 := by linarith only [hzero, hcp, hcq]
      apply hne (hCne.mp ?_)
      exact le_antisymm (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) hsq.le)
        (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) hsq.ge)
    obtain ⟨f⟩ := exists_transverse_isometry C (by rw [C.axes.finrank_transverse, hdim])
    exact C.unequal_cover hA hAd hh hβ hC (D.pullback f)
  · have hall : ∀ p ∈ K, ∀ q ∈ K, UnitEdge p q → min (‖p‖ ^ 2) (‖q‖ ^ 2) = r → ‖p‖ = ‖q‖ :=
      fun p hp q hq he hm => not_not.mp (fun hn => hUnequal ⟨p, hp, q, hq, he, hm, hn⟩)
    obtain ⟨p, hp, q, hq, he, hmin⟩ := hr.1
    obtain ⟨C, hCp, hCq, hCr, hCeq⟩ := hchart hp hq he hmin
    obtain ⟨hC, hβ⟩ := hmenu C hCp hCq hCr
    have hnEq := hCeq.mpr (hall p hp q hq he hmin)
    have hh : C.h = 0 := by
      have hpc := C.normSq_left
      have hqc := C.normSq_right
      rw [hnEq] at hpc
      linarith only [hpc, hqc]
    have hbal := balanced_of_equal_activeChords hall hCp hCq C.unitEdge_endpoints hCr hnEq.symm
    have hrank := hO.neighbor_rank C.left hCp hbal
    have hnormal : ¬ OuterNormal K C.left C.left := by
      simpa only [sub_zero] using hO.not_normal C.left hCp hbal
    obtain ⟨f⟩ := exists_transverse_isometry C (by rw [C.axes.finrank_transverse, hdim])
    exact C.equal_cover hK hKdiam.le hA hAK ⟨hCp, hCr.le⟩ ⟨hCq, by
      change ‖C.right‖ ^ 2 ≤ r
      rw [← hnEq, hCr]⟩
      hh hβ hC hrank hnormal (by omega) f D

/-- The full compact normalized reduction (Lemma 3). -/
theorem compactCover_of_acuteConeCover {d N : ℕ} (hd : 4 ≤ d) (D : AcuteConeCover (Space (d - 2)) N)
    {K : Set (Space d)} (hK : IsCompact K) (hKdiam : diam K = 1) : CompactCover K (N + 2) 1 := by
  let : MeasurableSpace (Space d) := borel _
  let : BorelSpace (Space d) := ⟨rfl⟩
  let : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    simpa [Space, finrank_euclideanSpace] using (show 0 < d by omega))
  have hne : K.Nonempty := by
    by_contra! h
    simp [h] at hKdiam
  obtain ⟨O, hO⟩ := exists_goodCenter hK hne hKdiam.le (addHaar : Measure (Space d))
  let L := (fun x : Space d => x - O) '' K
  have hf := isometry_translate_sub O
  have hL : IsCompact L := hK.image hf.continuous
  have hLd : diam L = 1 := (hf.diam_image K).trans hKdiam
  obtain ⟨C, hC, hcov⟩ := centered_cut_cover hd D hL hLd (translation_goodCenter hO)
  have hg : Isometry (fun x : Space d => x + O) := by
    simpa only [sub_neg_eq_add] using isometry_translate_sub (-O)
  refine ⟨fun i => (fun x => x + O) '' C i, fun i => ⟨(hC i).1.image hg.continuous, ?_⟩, ?_⟩
  · rw [hg.diam_image]
    exact (hC i).2
  · rw [← Set.image_iUnion, hcov]
    change (fun x => x + O) '' ((fun x : Space d => x - O) '' K) = K
    rw [Set.image_image]
    simp only [sub_add_cancel, Set.image_id']

/-- Any finite acute-cone cover of the transverse Euclidean space gives a Borsuk bound. -/
theorem borsuk_of_acuteConeCover {d N : ℕ} (hd : 4 ≤ d) (D : AcuteConeCover (Space (d - 2)) N)
    {s : Set (Space d)} (hs : IsBounded s) (hpos : 0 < diam s) : StrictPartition s (N + 2) :=
  partition_of_normalized (fun _ hK hKd => compactCover_of_acuteConeCover hd D hK hKd) hs hpos

end BorsukFormal
