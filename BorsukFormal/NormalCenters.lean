module

public import BorsukFormal.GeneralPosition
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open Set Metric Bornology MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace NNReal ENNReal MeasureTheory

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem outerNormal_closure_convexHull {K : Set E} {p a : E} (h : OuterNormal K p a) :
    OuterNormal (closure (convexHull ℝ K)) p a := by
  let H : Set E := {x | ⟪a, x⟫ ≤ ⟪a, p⟫}
  have hKH : K ⊆ H := fun x hx => by
    have h₀ := h x hx
    rw [inner_sub_right] at h₀
    exact sub_nonpos.mp h₀
  have hC : Convex ℝ H := convex_halfSpace_le (innerSL ℝ a).toLinearMap.isLinear _
  have hh : IsClosed H := isClosed_le (innerSL ℝ a).continuous continuous_const
  intro x hx
  have Hx : x ∈ H := closure_minimal (convexHull_min hKH hC) hh hx
  rw [inner_sub_right]
  exact sub_nonpos.mpr Hx

private theorem projection_comparison {C : Set E} {p q x y : E} (hp : p ∈ C) (hq : q ∈ C)
    (hnp : OuterNormal C p (x - p)) (hnq : OuterNormal C q (y - q)) :
    ‖p - q‖ ≤ ‖x - y‖ := by
  by_cases he : p = q
  · simp [he]
  have h₁ := hnp q hq
  have h₂ := hnq p hp
  rw [show q - p = -(p - q) by abel, inner_neg_right] at h₁
  have heq : x - y = (x - p) - (y - q) + (p - q) := by abel
  have hsq : ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫ := by
    rw [heq, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hbound := hsq.trans (real_inner_le_norm (x - y) (p - q))
  have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply le_of_mul_le_mul_right _ hpos
  simpa [pow_two] using hbound

/-- Compact convex sets admit a nonexpansive projection with the normal-cone inequality. -/
theorem exists_support_projection {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hne : C.Nonempty) : ∃ P : E → E, LipschitzWith 1 P ∧
      ∀ x, P x ∈ C ∧ OuterNormal C (P x) (x - P x) := by
  choose P hPC hP using fun x => hC.exists_infDist_eq_dist hne x
  have hnormal (x : E) : OuterNormal C (P x) (x - P x) := by
    apply (norm_eq_iInf_iff_real_inner_le_zero hcv (hPC x)).mp
    rw [← dist_eq_norm, ← hP x, infDist_eq_iInf]
    simp only [dist_eq_norm]
  refine ⟨P, LipschitzWith.of_dist_le_mul (fun x y => ?_), fun x => ⟨hPC x, hnormal x⟩⟩
  simpa [dist_eq_norm] using projection_comparison (hPC x) (hPC y) (hnormal x) (hnormal y)

theorem support_projection_eq {C : Set E} {P : E → E}
    (hP : ∀ x, P x ∈ C ∧ OuterNormal C (P x) (x - P x))
    {x p : E} (hp : p ∈ C) (hn : OuterNormal C p (x - p)) : P x = p := by
  have h := projection_comparison (hP x).1 hp (hP x).2 hn
  rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h

omit [InnerProductSpace ℝ E] in
omit [InnerProductSpace ℝ E] in
private theorem isClosed_exists_in_compact {X : Type*} [TopologicalSpace X] {K : Set E}
    (hK : IsCompact K) {S : Set (X × E)} (hS : IsClosed S) :
    IsClosed {x | ∃ y ∈ K, (x, y) ∈ S} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : X × K → X × E := fun z => (z.1, z.2)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace (j ⁻¹' S) (hS.preimage hj) using 1
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨(x, ⟨y, hy⟩), hxy, rfl⟩
  · rintro ⟨⟨a, y⟩, hxy, rfl⟩
    exact ⟨y, y.property, hxy⟩

theorem measurableSet_balanced {K : Set E} (hK : IsCompact K) [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : MeasurableSet {z : E × E | BalancedAt K z.1 z.2} := by
  let S : Set (E × E) := {z | ∃ y ∈ K, dist z.2 y = 1 ∧ ‖y - z.1‖ = ‖z.2 - z.1‖}
  let T (r : ℚ) : Set (E × E) := {z | ∃ y ∈ K, dist z.2 y = 1 ∧ (r : ℝ) ≤ ‖y - z.1‖}
  have hS : IsClosed S := by
    exact isClosed_exists_in_compact hK (S := {z : (E × E) × E |
      dist z.1.2 z.2 = 1 ∧ ‖z.2 - z.1.1‖ = ‖z.1.2 - z.1.1‖})
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have hT (r : ℚ) : IsClosed (T r) := by
    have hc : Continuous (fun z : (E × E) × E => ‖z.2 - z.1.1‖) := by fun_prop
    exact isClosed_exists_in_compact hK (S := {z : (E × E) × E |
      dist z.1.2 z.2 = 1 ∧ (r : ℝ) ≤ ‖z.2 - z.1.1‖})
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le continuous_const hc))
  let U : Set (E × E) := ⋃ r : ℚ, ({z | ‖z.2 - z.1‖ < (r : ℝ)} ∩ T r)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun r =>
    (isOpen_lt (by fun_prop) continuous_const).measurableSet.inter (hT r).measurableSet
  have hEq : {z : E × E | BalancedAt K z.1 z.2} = S \ U := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, hyeq⟩, hAll⟩
      refine ⟨⟨y, hy.1, hy.2, hyeq⟩, ?_⟩
      intro hz
      obtain ⟨r, hr, w, hw, hwe, hrw⟩ := mem_iUnion.mp hz
      exact (not_lt_of_ge (hAll w ⟨hw, hwe⟩)) (hr.trans_le hrw)
    · rintro ⟨⟨y, hy, he, hyeq⟩, hnot⟩
      refine ⟨⟨y, ⟨hy, he⟩, hyeq⟩, ?_⟩
      intro w hw
      by_contra! hbad
      obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hbad
      exact hnot (mem_iUnion.mpr ⟨r, hr₁, w, hw.1, hw.2, hr₂.le⟩)
  rw [hEq]
  exact hS.measurableSet.diff hU

/-- Along any fixed ray starting at the endpoint, at most one nonnegative parameter
can balance its unit neighbors. -/
theorem balanced_ray_subsingleton (K : Set E) (p a : E) :
    {t : ℝ | 0 ≤ t ∧ BalancedAt K (p - t • a) p}.Subsingleton := by
  have gap (q : E) (hq : q ∈ UnitNeighbors K p) (t : ℝ) :
      ‖q - (p - t • a)‖ ^ 2 = ‖p - (p - t • a)‖ ^ 2 + 1 -
        t * (2 * ⟪p - q, a⟫) := by
    rw [unitNeighbor_sq p q _ hq.2, show p - (p - t • a) = t • a by abel,
      real_inner_smul_right]
    ring
  have exclude (s t : ℝ) (ht : 0 ≤ t) (hst : s < t)
      (hs : BalancedAt K (p - s • a) p) (hbal : BalancedAt K (p - t • a) p) : False := by
    obtain ⟨q, hq, he⟩ := hbal.1
    have hg := gap q hq t
    rw [he] at hg
    have heq : t * (2 * ⟪p - q, a⟫) = 1 := by linarith
    have htpos : 0 < t := ht.lt_of_ne (by intro h; rw [← h, zero_mul] at heq; norm_num at heq)
    have ha : 0 < 2 * ⟪p - q, a⟫ := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos htpos.le h
      linarith
    have hsle := hs.2 q hq
    have hsq : ‖q - (p - s • a)‖ ^ 2 ≤ ‖p - (p - s • a)‖ ^ 2 := by gcongr
    have hsge : 1 ≤ s * (2 * ⟪p - q, a⟫) := by linarith [gap q hq s]
    exact (not_lt_of_ge (heq.symm ▸ hsge)) (mul_lt_mul_of_pos_right hst ha)
  intro s hs t ht
  rcases lt_trichotomy s t with h | h | h
  · exact (exclude s t ht.1 h hs.2 ht.2).elim
  · exact h
  · exact (exclude t s hs.1 h ht.2 hs.2).elim

private def rayCenter (P : E → E) (z : E × ℝ) : E := P z.1 - z.2 • (z.1 - P z.1)

private def rayDomain (P : E → E) : Set (E × ℝ) :=
  {z | z.2 ∈ Icc 0 1 ∧ ‖z.1 - P z.1‖ ≤ 2}

private def rayChart (P : E → E) (z : E × ℝ) : E × ℝ :=
  (rayCenter P z, ‖z.1 - P z.1‖)

private theorem lipschitz_rayChart {P : E → E} (hP : LipschitzWith 1 P) :
    LipschitzOnWith 5 (rayChart P) (rayDomain P) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx₀ : 0 ≤ x.2 := hx.1.1
  have hx₁ : x.2 ≤ 1 := hx.1.2
  have hy₂ : ‖y.1 - P y.1‖ ≤ 2 := hy.2
  have h₁ : ‖x.1 - y.1‖ ≤ dist x y := by
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have h₂ : |x.2 - y.2| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact le_max_right _ _
  have hPdist : ‖P x.1 - P y.1‖ ≤ ‖x.1 - y.1‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hP.dist_le_mul x.1 y.1
  have hU : ‖(x.1 - P x.1) - (y.1 - P y.1)‖ ≤ 2 * dist x y := calc
    _ = ‖(x.1 - y.1) - (P x.1 - P y.1)‖ := by congr 1; abel
    _ ≤ ‖x.1 - y.1‖ + ‖P x.1 - P y.1‖ := norm_sub_le _ _
    _ ≤ 2 * dist x y := by linarith
  have hm : ‖x.2 • (x.1 - P x.1) - y.2 • (y.1 - P y.1)‖ ≤ 4 * dist x y := calc
    _ = ‖x.2 • ((x.1 - P x.1) - (y.1 - P y.1)) +
        (x.2 - y.2) • (y.1 - P y.1)‖ := by congr 1; simp only [smul_sub, sub_smul]; abel
    _ ≤ ‖x.2 • ((x.1 - P x.1) - (y.1 - P y.1))‖ +
        ‖(x.2 - y.2) • (y.1 - P y.1)‖ := norm_add_le _ _
    _ ≤ 4 * dist x y := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx₀]
      have hB := mul_le_mul hx₁ hU (norm_nonneg _) zero_le_one
      have hC := mul_le_mul h₂ hy₂ (norm_nonneg _) dist_nonneg
      linarith
  change max (dist (rayCenter P x) (rayCenter P y))
    (dist ‖x.1 - P x.1‖ ‖y.1 - P y.1‖) ≤ (5 : ℝ) * dist x y
  refine max_le ?_ ?_
  · rw [dist_eq_norm, rayCenter, rayCenter]
    rw [show P x.1 - x.2 • (x.1 - P x.1) - (P y.1 - y.2 • (y.1 - P y.1)) =
      (P x.1 - P y.1) - (x.2 • (x.1 - P x.1) - y.2 • (y.1 - P y.1)) by abel]
    linarith [norm_sub_le (P x.1 - P y.1) (x.2 • (x.1 - P x.1) - y.2 • (y.1 - P y.1))]
  · rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans (by linarith [dist_nonneg (x := x) (y := y)])

section Measure

variable [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

private theorem haar_null_image_lipschitz {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [IsAddHaarMeasure ν] {s : Set V} {F : V → V} {c : ℝ≥0}
    (hlip : LipschitzOnWith c F s) (hs : ν s = 0) : ν (F '' s) = 0 := by
  let h : Measure V := μH[Module.finrank ℝ V]
  have h₀ : h s = 0 := (absolutelyContinuous_isAddHaarMeasure h ν) hs
  have h₁ := hlip.hausdorffMeasure_image_le
    (show 0 ≤ (Module.finrank ℝ V : ℝ) from by positivity)
  change h (F '' s) ≤ _ * h s at h₁
  rw [h₀, mul_zero] at h₁
  exact (absolutelyContinuous_isAddHaarMeasure ν h) (nonpos_iff_eq_zero.mp h₁)

/-- The normal-center exception has zero mass. We thicken each normal into an interval
of outward offsets and use a Lipschitz map of full-dimensional product spaces. -/
theorem balanced_normal_null {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure E) [IsAddHaarMeasure μ] :
    μ {O | ∃ p ∈ K, BalancedAt K O p ∧ OuterNormal K p (p - O) ∧ ‖p - O‖ < 1} = 0 := by
  let C := closure (convexHull ℝ K)
  have hsub : K ⊆ C := (subset_convexHull ℝ K).trans subset_closure
  have hC : IsCompact C := (isBounded_convexHull.mpr hK.isBounded).isCompact_closure
  have hcv : Convex ℝ C := (convex_convexHull ℝ K).closure
  obtain ⟨P, hPlip, hP⟩ := exists_support_projection hC hcv (hne.mono hsub)
  let S : Set (E × ℝ) := {z | z ∈ rayDomain P ∧ P z.1 ∈ K ∧ BalancedAt K (rayCenter P z) (P z.1)}
  have hS : MeasurableSet S := by
    have hPc := hPlip.continuous
    have hMap : Continuous (fun z : E × ℝ => (rayCenter P z, P z.1)) := by unfold rayCenter; fun_prop
    have hdist : Continuous (fun z : E × ℝ => ‖z.1 - P z.1‖) := by fun_prop
    have hD : IsClosed (rayDomain P) :=
      (isClosed_Icc.preimage continuous_snd).inter (isClosed_le hdist continuous_const)
    exact hD.measurableSet.inter ((hK.isClosed.preimage (hPc.comp continuous_fst)).measurableSet.inter
      ((measurableSet_balanced hK).preimage hMap.measurable))
  have hSnull : μ.prod volume S = 0 := by
    rw [Measure.prod_apply hS]
    have fiber (x : E) : (Prod.mk x ⁻¹' S).Subsingleton := by
      intro s hs t ht
      exact balanced_ray_subsingleton K (P x) (x - P x) ⟨hs.1.1.1, hs.2.2⟩ ⟨ht.1.1.1, ht.2.2⟩
    simp only [funext (fun x => (fiber x).countable.measure_zero volume), lintegral_zero]
  have hSdom : S ⊆ rayDomain P := fun _ hz => hz.1
  have hImage : μ.prod volume (rayChart P '' S) = 0 :=
    haar_null_image_lipschitz _ ((lipschitz_rayChart hPlip).mono hSdom) hSnull
  let Bad : Set E := {O | ∃ p ∈ K, BalancedAt K O p ∧ OuterNormal K p (p - O) ∧ ‖p - O‖ < 1}
  have hi : Bad ×ˢ Ioo (1 : ℝ) 2 ⊆ rayChart P '' S := by
    rintro ⟨O, u⟩ ⟨⟨p, hp, hbal, hn, hlt⟩, hu₁, hu₂⟩
    have hpo : 0 < ‖p - O‖ := by
      apply norm_pos_iff.mpr
      intro he
      have hEq := sub_eq_zero.mp he
      obtain ⟨q, hq, heq⟩ := hbal.1
      subst O
      have hqU : dist p q = 1 := hq.2
      rw [sub_self, norm_zero, ← dist_eq_norm, dist_comm, hqU] at heq
      norm_num at heq
    have hup : 0 < u := by linarith
    let a := ‖p - O‖⁻¹ • (p - O)
    have ha : ‖a‖ = 1 := by
      dsimp [a]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpo), inv_mul_cancel₀ hpo.ne']
    let x := p + u • a
    have hx : x - p = u • a := by dsimp [x]; abel
    have hn' : OuterNormal C p (x - p) := by
      intro y hy
      rw [hx, real_inner_smul_left]
      have hh := outerNormal_closure_convexHull hn y hy
      change ⟪p - O, y - p⟫ ≤ 0 at hh
      dsimp [a]
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hup.le (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hpo).le hh)
    have hxP : P x = p := support_projection_eq hP (hsub hp) hn'
    let t := ‖p - O‖ / u
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hup).mpr (by linarith)⟩
    have hlen : ‖x - P x‖ = u := by
      rw [hxP, hx, norm_smul, Real.norm_eq_abs, abs_of_pos hup, ha, mul_one]
    have hcent : rayCenter P (x, t) = O := by
      change P x - t • (x - P x) = O
      rw [hxP, hx]
      have hcoef : t * u * ‖p - O‖⁻¹ = 1 := by
        dsimp [t]
        rw [div_mul_cancel₀ _ hup.ne', mul_inv_cancel₀ hpo.ne']
      dsimp [a]
      rw [smul_smul, smul_smul, hcoef, one_smul]
      abel
    refine ⟨(x, t), ⟨⟨ht, hlen.trans_le hu₂.le⟩, hxP.symm ▸ hp, ?_⟩, ?_⟩
    · change BalancedAt K (rayCenter P (x, t)) (P x)
      rwa [hcent, hxP]
    · change (rayCenter P (x, t), ‖x - P x‖) = (O, u)
      rw [hcent, hlen]
  have hm := measure_mono_null hi hImage
  rw [Measure.prod_prod] at hm
  exact (mul_eq_zero.mp hm).resolve_right (by rw [Real.volume_Ioo]; norm_num)

end Measure

end BorsukFormal
