module

public import BorsukFormal.CenterSelection
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section

open Set Metric Bornology MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal NNReal

namespace BorsukFormal

/-- A totally bounded set admits a finite separated net at every positive scale. -/
theorem exists_separated_net {X : Type*} [MetricSpace X] {A : Set X} (hA : TotallyBounded A)
    {r : ℝ} (hr : 0 < r) : ∃ (T : Set X) (_ : Fintype T), T ⊆ A ∧
      (∀ x ∈ A, ∃ i : T, dist x i.1 ≤ r) ∧
      Pairwise (fun (i j : T) => r < dist i.1 j.1) := by
  classical
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : ε ≠ 0 := by intro h; exact hr.ne' (congrArg NNReal.toReal h)
  obtain ⟨S, _, hS, hc⟩ := exists_finite_isCover_of_totallyBounded
    (s := A) (div_ne_zero hε (by norm_num : (2 : ℝ≥0) ≠ 0)) hA
  have hp := packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)] at hp
  have hp' : packingNumber ε A ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hS) (hp.trans hc.externalCoveringNumber_le_encard)
  let T := maximalSeparatedSet ε A
  have hT : T.Finite := Set.encard_ne_top_iff.mp (by rwa [encard_maximalSeparatedSet hp'])
  refine ⟨T, hT.fintype, maximalSeparatedSet_subset, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hp' hx
    change edist x y ≤ (ε : ℝ≥0∞) at hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hxy
    exact ⟨⟨y, hy⟩, (ENNReal.ofReal_le_ofReal_iff hr.le).1 hxy⟩
  · intro i j hij
    have hsep := isSeparated_maximalSeparatedSet i.2 j.2 (Subtype.coe_injective.ne hij)
    change (ε : ℝ≥0∞) < edist i.1 j.1 at hsep
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).1 hsep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem scaled_sub_sq (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖r • x - s • y‖ ^ 2 = (r - s) ^ 2 + r * s * ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, hx, hy, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs,
    real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real, hx, hy]
  ring

/-- Two independent positive weights replace the angle and radius parameters in the packing
estimate for the exceptional orthogonal pairs. -/
theorem weightedFrame_dist_sq_ge {u v u' v' : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1)
    (h : ⟪u, v⟫ = 0) (h' : ⟪u', v'⟫ = 0) (h₁ : 0 ≤ ⟪u, v'⟫) (h₂ : 0 ≤ ⟪u', v⟫)
    {r s r' s' : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 0 ≤ r') (hs' : 0 ≤ s') :
    (r - r') ^ 2 + (s - s') ^ 2 + r * r' * ‖u - u'‖ ^ 2 + s * s' * ‖v - v'‖ ^ 2 ≤
      ‖(r • u - s • v) - (r' • u' - s' • v')‖ ^ 2 := by
  let A := r • u - r' • u'
  let B := s • v - s' • v'
  have hab : ⟪A, B⟫ ≤ 0 := by
    dsimp [A, B]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h, h', mul_zero, sub_zero, zero_sub]
    have ha : 0 ≤ r * (s' * ⟪u, v'⟫) := by positivity
    have hb : 0 ≤ r' * (s * ⟪u', v⟫) := by positivity
    linarith
  rw [show (r • u - s • v) - (r' • u' - s' • v') = A - B by dsimp [A, B]; abel]
  conv_rhs => rw [norm_sub_sq_real]
  have ha : ‖A‖ ^ 2 = (r - r') ^ 2 + r * r' * ‖u - u'‖ ^ 2 :=
    scaled_sub_sq u u' hu hu' hr hr'
  have hb : ‖B‖ ^ 2 = (s - s') ^ 2 + s * s' * ‖v - v'‖ ^ 2 :=
    scaled_sub_sq v v' hv hv' hs hs'
  linarith

section Volume

variable [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

omit [ProperSpace E] in
private theorem real_ball_eq (x : E) {r : ℝ} (hr : 0 < r) :
    μ.real (ball x r) = r ^ Module.finrank ℝ E * μ.real (ball 0 1) := by
  rw [measureReal_def, addHaar_ball_of_pos μ x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem unit_ball_real_pos : 0 < μ.real (ball (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos μ ⟨0, mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne

include μ

/-- Ambient volume bounds the cardinality of a finite separated family in a ball. -/
theorem ambient_packing_bound {ι : Type*} [Fintype ι] (x : ι → E) {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hball : ∀ i, ‖x i‖ ≤ R)
    (hsep : Pairwise fun i j => 2 * r ≤ dist (x i) (x j)) :
    (Fintype.card ι : ℝ) * r ^ Module.finrank ℝ E ≤ (R + r) ^ Module.finrank ℝ E := by
  let B : ι → Set E := fun i => ball (x i) r
  have hdis : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun y hyi hyj => ?_
    have ha : dist (x i) y < r := by rw [dist_comm]; exact hyi
    have hb : dist y (x j) < r := hyj
    linarith [dist_triangle (x i) y (x j), hsep hij]
  have hinc : ⋃ i, B i ⊆ ball (0 : E) (R + r) := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hi' : dist y (x i) < r := hi
    have hd := dist_triangle y (x i) 0
    simp only [dist_zero_right] at hd
    rw [mem_ball, dist_zero_right]
    linarith [hball i]
  have hvol := measureReal_mono (μ := μ) hinc measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne)] at hvol
  simp_rw [B, real_ball_eq μ _ hr, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [real_ball_eq μ _ (by positivity : 0 < R + r)] at hvol
  exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hvol) (unit_ball_real_pos μ)

/-- A finite `r`-net on the unit sphere covers the adjacent radial shell with `2*r` balls. -/
theorem sphere_cover_lower_bound [Nontrivial E] {ι : Type*} [Fintype ι] (x : ι → E) {r : ℝ}
    (hr : 0 < r) (hcov : ∀ y : E, ‖y‖ = 1 → ∃ i, dist y (x i) ≤ r) :
    r ≤ (Fintype.card ι : ℝ) * (2 * r) ^ Module.finrank ℝ E := by
  let shell := ball (0 : E) (1 + r) \ ball (0 : E) 1
  have hinc : shell ⊆ ⋃ i, ball (x i) (2 * r) := by
    intro y hy
    have hyn : 1 ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
    have hylt : ‖y‖ < 1 + r := by simpa [mem_ball, dist_zero_right] using hy.1
    have hypos : 0 < ‖y‖ := zero_lt_one.trans_le hyn
    let u := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos), inv_mul_cancel₀ hypos.ne']
    obtain ⟨i, hi⟩ := hcov u hu
    have hyd : dist y u < r := by
      have hyu : ‖y‖ • u = y := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
      rw [dist_eq_norm, show y - u = (‖y‖ - 1) • u by rw [sub_smul, one_smul, hyu],
        norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hyn), hu, mul_one]
      linarith
    exact mem_iUnion.mpr ⟨i, (dist_triangle y u (x i)).trans_lt (by linarith)⟩
  have hfinite : μ (⋃ i, ball (x i) (2 * r)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_iUnion_le _)
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 (fun _ _ => measure_ball_lt_top.ne)
  have htotal := (measureReal_mono (μ := μ) hinc hfinite).trans
    (measureReal_iUnion_fintype_le (μ := μ) (fun i => ball (x i) (2 * r)))
  have hball : ball (0 : E) 1 ⊆ ball 0 (1 + r) := ball_subset_ball (by linarith)
  change μ.real (ball (0 : E) (1 + r) \ ball 0 1) ≤ _ at htotal
  rw [measureReal_sdiff hball measurableSet_ball measure_ball_lt_top.ne] at htotal
  rw [real_ball_eq μ _ (by positivity : 0 < 1 + r)] at htotal
  simp_rw [real_ball_eq μ _ (by positivity : 0 < 2 * r), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at htotal
  have hpow : 1 + r ≤ (1 + r) ^ Module.finrank ℝ E :=
    le_self_pow₀ (by linarith) (Module.finrank_pos (R := ℝ) (M := E)).ne'
  apply le_of_mul_le_mul_right _ (unit_ball_real_pos μ)
  nlinarith [mul_le_mul_of_nonneg_right hpow (unit_ball_real_pos μ).le]

end Volume

end BorsukFormal
