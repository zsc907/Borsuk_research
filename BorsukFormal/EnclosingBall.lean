module

public import BorsukFormal.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

open Set Metric Bornology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic expansion of the weighted squared distances to one point. -/
theorem weighted_sqDist {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → E)
    (hw : ∑ i, w i = 1) (x : E) :
    ∑ i, w i * ‖z i - x‖ ^ 2 =
      (∑ i, w i * ‖z i‖ ^ 2) - 2 * ⟪∑ i, w i • z i, x⟫ + ‖x‖ ^ 2 := by
  calc
    _ = ∑ i, (w i * ‖z i‖ ^ 2 - 2 * (w i * ⟪z i, x⟫) + w i * ‖x‖ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_sub_sq_real]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hw, one_mul, sum_inner]
      simp only [real_inner_smul_left]

private def momentLift (x : E) : E × ℝ := (x, ‖x‖ ^ 2)

private def variance (P : E × ℝ) : ℝ := P.2 - ‖P.1‖ ^ 2

private theorem variance_bound [FiniteDimensional ℝ E] {K : Set E} (hK : IsBounded K)
    (hd : diam K ≤ 1) {P : E × ℝ} (hP : P ∈ convexHull ℝ (momentLift '' K)) :
    variance P ≤ (1 - 1 / (Module.finrank ℝ (E × ℝ) + 1 : ℝ)) / 2 := by
  classical
  obtain ⟨ι, hι, z, w, hz, hind, hw₀, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull hP
  let := hι
  let x : ι → E := fun i => (z i).1
  have hx (i : ι) : x i ∈ K := by
    obtain ⟨y, hy, heq⟩ := hz (mem_range_self i)
    have he : y = x i := congrArg Prod.fst heq
    simpa [he] using hy
  have hz₂ (i : ι) : (z i).2 = ‖x i‖ ^ 2 := by
    obtain ⟨y, _, heq⟩ := hz (mem_range_self i)
    simp [x, ← heq, momentLift]
  have hmean : (∑ i, w i • x i) = P.1 := by
    simpa only [map_sum, map_smul, LinearMap.fst_apply, x] using
      congrArg (LinearMap.fst ℝ E ℝ) hm
  have hsecond : (∑ i, w i * ‖x i‖ ^ 2) = P.2 := by
    simpa only [map_sum, map_smul, LinearMap.snd_apply, hz₂, smul_eq_mul] using
      congrArg (LinearMap.snd ℝ E ℝ) hm
  have hrow (i : ι) : P.2 - 2 * ⟪P.1, x i⟫ + ‖x i‖ ^ 2 ≤ 1 - w i := by
    rw [← hsecond, ← hmean, ← weighted_sqDist w x hw]
    calc
      ∑ j, w j * ‖x j - x i‖ ^ 2 ≤ ∑ j, (w j - if j = i then w i else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hji : j = i
        · subst j
          simp
        · rw [ite_eq_right hji, sub_zero]
          have hj := (dist_le_diam_of_mem hK (hx j) (hx i)).trans hd
          rw [dist_eq_norm] at hj
          have hsq : ‖x j - x i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x j - x i)]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (hw₀ j).le
      _ = 1 - w i := by simp [Finset.sum_sub_distrib, hw]
  have hinner : (∑ i, w i * ⟪P.1, x i⟫) = ‖P.1‖ ^ 2 := by
    calc
      _ = ⟪P.1, ∑ i, w i • x i⟫ := by simp [inner_sum, real_inner_smul_right]
      _ = _ := by rw [hmean, real_inner_self_eq_norm_sq]
  have hvar : 2 * variance P ≤ 1 - ∑ i, w i ^ 2 := calc
    _ = ∑ i, w i * (P.2 - 2 * ⟪P.1, x i⟫ + ‖x i‖ ^ 2) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [show ∀ a b : ℝ, a * (2 * b) = 2 * (a * b) by intros; ring]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hw, one_mul, hinner, hsecond]
      unfold variance
      ring
    _ ≤ ∑ i, w i * (1 - w i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw₀ i).le
    _ = _ := by
      simp [mul_sub, Finset.sum_sub_distrib, hw, pow_two]
  have hdim : Fintype.card ι ≤ Module.finrank ℝ (E × ℝ) + 1 :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hdimR : (Fintype.card ι : ℝ) ≤ Module.finrank ℝ (E × ℝ) + 1 := by exact_mod_cast hdim
  have hn : 0 < (Module.finrank ℝ (E × ℝ) + 1 : ℝ) := by positivity
  have hwq : 1 / (Module.finrank ℝ (E × ℝ) + 1 : ℝ) ≤ ∑ i, w i ^ 2 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
    rw [hw, one_pow, Finset.card_univ] at hc
    have h' := hc.trans (mul_le_mul_of_nonneg_right hdimR (by positivity : 0 ≤ ∑ i, w i ^ 2))
    exact (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using h')
  linarith

private theorem variance_segment (P : E × ℝ) (x : E) (t : ℝ) :
    variance ((1 - t) • P + t • momentLift x) =
      (1 - t) * variance P + t * (1 - t) * ‖x - P.1‖ ^ 2 := by
  change (1 - t) * P.2 + t * ‖x‖ ^ 2 - ‖(1 - t) • P.1 + t • x‖ ^ 2 =
    (1 - t) * (P.2 - ‖P.1‖ ^ 2) + t * (1 - t) * ‖x - P.1‖ ^ 2
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x P.1]
  ring

/-- Every compact unit-diameter set lies strictly inside a ball of radius `√(1/2)`.
This version maximizes variance on the closed convex hull of the moment lift. -/
theorem exists_enclosing_open_ball [FiniteDimensional ℝ E] [ProperSpace E]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (hd : diam K ≤ 1) :
    ∃ c : E, K ⊆ ball c (Real.sqrt (1 / 2)) := by
  let S := convexHull ℝ (momentLift '' K)
  let R₀ : ℝ := (1 - 1 / (Module.finrank ℝ (E × ℝ) + 1 : ℝ)) / 2
  have hc : Continuous (variance : E × ℝ → ℝ) := by unfold variance; fun_prop
  have hlift : Continuous (momentLift : E → E × ℝ) := by unfold momentLift; fun_prop
  have hSb : IsBounded S := isBounded_convexHull.mpr (hK.image hlift).isBounded
  have hS := hSb.isCompact_closure
  have hSub : momentLift '' K ⊆ closure S := subset_convexHull ℝ _ |>.trans subset_closure
  have hneS : (closure S).Nonempty := (hne.image momentLift).mono hSub
  obtain ⟨P, hP, hmax⟩ := hS.exists_isMaxOn hneS hc.continuousOn
  have hR : variance P ≤ R₀ :=
    (closure_minimal (fun x hx => variance_bound hK.isBounded hd hx)
      (isClosed_le hc continuous_const)) hP
  have hR₀ : R₀ < 1 / 2 := by
    dsimp [R₀]
    have hdiv : 0 < (1 : ℝ) / (Module.finrank ℝ (E × ℝ) + 1 : ℝ) := by positivity
    linarith
  refine ⟨P.1, fun x hx => ?_⟩
  have hdist : ‖x - P.1‖ ^ 2 ≤ variance P := by
    let d := ‖x - P.1‖ ^ 2
    change d ≤ variance P
    by_contra! hlt
    let t := min (1 / 2) ((d - variance P) / (2 * (d + 1)))
    have hd₀ : 0 ≤ d := sq_nonneg _
    have ht : 0 < t := by dsimp [t]; positivity
    have ht₁ : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ht_le : t ≤ (d - variance P) / (2 * (d + 1)) := min_le_right _ _
    have htd : t * d ≤ (d - variance P) / 2 := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (d + 1))).mp ht_le
      nlinarith [mul_nonneg ht.le hd₀]
    have hQ : (1 - t) • P + t • momentLift x ∈ closure S :=
      (convex_convexHull ℝ _).closure hP (hSub (mem_image_of_mem momentLift hx))
        (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel _ _)
    have hb := hmax hQ
    change variance ((1 - t) • P + t • momentLift x) ≤ variance P at hb
    rw [variance_segment] at hb
    change (1 - t) * variance P + t * (1 - t) * d ≤ variance P at hb
    have hh : (1 - t) * d ≤ variance P := by
      apply le_of_mul_le_mul_left _ ht
      calc
        t * ((1 - t) * d) = ((1 - t) * variance P + t * (1 - t) * d) -
            (1 - t) * variance P := by ring
        _ ≤ t * variance P := by linarith
    linarith [show (1 - t) * d = d - t * d by ring]
  rw [mem_ball, dist_eq_norm]
  have hs := Real.sq_sqrt (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), hdist.trans_lt (hR.trans_lt hR₀), norm_nonneg (x - P.1)]

end BorsukFormal
