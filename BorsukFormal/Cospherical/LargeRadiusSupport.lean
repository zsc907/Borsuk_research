module

public import BorsukFormal.EnclosingBall
public import BorsukFormal.Brouwer
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

theorem isCompact_convexHull_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  let C (n : ℕ) : Set E :=
    (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
      (stdSimplex ℝ (Fin n) ×ˢ (Set.pi univ fun _ => K))
  have hC (n : ℕ) : IsCompact (C n) :=
    ((isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hK)).image (by fun_prop)
  have hEq : convexHull ℝ K = ⋃ n ∈ Finset.range (Module.finrank ℝ E + 2), C n := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι, hι, z, w, hz, hind, hpos, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let := hι
      let e := Fintype.equivFin ι
      have hn := hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      refine ⟨Fintype.card ι, Finset.mem_range.mpr (by omega),
        ⟨(fun i => w (e.symm i), fun i => z (e.symm i)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · exact fun i => (hpos (e.symm i)).le
      · exact (Fintype.sum_equiv e.symm _ w fun _ => rfl).trans hsum
      · exact fun i _ => hz (mem_range_self (e.symm i))
      · exact (Fintype.sum_equiv e.symm _ (fun i => w i • z i) fun _ => rfl).trans hx
    · rintro ⟨n, _, ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
        (fun i => hz i (mem_univ _)) rfl
  rw [hEq]
  exact Finset.isCompact_biUnion _ fun n _ => hC n

theorem closest_support {K : Set (Space 4)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ m ∈ convexHull ℝ K, ∀ x ∈ K, ‖m‖^2 ≤ ⟪m, x⟫ := by
  let P := convexHull ℝ K
  have hneP := hne.mono (subset_convexHull ℝ K)
  obtain ⟨m, hm, hmin⟩ := (isCompact_convexHull_of_isCompact hK).exists_isMinOn hneP
    (continuous_norm : Continuous fun x : Space 4 => ‖x‖).continuousOn
  let _ : Nonempty P := ⟨⟨m, hm⟩⟩
  have hb : BddBelow (range fun p : P => ‖(0 : Space 4) - p.1‖) :=
    ⟨0, fun _ ⟨p, hp⟩ => hp ▸ norm_nonneg _⟩
  have hinf : ‖(0 : Space 4)-m‖ = ⨅ p : P, ‖(0 : Space 4)-p.1‖ := by
    refine le_antisymm (le_ciInf fun p => ?_) (ciInf_le hb ⟨m,hm⟩)
    have hp : ‖m‖ ≤ ‖p.1‖ := hmin p.2
    simpa only [zero_sub, norm_neg] using hp
  have hsup := ((norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ K) hm).mp hinf)
  refine ⟨m, hm, fun x hx => ?_⟩
  have h := hsup x (subset_convexHull ℝ K hx)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem inner_ge_radiusSq_sub_half {K : Set (Space 4)} {s : ℝ}
    (hK : Bornology.IsBounded K) (hd : diam K ≤ 1) (hS : ∀ x ∈ K, ‖x‖^2 = s)
    {x y : Space 4} (hx : x ∈ K) (hy : y ∈ K) : s-1/2 ≤ ⟪x,y⟫ := by
  have h := pow_le_pow_left₀ dist_nonneg ((dist_le_diam_of_mem hK hx hy).trans hd) 2
  rw [dist_eq_norm, norm_sub_sq_real, hS x hx, hS y hy, one_pow] at h
  linarith only [h]

/-- A positive convex combination on the closest supporting hyperplane of a large
cospherical set. There are at most four sites on that hyperplane. -/
structure SphereSupport (K : Set (Space 4)) where
  closest : Space 4
  closest_ne_zero : closest ≠ 0
  supporting : ∀ x ∈ K, ‖closest‖^2 ≤ ⟪closest,x⟫
  size : ℕ
  size_le : size ≤ 4
  site : Fin size → Space 4
  weight : Fin size → ℝ
  site_mem : ∀ i, site i ∈ K
  site_support : ∀ i, ⟪closest, site i⟫ = ‖closest‖^2
  weight_pos : ∀ i, 0 < weight i
  weights_sum : ∑ i, weight i = 1
  mean : ∑ i, weight i • site i = closest

theorem exists_sphereSupport {K : Set (Space 4)} {s : ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (hd : diam K ≤ 1) (hS : ∀ x ∈ K, ‖x‖^2 = s)
    (hs : 1/2 ≤ s) : Nonempty (SphereSupport K) := by
  classical
  obtain ⟨m, hm, hsup⟩ := closest_support hK hne
  obtain ⟨ι, hι, z, w, hz, hind, hpos, hsum, hmean⟩ := eq_pos_convex_span_of_mem_convexHull hm
  let := hι
  have hzK (i : ι) : z i ∈ K := hz (mem_range_self i)
  have hneI : Nonempty ι := by
    cases isEmpty_or_nonempty ι with
    | inl h => simp at hsum
    | inr h => exact h
  have hmn : m ≠ 0 := by
    intro hm0
    obtain ⟨i⟩ := hneI
    have hp : 0 < w i * ⟪z i, z i⟫ := by
      rw [real_inner_self_eq_norm_sq, hS _ (hzK i)]
      exact mul_pos (hpos i) (by linarith only [hs])
    have hn (j : ι) : 0 ≤ w j * ⟪z j,z i⟫ := mul_nonneg (hpos j).le
      ((sub_nonneg.mpr hs).trans (inner_ge_radiusSq_sub_half hK.isBounded hd hS (hzK j) (hzK i)))
    have hh : ∑ j, w j * ⟪z j,z i⟫ = 0 := by
      simp [← real_inner_smul_left, ← sum_inner, hmean, hm0]
    exact hp.not_ge ((Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans_eq hh)
  have hactive (i : ι) : ⟪m,z i⟫ = ‖m‖^2 := by
    have hnonneg (j : ι) : 0 ≤ w j * (⟪m,z j⟫ - ‖m‖^2) :=
      mul_nonneg (hpos j).le (sub_nonneg.mpr (hsup _ (hzK j)))
    have h : ∑ j, w j * (⟪m,z j⟫ - ‖m‖^2) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← real_inner_smul_right, ← inner_sum]
      rw [hmean, ← Finset.sum_mul, hsum, one_mul, real_inner_self_eq_norm_sq, sub_self]
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp h i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (hpos i).ne')
  have hspan : vectorSpan ℝ (range z) ≤ (ℝ ∙ m)ᗮ := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪m, z i - z j⟫ = 0
    rw [inner_sub_right, hactive i, hactive j, sub_self]
  let _ : Fact (Module.finrank ℝ (Space 4) = 3+1) := ⟨by simp [Space]⟩
  have hdim : Module.finrank ℝ ((ℝ ∙ m)ᗮ : Submodule ℝ (Space 4)) = 3 :=
    Submodule.finrank_orthogonal_span_singleton hmn
  have hbound := (hind.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_mono hspan) 1))
  rw [hdim] at hbound
  let e := Fintype.equivFin ι
  refine ⟨⟨m, hmn, hsup, Fintype.card ι, hbound, z ∘ e.symm, w ∘ e.symm,
    fun i => hzK (e.symm i), fun i => hactive (e.symm i), fun i => hpos (e.symm i), ?_, ?_⟩⟩
  · exact (Fintype.sum_equiv e.symm _ w fun _ => rfl).trans hsum
  · exact (Fintype.sum_equiv e.symm _ (fun i => w i • z i) fun _ => rfl).trans hmean

namespace SphereSupport

variable {K : Set (Space 4)} (a : SphereSupport K)

theorem row_eq {s : ℝ} (hS : ∀ x ∈ K, ‖x‖^2 = s) (i : Fin a.size) :
    ∑ j, a.weight j * dist (a.site j) (a.site i)^2 = 2*(s-‖a.closest‖^2) := by
  simp only [dist_eq_norm]
  rw [weighted_sqDist _ _ a.weights_sum, a.mean, a.site_support i, hS _ (a.site_mem i)]
  have h₂ : ∑ j, a.weight j * ‖a.site j‖ ^ 2 = s := by
    simp_rw [hS _ (a.site_mem _)]
    rw [← Finset.sum_mul, a.weights_sum, one_mul]
  rw [h₂]
  ring

private theorem row_le_term (hK : Bornology.IsBounded K) (hd : diam K ≤ 1)
    (i j : Fin a.size) :
    a.weight j * dist (a.site j) (a.site i)^2 ≤ a.weight j - if j = i then a.weight i else 0 := by
  by_cases h : j = i
  · subst j; simp
  · rw [ite_eq_right h, sub_zero]
    have h' := pow_le_pow_left₀ dist_nonneg
      ((dist_le_diam_of_mem hK (a.site_mem j) (a.site_mem i)).trans hd) 2
    simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left h' (a.weight_pos j).le

theorem row_le {s : ℝ} (hK : Bornology.IsBounded K) (hd : diam K ≤ 1)
    (hS : ∀ x ∈ K, ‖x‖^2 = s) (i : Fin a.size) :
    2*(s-‖a.closest‖^2) ≤ 1-a.weight i := by
  rw [← a.row_eq hS i]
  calc
    _ ≤ ∑ j, (a.weight j - if j = i then a.weight i else 0) :=
      Finset.sum_le_sum fun j _ => a.row_le_term hK hd i j
    _ = _ := by simp [Finset.sum_sub_distrib, a.weights_sum]

theorem closest_sq_ge {s : ℝ} (hK : Bornology.IsBounded K) (hd : diam K ≤ 1)
    (hS : ∀ x ∈ K, ‖x‖^2 = s) : s-3/8 ≤ ‖a.closest‖^2 := by
  have hn : (Finset.univ : Finset (Fin a.size)).Nonempty := by
    rcases Finset.univ.eq_empty_or_nonempty (α := Fin a.size) with h | h
    · have he := a.weights_sum
      rw [h, Finset.sum_empty] at he
      norm_num at he
    · exact h
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ a.weight hn
  have hs : 1 ≤ (a.size : ℝ)*a.weight i := calc
    1 = ∑ j, a.weight j := a.weights_sum.symm
    _ ≤ ∑ _j : Fin a.size, a.weight i := Finset.sum_le_sum hi
    _ = _ := by simp
  have hn' : (a.size : ℝ) ≤ 4 := by exact_mod_cast a.size_le
  nlinarith only [a.row_le hK hd hS i, hs, mul_le_mul_of_nonneg_right hn' (a.weight_pos i).le]

/-- Sharpness in the four-site distance bound forces four pairwise unit distances. -/
theorem unit_sites_of_sharp {s : ℝ} (hK : Bornology.IsBounded K) (hd : diam K ≤ 1)
    (hS : ∀ x ∈ K, ‖x‖^2 = s) (he : ‖a.closest‖^2 = s-3/8) :
    a.size = 4 ∧ ∀ i j : Fin a.size, i ≠ j → UnitEdge (a.site i) (a.site j) := by
  have hwi (i : Fin a.size) : a.weight i ≤ 1/4 := by linarith only [a.row_le hK hd hS i, he]
  have hsum : 1 ≤ (a.size : ℝ)*(1/4) := calc
    1 = ∑ j, a.weight j := a.weights_sum.symm
    _ ≤ ∑ _j : Fin a.size, (1/4 : ℝ) := Finset.sum_le_sum fun j _ => hwi j
    _ = _ := by simp
  have hsize : a.size = 4 := by
    have hn : (4:ℝ) ≤ a.size := by linarith only [hsum]
    exact le_antisymm a.size_le (by exact_mod_cast hn)
  have hweights (i : Fin a.size) : a.weight i = 1/4 := by
    have hz : ∑ j : Fin a.size, ((1/4 : ℝ)-a.weight j) = 0 := by
      simp [Finset.sum_sub_distrib, hsize, a.weights_sum]
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (hwi j))).mp hz i (Finset.mem_univ i))).symm
  refine ⟨hsize, fun i j hij => ?_⟩
  let row (k : Fin a.size) := a.weight k - if k = j then a.weight j else 0
  have hnonneg (k : Fin a.size) : 0 ≤ row k - a.weight k * dist (a.site k) (a.site j)^2 :=
    sub_nonneg.mpr (a.row_le_term hK hd j k)
  have hz : ∑ k, (row k - a.weight k * dist (a.site k) (a.site j)^2) = 0 := by
    rw [Finset.sum_sub_distrib, a.row_eq hS j, he]
    norm_num [row, Finset.sum_sub_distrib, a.weights_sum, hweights j]
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg k)).mp hz i (Finset.mem_univ i)
  simp only [row, ite_eq_right hij, sub_zero, hweights i] at h
  change dist (a.site i) (a.site j) = 1
  have hdSq : dist (a.site i) (a.site j)^2 = 1^2 := by nlinarith only [h]
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hdSq

end SphereSupport

end BorsukFormal.Cospherical
