module

public import BorsukFormal.Cospherical.ProjectionRegions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

@[expose] public section

section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.ProjectionCertificate

noncomputable section

private def vec (x y z : ℝ) : Space 3 := WithLp.toLp 2 ![x, y, z]

private def diagonal (i : Fin 4) : Space 3 :=
  ![vec 1 1 1, vec 1 (-1) (-1), vec (-1) 1 (-1), vec (-1) (-1) 1] i

private def rotate (θ : ℝ) (x : Space 3) : Space 3 :=
  vec (x 0) (Real.cos θ * x 1 - Real.sin θ * x 2) (Real.sin θ * x 1 + Real.cos θ * x 2)

private theorem rotate_inner (θ : ℝ) (x y : Space 3) :
    ⟪rotate θ x, rotate θ y⟫ = ⟪x, y⟫ := by
  simp [space_inner_eq_sum, Fin.sum_univ_three, rotate, vec]
  linear_combination (x 1*y 1+x 2*y 2) * Real.sin_sq_add_cos_sq θ

private theorem rotate_norm (θ : ℝ) (x : Space 3) : ‖rotate θ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotate_inner]

private theorem isometry_rotate (θ : ℝ) : Isometry (rotate θ) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← rotate_norm θ (x-y)]
  congr 1
  ext i
  fin_cases i <;> simp [rotate, vec, PiLp.sub_apply] <;> ring

private theorem continuous_rotate_left (x : Space 3) :
    Continuous fun θ : ℝ => rotate θ x := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

private theorem inner_rotate_left (θ : ℝ) (x y : Space 3) :
    ⟪rotate θ x, y⟫ = ⟪x, rotate (-θ) y⟫ := by
  simp [space_inner_eq_sum, Fin.sum_univ_three, rotate, vec]
  ring

private theorem inner_diagonal (i j : Fin 4) : ⟪diagonal i, diagonal j⟫ =
    if i = j then 3 else -1 := by
  rw [space_inner_eq_sum, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [diagonal, vec]

private theorem norm_diagonal (i : Fin 4) : ‖diagonal i‖ = Real.sqrt 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_diagonal, ite_eq_left rfl, Real.sq_sqrt (by norm_num)]

private theorem rotate_zero (x : Space 3) : rotate 0 x = x := by
  ext i
  fin_cases i <;> simp [rotate, vec]

private theorem diagonal_opposite (i : Fin 4) :
    rotate (Real.pi / 2) (diagonal i) = -diagonal (![2, 3, 1, 0] i) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [rotate, diagonal, vec, PiLp.neg_apply]

private def peak (K : Set (Space 3)) (u : Space 3) : ℝ :=
  sSup ((fun x => ⟪u, x⟫) '' K)

private def middleOf (K : Set (Space 3)) (u : Space 3) : ℝ :=
  (peak K u - peak K (-u)) / 2

private theorem continuous_middleOf {K : Set (Space 3)} (hK : IsCompact K) :
    Continuous (middleOf K) := by
  have hp : Continuous (peak K) := hK.continuous_sSup (continuous_fst.inner continuous_snd)
  exact (hp.sub (hp.comp continuous_neg)).div_const _

private theorem middleOf_neg (K : Set (Space 3)) (u : Space 3) :
    middleOf K (-u) = -middleOf K u := by simp [middleOf]; ring

private theorem le_peak {K : Set (Space 3)} (hK : IsCompact K) (u : Space 3)
    {x : Space 3} (hx : x ∈ K) : ⟪u, x⟫ ≤ peak K u :=
  le_csSup (hK.bddAbove_image (continuous_const.inner continuous_id).continuousOn)
    (mem_image_of_mem _ hx)

private theorem peak_add_neg_le {K : Set (Space 3)} (hK : IsCompact K) (hne : K.Nonempty)
    (hd : diam K ≤ 1) (u : Space 3) : peak K u + peak K (-u) ≤ ‖u‖ := by
  obtain ⟨x, hx, hxmax, _⟩ := hK.exists_sSup_image_eq_and_ge hne
    (show ContinuousOn (fun x => ⟪u, x⟫) K from (continuous_const.inner continuous_id).continuousOn)
  obtain ⟨y, hy, hymax, _⟩ := hK.exists_sSup_image_eq_and_ge hne
    (show ContinuousOn (fun x => ⟪-u, x⟫) K from (continuous_const.inner continuous_id).continuousOn)
  change sSup ((fun x => ⟪u, x⟫) '' K) + sSup ((fun x => ⟪-u, x⟫) '' K) ≤ ‖u‖
  rw [hxmax, hymax, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]
  have hxy : ‖x-y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem hK.isBounded hx hy).trans hd
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hxy)

private theorem abs_middleOf_le {K : Set (Space 3)} (hK : IsCompact K) (hne : K.Nonempty)
    (hd : diam K ≤ 1) (u : Space 3) {x : Space 3} (hx : x ∈ K) :
    |⟪u, x⟫ - middleOf K u| ≤ ‖u‖ / 2 := by
  have hp := le_peak hK u hx
  have hn := le_peak hK (-u) hx
  rw [inner_neg_left] at hn
  rw [abs_le]
  unfold middleOf
  exact ⟨by linarith only [hn, peak_add_neg_le hK hne hd u],
    by linarith only [hp, peak_add_neg_le hK hne hd u]⟩

private theorem exists_angle {K : Set (Space 3)} (hK : IsCompact K) :
    ∃ θ : ℝ, ∑ i : Fin 4, middleOf K (rotate θ (diagonal i)) = 0 := by
  let f (θ : ℝ) := ∑ i : Fin 4, middleOf K (rotate θ (diagonal i))
  have hf : Continuous f :=
    continuous_finsetSum _ fun i _ => (continuous_middleOf hK).comp (continuous_rotate_left _)
  have hneg : f (Real.pi / 2) = -f 0 := by
    simp [f, Fin.sum_univ_succ, diagonal_opposite, middleOf_neg, rotate_zero]
    ring
  have hz : (0 : ℝ) ∈ Set.uIcc (f 0) (f (Real.pi / 2)) := by
    rw [hneg, mem_uIcc]
    rcases le_total (f 0) 0 with h | h
    · exact Or.inl ⟨h, neg_nonneg.mpr h⟩
    · exact Or.inr ⟨neg_nonpos.mpr h, h⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_uIcc hf.continuousOn hz
  exact ⟨θ, hθ⟩

private theorem octaSize_le_of_diagonals {x : Space 3}
    (h : ∀ i : Fin 4, |⟪diagonal i, x⟫| ≤ octaRadius) : octaSize x ≤ octaRadius := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [space_inner_eq_sum, Fin.sum_univ_three, diagonal, vec, abs_le] at h0 h1 h2 h3
  unfold octaSize
  by_cases hx₀ : 0 ≤ x 0 <;> by_cases hx₁ : 0 ≤ x 1 <;> by_cases hx₂ : 0 ≤ x 2 <;>
    simp [abs_of_nonneg, abs_of_neg, lt_of_not_ge, hx₀, hx₁, hx₂] <;>
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem exists_octahedral_isometry {K : Set (Space 3)} (hK : IsCompact K)
    (hne : K.Nonempty) (hd : diam K ≤ 1) :
    ∃ f : Space 3 → Space 3, Isometry f ∧ ∀ x ∈ K, octaSize (f x) ≤ octaRadius := by
  obtain ⟨θ, hsum⟩ := exists_angle hK
  let u (i : Fin 4) := rotate θ (diagonal i)
  let m (i : Fin 4) := middleOf K (u i)
  let centre : Space 3 := (1/4 : ℝ) • ∑ i : Fin 4, m i • u i
  have hc (i : Fin 4) : ⟪u i, centre⟫ = m i := by
    have hinner (j : Fin 4) : ⟪u i, u j⟫ = if j = i then 3 else -1 := by
      change ⟪rotate θ (diagonal i), rotate θ (diagonal j)⟫ = _
      simp only [rotate_inner, inner_diagonal, eq_comm]
    have hsum' : ∑ j : Fin 4, m j = 0 := hsum
    simp only [centre, real_inner_smul_right, inner_sum, hinner]
    have hsplit (j : Fin 4) : m j * (if j = i then 3 else -1) =
        (if j = i then 4*m j else 0) - m j := by split_ifs <;> ring
    simp [hsplit, Finset.sum_sub_distrib, hsum']
  have hshift : Isometry (fun x : Space 3 => x-centre) := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm]
    congr 1
    abel
  refine ⟨fun x => rotate (-θ) (x-centre), (isometry_rotate _).comp hshift, ?_⟩
  intro x hx
  apply octaSize_le_of_diagonals
  intro i
  rw [← inner_rotate_left, ← show u i = rotate θ (diagonal i) from rfl,
    inner_sub_right, hc]
  have h := abs_middleOf_le hK hne hd (u i) hx
  change |⟪u i, x⟫ - m i| ≤ ‖u i‖ / 2 at h
  have hn : ‖u i‖ = Real.sqrt 3 := (rotate_norm θ (diagonal i)).trans (norm_diagonal i)
  rw [hn] at h
  exact h

end

end BorsukFormal.Cospherical.ProjectionCertificate

end

section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

noncomputable section

def projectionBound : ℝ := (2 + Real.sqrt 3) / 4

namespace ProjectionCertificate

private theorem sqrt_three_gt_seventeen_tenths : (17/10 : ℝ) < Real.sqrt 3 :=
  (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
    rw [Real.sq_sqrt (by norm_num)]; norm_num)

private theorem projectionBound_pos : 0 < projectionBound := by
  unfold projectionBound
  positivity

private theorem eval_wingBound : eval wingBound = projectionBound := by
  unfold eval wingBound projectionBound
  push_cast
  ring

private theorem eval_middleBound_nonneg : 0 ≤ eval middleBound := by
  simp [eval, middleBound]
  linarith only [sqrt_three_lt_two]

private theorem eval_capBound_nonneg : 0 ≤ eval capBound := by
  simp [eval, capBound]
  linarith only [sqrt_three_lt_two]

private theorem eval_middleBound_le : eval middleBound ≤ projectionBound := by
  simp [eval, middleBound, projectionBound]
  linarith only [sqrt_three_gt_seventeen_tenths]

private theorem eval_capBound_le : 4*eval capBound ≤ projectionBound := by
  simp [eval, capBound, projectionBound]
  linarith only [sqrt_three_gt_seventeen_tenths]

private theorem middle_pair {x y : Space 3} (hx : x ∈ poly middle) (hy : y ∈ poly middle) :
    dist x y ^ 2 ≤ projectionBound := by
  have h := poly_pair_dist_le compact_middle middle_systems eval_middleBound_nonneg middle_bound hx hy
  have hsq := pow_le_pow_left₀ dist_nonneg h 2
  rw [Real.sq_sqrt eval_middleBound_nonneg] at hsq
  exact hsq.trans eval_middleBound_le

private theorem wing_pair {x y : Space 3} (hx : x ∈ poly wing) (hy : y ∈ poly wing) :
    dist x y ^ 2 ≤ projectionBound := by
  have hB : 0 ≤ eval wingBound := eval_wingBound.symm ▸ projectionBound_pos.le
  have h := poly_pair_dist_le compact_wing wing_systems hB wing_bound hx hy
  have hsq := pow_le_pow_left₀ dist_nonneg h 2
  rwa [Real.sq_sqrt hB, eval_wingBound] at hsq

private def capBall : Set (Space 3) := closedBall (realPoint centre) (Real.sqrt (eval capBound))

private theorem capBall_pair {x y : Space 3} (hx : x ∈ capBall) (hy : y ∈ capBall) :
    dist x y ^ 2 ≤ projectionBound := by
  have h := (dist_triangle_right x y (realPoint centre)).trans
    (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy))
  have hsq := pow_le_pow_left₀ dist_nonneg h 2
  have hcalc : (Real.sqrt (eval capBound) + Real.sqrt (eval capBound))^2 =
      4*eval capBound := calc
    _ = 4*(Real.sqrt (eval capBound))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt eval_capBound_nonneg]
  rw [hcalc] at hsq
  exact hsq.trans eval_capBound_le

/-- Reindex so the selected coordinate becomes the first coordinate. -/
private def shift (i : Fin 3) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight i).symm

private theorem shift_apply (i j : Fin 3) (x : Space 3) : shift i x j = x (j+i) := rfl

private theorem octaSize_shift (i : Fin 3) (x : Space 3) : octaSize (shift i x) = octaSize x := by
  fin_cases i <;> simp only [octaSize, shift_apply] <;> norm_num [Fin.add_def] <;> ring

private theorem shift_centre (i : Fin 3) : shift i (realPoint centre) = realPoint centre := by
  have hc (j : Fin 3) : realPoint centre j = 1/4 := by
    fin_cases j <;> norm_num [realPoint, centre]
  ext j
  simp only [shift_apply, hc]

private def blocks : Fin 5 → Set (Space 3) :=
  ![poly middle, (shift 0) ⁻¹' poly wing, (shift 1) ⁻¹' poly wing,
    (shift 2) ⁻¹' poly wing, capBall]

private theorem blocks_wing (i : Fin 3) : blocks (i.castSucc.succ) = (shift i) ⁻¹' poly wing := by
  fin_cases i <;> rfl

private theorem isClosed_blocks (i : Fin 5) : IsClosed (blocks i) := by
  have h (j : Fin 3) : IsClosed ((shift j) ⁻¹' poly wing) :=
    (isClosed_poly _).preimage (shift j).continuous
  fin_cases i
  · exact isClosed_poly _
  · exact h 0
  · exact h 1
  · exact h 2
  · exact isClosed_closedBall

private theorem blocks_pair (i : Fin 5) {x y : Space 3} (hx : x ∈ blocks i) (hy : y ∈ blocks i) :
    dist x y ^ 2 ≤ projectionBound := by
  have h (j : Fin 3) (hx : x ∈ (shift j) ⁻¹' poly wing) (hy : y ∈ (shift j) ⁻¹' poly wing) :
      dist x y ^ 2 ≤ projectionBound := by
    rw [← (shift j).isometry.dist_eq]
    exact wing_pair hx hy
  fin_cases i
  · exact middle_pair hx hy
  · exact h 0 hx hy
  · exact h 1 hx hy
  · exact h 2 hx hy
  · exact capBall_pair hx hy

private theorem mem_some_block {x : Space 3} (hOct : octaSize x ≤ octaRadius)
    (hLower : ∀ j : Fin 3, -1/2 ≤ x j) : ∃ i, x ∈ blocks i := by
  have hL : x ∈ poly lowerFaces := mem_lowerFaces.mpr ⟨hLower 0, hLower 1, hLower 2⟩
  by_cases hsmall : x 0 ≤ 1/10 ∧ x 1 ≤ 1/10 ∧ x 2 ≤ 1/10
  · exact ⟨0, mem_middle.mpr ⟨⟨hOct, hL⟩, hsmall⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => x j) Finset.univ_nonempty
  have hi' (j : Fin 3) : x j ≤ x i := hi j (Finset.mem_univ _)
  have hlarge : 1/10 ≤ x i := by
    by_contra! h
    exact hsmall ⟨(hi' 0).trans h.le, (hi' 1).trans h.le, (hi' 2).trans h.le⟩
  let y := shift i x
  have hy0 : y 0 = x i := by simp [y, shift_apply]
  have hyL : y ∈ poly lowerFaces := by
    exact mem_lowerFaces.mpr ⟨hLower (0+i), hLower (1+i), hLower (2+i)⟩
  have hyO : octaSize y ≤ octaRadius := (octaSize_shift i x).symm ▸ hOct
  have hyLarge : 1/10 ≤ y 0 := hy0.symm ▸ hlarge
  have hy1 : y 1 ≤ y 0 := by simpa only [y, shift_apply, zero_add] using hi' (1+i)
  have hy2 : y 2 ≤ y 0 := by simpa only [y, shift_apply, zero_add] using hi' (2+i)
  by_cases hc : y 1 + y 2 ≤ 1/4
  · refine ⟨i.castSucc.succ, ?_⟩
    rw [blocks_wing]
    exact mem_wing.mpr ⟨⟨⟨hyO, hyL⟩, hyLarge, hy1, hy2⟩, hc⟩
  · have hy : y ∈ capBall := cap_subset_ball
      (mem_cap.mpr ⟨⟨hyO, hyLarge, hy1, hy2⟩, (lt_of_not_ge hc).le⟩)
    refine ⟨4, ?_⟩
    change x ∈ capBall
    rw [capBall, mem_closedBall, ← (shift i).isometry.dist_eq, shift_centre]
    exact mem_closedBall.mp hy

private def reflect (σ : Fin 3 → ℝ) (x : Space 3) : Space 3 :=
  WithLp.toLp 2 (fun i => σ i * x i)

private theorem isometry_reflect (σ : Fin 3 → ℝ) (hσ : ∀ i, (σ i)^2 = 1) :
    Isometry (reflect σ) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change (σ i * x i - σ i * y i)^2 = (x i - y i)^2
  rw [← mul_sub, mul_pow, hσ, one_mul]

private theorem octaSize_reflect (σ : Fin 3 → ℝ) (hσ : ∀ i, |σ i| = 1) (x : Space 3) :
    octaSize (reflect σ x) = octaSize x := by
  change |σ 0*x 0| + |σ 1*x 1| + |σ 2*x 2| = _
  simp [octaSize, abs_mul, hσ]

private theorem exists_lower_reflection {S : Set (Space 3)} (hS : Bornology.IsBounded S)
    (hd : diam S ≤ 1) :
    ∃ σ : Fin 3 → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ x ∈ S, ∀ i, -1/2 ≤ σ i * x i := by
  classical
  have h (i : Fin 3) :
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ S, -1/2 ≤ s * x i := by
    by_cases hi : ∀ x ∈ S, -1/2 ≤ x i
    · exact ⟨1, Or.inl rfl, fun x hx => by simpa only [one_mul] using hi x hx⟩
    · push Not at hi
      obtain ⟨y, hy, hiy⟩ := hi
      refine ⟨-1, Or.inr rfl, ?_⟩
      intro x hx
      have hn := PiLp.norm_apply_le (x-y) i
      change |x i-y i| ≤ ‖x-y‖ at hn
      rw [← dist_eq_norm] at hn
      have hxy := (hn.trans (dist_le_diam_of_mem hS hx hy)).trans hd
      linarith only [(le_abs_self (x i - y i)).trans hxy, hiy]
  choose σ hσ hx using h
  exact ⟨σ, hσ, fun x hx' i => hx i x hx'⟩

end ProjectionCertificate

open ProjectionCertificate

/-- A three-dimensional compact set of diameter at most one has five compact
blocks with all squared distances at most the projection threshold. -/
theorem projection_five_cover {K : Set (Space 3)} (hK : IsCompact K) (hd : diam K ≤ 1) :
    ∃ C : Fin 5 → Set (Space 3),
      (∀ i, IsCompact (C i) ∧ ∀ x ∈ C i, ∀ y ∈ C i, dist x y ^ 2 ≤ projectionBound) ∧
      ⋃ i, C i = K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp⟩
  obtain ⟨f, hf, hOct⟩ := exists_octahedral_isometry hK hne hd
  have hd' : diam (f '' K) ≤ 1 := (hf.diam_image K).symm ▸ hd
  obtain ⟨σ, hσ, hLower⟩ := exists_lower_reflection (hK.image hf.continuous).isBounded hd'
  have hsq (i : Fin 3) : (σ i)^2 = 1 := by rcases hσ i with hi | hi <;> norm_num [hi]
  have habs (i : Fin 3) : |σ i| = 1 := by rcases hσ i with hi | hi <;> norm_num [hi]
  let g := reflect σ ∘ f
  have hg := (isometry_reflect σ hsq).comp hf
  let C (i : Fin 5) := K ∩ g ⁻¹' blocks i
  refine ⟨C, ?_, ?_⟩
  · intro i
    refine ⟨hK.inter_right ((isClosed_blocks i).preimage hg.continuous), ?_⟩
    intro x hx y hy
    rw [← hg.dist_eq]
    exact blocks_pair i hx.2 hy.2
  · refine subset_antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    have ho : octaSize (g x) ≤ octaRadius := (octaSize_reflect σ habs (f x)).symm ▸ hOct x hx
    obtain ⟨i, hi⟩ := mem_some_block ho (hLower (f x) (mem_image_of_mem _ hx))
    exact mem_iUnion.mpr ⟨i, hx, hi⟩

end

end BorsukFormal.Cospherical

end
