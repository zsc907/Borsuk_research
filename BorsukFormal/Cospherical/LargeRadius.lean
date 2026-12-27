module

public import BorsukFormal.Cospherical.Core
public import BorsukFormal.Brouwer
import BorsukFormal.Cospherical.ProjectionCover
import BorsukFormal.Cospherical.LargeRadiusSupport

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

noncomputable section

private theorem threshold_identities :
    let T := Real.sqrt 2 * (Real.sqrt 3 - 1) / 4
    let M₀ := Real.sqrt 2 / 4
    0 < T ∧ 0 ≤ M₀ ∧ M₀^2 = 1/8 ∧ 1-T^2 = projectionBound ∧
      (M₀+T/2)^2 = (1/4)*(1-T^2) := by
  dsimp only
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₃' : 1 < Real.sqrt 3 := by
    by_contra! h
    have := pow_le_pow_left₀ (Real.sqrt_nonneg 3) h 2
    linarith only [h₃, this]
  have hT : (Real.sqrt 2 * (Real.sqrt 3 - 1) / 4)^2 = (2-Real.sqrt 3)/4 := by
    rw [div_pow, mul_pow, h₂]
    linear_combination h₃ / 8
  refine ⟨div_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) (sub_pos.mpr h₃')) (by norm_num),
    by positivity, ?_, ?_, ?_⟩
  · rw [div_pow, h₂]
    norm_num
  · unfold projectionBound
    linarith only [hT]
  · rw [hT]
    calc
      _ = (Real.sqrt 2)^2 * (1 + Real.sqrt 3)^2 / 64 := by ring
      _ = _ := by rw [h₂]; linear_combination h₃ / 32

private theorem norm_sub_inner_smul_sq {e : Space 4} (he : ‖e‖ = 1) (w : Space 4) :
    ‖w - ⟪e,w⟫ • e‖^2 = ‖w‖^2 - ⟪e,w⟫^2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, real_inner_comm w e,
    he, mul_one, sq_abs]
  ring

private theorem unit_edge_height_bound {s M : ℝ} {e x y : Space 4}
    (hM : 0 ≤ M) (he : ‖e‖ = 1)
    (hx : ‖x‖^2 = s) (hy : ‖y‖^2 = s) (hxy : UnitEdge x y)
    (hex : M ≤ ⟪e,x⟫) (hey : M ≤ ⟪e,y⟫) :
    (M + |⟪e,x-y⟫|/2)^2 ≤ (s-1/4)*(1-⟪e,x-y⟫^2) := by
  let d := x-y
  let n : Space 4 := (1/2 : ℝ) • (x+y)
  have hd : ‖d‖ = 1 := (dist_eq_norm x y).symm.trans hxy
  have hdxy : ‖x-y‖^2 = 1 := by rw [show x-y = d from rfl, hd, one_pow]
  rw [norm_sub_sq_real, hx, hy] at hdxy
  have hnorm : ‖n‖^2 = s-1/4 := by
    simp only [n, norm_smul, Real.norm_eq_abs, mul_pow, norm_add_sq_real, hx, hy]
    norm_num
    linarith only [hdxy]
  have hortho : ⟪d,n⟫ = 0 := by
    simp only [d, n, real_inner_smul_right, inner_sub_left, inner_add_right,
      real_inner_self_eq_norm_sq, hx, hy]
    rw [real_inner_comm y x]
    ring
  have hheight : M + |⟪e,d⟫|/2 ≤ ⟪e,n⟫ := by
    rw [show ⟪e,d⟫ = ⟪e,x⟫-⟪e,y⟫ by simp [d, inner_sub_right],
      show ⟪e,n⟫ = (1/2)*(⟪e,x⟫+⟪e,y⟫) by
        simp [n, real_inner_smul_right, inner_add_right, mul_add]]
    rcases le_total ⟪e,x⟫ ⟪e,y⟫ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hex]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hey]
  have hinner : ⟪e-⟪e,d⟫ • d,n⟫ = ⟪e,n⟫ := by
    rw [inner_sub_left, real_inner_smul_left, hortho, mul_zero, sub_zero]
  have hnorm' : ‖e-⟪e,d⟫ • d‖^2 = 1-⟪e,d⟫^2 := by
    simpa only [real_inner_comm d e, he, one_pow] using norm_sub_inner_smul_sq hd e
  have h := hheight.trans (hinner ▸ real_inner_le_norm (e-⟪e,d⟫ • d) n)
  simpa only [mul_pow, hnorm', hnorm, mul_comm (1-⟪e,d⟫^2)] using
    pow_le_pow_left₀ (show 0 ≤ M + |⟪e,d⟫|/2 by positivity) h 2

private theorem strict_projection_criterion {s M z : ℝ}
    (hs : 1/2 ≤ s) (hM : 0 ≤ M) (hnear : s-3/8 ≤ M^2)
    (hstrict : 1/2 < s ∨ s-3/8 < M^2)
    (h : (M+|z|/2)^2 ≤ (s-1/4)*(1-z^2)) : projectionBound < 1-z^2 := by
  let T := Real.sqrt 2 * (Real.sqrt 3 - 1) / 4
  let M₀ := Real.sqrt 2 / 4
  obtain ⟨hT, hM₀, hM₀sq, hB, heq⟩ :
      0 < T ∧ 0 ≤ M₀ ∧ M₀^2 = 1/8 ∧ 1-T^2 = projectionBound ∧
        (M₀+T/2)^2 = (1/4)*(1-T^2) := threshold_identities
  have hMM : M₀ ≤ M := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hM
    linarith only [hM₀sq, hnear, hs]
  by_contra! hn
  have hzsq : T^2 ≤ |z|^2 := by rw [sq_abs]; linarith only [hn, hB]
  have hz : T ≤ |z| := le_of_pow_le_pow_left₀ (n := 2) (by decide) (abs_nonneg _) hzsq
  have hL : (M+T/2)^2 ≤ (M+|z|/2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hz]) 2
  have hR : (s-1/4)*(1-z^2) ≤ (s-1/4)*(1-T^2) :=
    mul_le_mul_of_nonneg_left (by rw [sq_abs] at hzsq; linarith only [hzsq])
      (by linarith only [hs])
  have hell := hL.trans (h.trans hR)
  have hsum : (M^2-(s-3/8)) + T*(M-M₀) + T^2*(s-1/2) ≤ 0 := by
    nlinarith only [hell, heq, hM₀sq]
  have hmid : 0 ≤ T*(M-M₀) := mul_nonneg hT.le (sub_nonneg.mpr hMM)
  rcases hstrict with hs' | hnear'
  · have hpos : 0 < T^2*(s-1/2) := mul_pos (sq_pos_of_ne_zero hT.ne') (sub_pos.mpr hs')
    linarith only [hsum, hnear, hmid, hpos]
  · have hlast : 0 ≤ T^2*(s-1/2) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs)
    linarith only [hsum, hnear', hmid, hlast]

private theorem compactCover_of_strict_support {K : Set (Space 4)} {s : ℝ}
    (hK : IsCompact K) (hd : diam K ≤ 1) (hS : ∀ x ∈ K, ‖x‖^2 = s) (hs : 1/2 ≤ s)
    (a : SphereSupport K) (hstrict : 1/2 < s ∨ s-3/8 < ‖a.closest‖^2) :
    CompactCover K 5 1 := by
  let e : Space 4 := ‖a.closest‖⁻¹ • a.closest
  have hM : 0 < ‖a.closest‖ := norm_pos_iff.mpr a.closest_ne_zero
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hM.ne']
  have hsupp (x : Space 4) (hx : x ∈ K) : ‖a.closest‖ ≤ ⟪e,x⟫ := by
    rw [show e = ‖a.closest‖⁻¹ • a.closest from rfl, real_inner_smul_left, ← div_eq_inv_mul]
    apply (le_div_iff₀ hM).mpr
    simpa only [pow_two] using a.supporting x hx
  let V : Submodule ℝ (Space 4) := ℝ ∙ e
  let _ : Fact (Module.finrank ℝ (Space 4) = 3+1) := ⟨by simp [Space]⟩
  have he' : e ≠ 0 := by intro h; simp [h] at he
  let f : Vᗮ ≃ₗᵢ[ℝ] Space 3 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 he').repr
  let p (x : Space 4) := f (Vᗮ.orthogonalProjectionOnto x)
  have hp : Continuous p := f.continuous.comp Vᗮ.orthogonalProjectionOnto.continuous
  have hsq (x y : Space 4) : dist (p x) (p y)^2 = dist x y^2 - ⟪e,x-y⟫^2 := by
    rw [f.isometry.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
    change ‖(Vᗮ.starProjection (x-y))‖^2 = _
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, he]
    simp only [one_pow, RCLike.ofReal_real_eq_id, id_eq, div_one]
    exact norm_sub_inner_smul_sq he (x-y)
  have hdp : diam (p '' K) ≤ 1 := by
    apply diam_le_of_forall_dist_le (by norm_num)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := (dist_le_diam_of_mem hK.isBounded hx hy).trans hd
    have hsq' := pow_le_pow_left₀ dist_nonneg h 2
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
    linarith only [hsq x y, hsq', sq_nonneg ⟪e,x-y⟫]
  obtain ⟨C, hC, hcov⟩ := projection_five_cover (hK.image hp) hdp
  refine compactCover_of_closed_cover hK hd (fun i => p ⁻¹' C i)
    (fun i => (hC i).1.isClosed.preimage hp) ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_image_of_mem p hx)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · intro i x hx y hy hxy
    have hgt := strict_projection_criterion hs hM.le (a.closest_sq_ge hK.isBounded hd hS) hstrict
      (unit_edge_height_bound hM.le he (hS _ hx.1) (hS _ hy.1) hxy
        (hsupp _ hx.1) (hsupp _ hy.1))
    have hbound := (hC i).2 _ hx.2 _ hy.2
    rw [hsq, show dist x y = 1 from hxy, one_pow] at hbound
    exact hgt.not_ge hbound

private theorem compactCover_of_sharp_support {K : Set (Space 4)} (hK : IsCompact K)
    (hd : diam K ≤ 1) (hS : ∀ x ∈ K, ‖x‖^2 = 1/2) (a : SphereSupport K)
    (he : ‖a.closest‖^2 = 1/2-3/8) : CompactCover K 5 1 := by
  classical
  obtain ⟨hn, hsites⟩ := a.unit_sites_of_sharp hK.isBounded hd hS he
  let z (i : Fin 4) := a.site ((finCongr hn).symm i)
  have hz (i : Fin 4) : z i ∈ K := a.site_mem _
  let u (i : Fin 4) := Real.sqrt 2 • z i
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [u, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, ← pow_two, h₂]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hS _ (hz i)]
      norm_num
    · have hdist : dist (z i) (z j) = 1 :=
        hsites _ _ (fun h => hij ((finCongr hn).symm.injective h))
      have hsq : dist (z i) (z j)^2 = 1 := by rw [hdist, one_pow]
      rw [dist_eq_norm, norm_sub_sq_real, hS _ (hz i), hS _ (hz j)] at hsq
      rw [ite_eq_right hij]
      linarith only [hsq]
  let b : OrthonormalBasis (Fin 4) ℝ (Space 4) :=
    OrthonormalBasis.mk hu
      (hu.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space])).ge
  have hb (i : Fin 4) : b i = u i := congrFun (OrthonormalBasis.coe_mk hu _) i
  have hpos (x : Space 4) (hx : x ∈ K) (i : Fin 4) : 0 ≤ ⟪b i,x⟫ := by
    rw [hb, show u i = Real.sqrt 2 • z i from rfl, real_inner_smul_left]
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    simpa only [sub_self] using inner_ge_radiusSq_sub_half hK.isBounded hd hS (hz i) hx
  let t := Real.sqrt 2 / 4
  have ht : 0 ≤ t := by positivity
  have htsq : t^2 = 1/8 := by dsimp [t]; rw [div_pow, h₂]; norm_num
  have hcover (x : Space 4) (hx : x ∈ K) : ∃ i : Fin 4, t ≤ ⟪b i,x⟫ := by
    by_contra! h
    have hlt (i : Fin 4) : ⟪b i,x⟫^2 < t^2 := pow_lt_pow_left₀ (h i) (hpos x hx i) two_ne_zero
    have hsum : ∑ i : Fin 4, ⟪b i,x⟫^2 < ∑ _i : Fin 4, t^2 :=
      Finset.sum_lt_sum (fun i _ => (hlt i).le) ⟨0, Finset.mem_univ _, hlt 0⟩
    rw [b.sum_sq_inner_right, hS _ hx, htsq] at hsum
    norm_num at hsum
  let C (i : Fin 5) : Set (Space 4) :=
    if hi : i.val < 4 then {x | t ≤ ⟪b ⟨i.val, hi⟩,x⟫} else ∅
  have hC (i : Fin 5) : IsClosed (C i) := by
    by_cases hi : i.val < 4
    · rw [show C i = {x | t ≤ ⟪b ⟨i.val, hi⟩,x⟫} from dite_eq_left hi]
      exact isClosed_le continuous_const (continuous_const.inner continuous_id)
    · simp [C, hi]
  refine compactCover_of_closed_cover hK hd C hC ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    refine mem_iUnion.mpr ⟨i.castSucc, ?_⟩
    simpa only [C, Fin.val_castSucc, dite_eq_left i.isLt, Fin.eta, mem_ofPred_eq] using hi
  · intro i x hx y hy hxy
    have hi : i.val < 4 := by by_contra h; simpa [C, h] using hx.2
    let j : Fin 4 := ⟨i.val, hi⟩
    have hjx : t ≤ ⟪b j,x⟫ := by simpa only [C, dite_eq_left hi, mem_ofPred_eq] using hx.2
    have hjy : t ≤ ⟪b j,y⟫ := by simpa only [C, dite_eq_left hi, mem_ofPred_eq] using hy.2
    have hp : t^2 ≤ ⟪x,y⟫ := calc
      t^2 ≤ ⟪b j,x⟫ * ⟪b j,y⟫ := by rw [pow_two]; exact mul_le_mul hjx hjy ht (hpos _ hx.1 _)
      _ ≤ ∑ i, ⟪b i,x⟫ * ⟪b i,y⟫ :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hpos _ hx.1 i) (hpos _ hy.1 i))
          (Finset.mem_univ j)
      _ = ⟪x,y⟫ := by
        rw [← b.sum_inner_mul_inner x y]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) x]
    have hsq : dist x y^2 = 1 := by rw [show dist x y = 1 from hxy, one_pow]
    rw [dist_eq_norm, norm_sub_sq_real, hS _ hx.1, hS _ hy.1] at hsq
    linarith only [hsq, hp, htsq]

private theorem compactCover_of_large_radiusSq {K : Set (Space 4)} {s : ℝ}
    (hK : IsCompact K) (hd : diam K ≤ 1) (hS : ∀ x ∈ K, ‖x‖^2 = s) (hs : 1/2 ≤ s) :
    CompactCover K 5 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp⟩
  obtain ⟨a⟩ := exists_sphereSupport hK hne hd hS hs
  have ha := a.closest_sq_ge hK.isBounded hd hS
  rcases hs.eq_or_lt with h | h
  · rcases ha.eq_or_lt with ha | ha
    · subst s
      exact compactCover_of_sharp_support hK hd hS a ha.symm
    · exact compactCover_of_strict_support hK hd hS hs a (Or.inr ha)
  · exact compactCover_of_strict_support hK hd hS hs a (Or.inl h)

/-- A compact subset of a sphere in four dimensions admits a strict five-cover
when its diameter is at most one and the squared radius is at least one half. -/
theorem compactCover_of_large_sphere {K : Set (Space 4)} {o : Space 4} {R : ℝ}
    (hK : IsCompact K) (hd : diam K ≤ 1) (hS : K ⊆ sphere o R) (hs : 1/2 ≤ R^2) :
    CompactCover K 5 1 := by
  let f (x : Space 4) := x-o
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [f]
    abel
  have hn (x : Space 4) (hx : x ∈ f '' K) : ‖x‖^2 = R^2 := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hh := mem_sphere.mp (hS hy)
    rw [dist_eq_norm] at hh
    change ‖y-o‖^2 = R^2
    rw [hh]
  have hd' : diam (f '' K) ≤ 1 := (hf.diam_image K).trans_le hd
  obtain ⟨C, hC, hcov⟩ := compactCover_of_large_radiusSq (hK.image hf.continuous) hd' hn hs
  refine compactCover_of_closed_cover hK hd (fun i => f ⁻¹' C i)
    (fun i => (hC i).1.isClosed.preimage hf.continuous) ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_image_of_mem f hx)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · intro i x hx y hy hxy
    have h := dist_le_diam_of_mem (hC i).1.isBounded hx.2 hy.2
    rw [hf.dist_eq, show dist x y = 1 from hxy] at h
    exact (hC i).2.not_ge h

end

end BorsukFormal.Cospherical
