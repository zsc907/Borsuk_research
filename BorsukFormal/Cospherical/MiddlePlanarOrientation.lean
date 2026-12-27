module

public import BorsukFormal.Cospherical.ClosedQuadrantsOrientation

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_map_to_unit (hdim : Module.finrank ℝ E = 2)
    {u : E} (hu : u ≠ 0) {e : Space 2} (he : ‖e‖ = 1) :
    ∃ f : E ≃ₗᵢ[ℝ] Space 2, f (‖u‖⁻¹ • u) = e ∧
      ∀ y, ⟪e,f y⟫ = ‖u‖⁻¹ * ⟪u,y⟫ := by
  obtain ⟨g⟩ : Nonempty (E ≃ₗᵢ[ℝ] Space 2) := by
    rw [← hdim]
    exact ⟨(stdOrthonormalBasis ℝ E).repr⟩
  let a := g (‖u‖⁻¹ • u)
  let r := (ℝ ∙ (a - e))ᗮ.reflection
  have hra : r a = e := Submodule.reflection_sub (by rw [show ‖a‖ = 1 from
    (g.norm_map _).trans (norm_smul_inv_norm hu), he])
  refine ⟨g.trans r, hra, fun y => ?_⟩
  rw [← hra]
  change ⟪r (g (‖u‖⁻¹ • u)), r (g y)⟫ = _
  rw [r.inner_map_map, g.inner_map_map, real_inner_smul_left]

private theorem exists_firstAxis_isometry_aux (hdim : Module.finrank ℝ E = 2)
    {u : E} (hu : u ≠ 0) :
    ∃ f : E ≃ₗᵢ[ℝ] Space 2, (∀ y, f y 0 = ‖u‖⁻¹ * ⟪u,y⟫) ∧ f u 1 = 0 := by
  let e : Space 2 := EuclideanSpace.single 0 1
  obtain ⟨f,hf,hinner⟩ := exists_map_to_unit hdim hu (e := e) (by simp [e])
  refine ⟨f, ?_, ?_⟩
  · intro y
    simpa [e, space_inner_eq_sum, Fin.sum_univ_two] using hinner y
  · have hc : ‖u‖⁻¹ * f u 1 = 0 := by
      simpa [e, map_smul, PiLp.smul_apply] using congrArg (fun x : Space 2 => x 1) hf
    exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hu))

/-- Choose an isometric coordinate chart with the prescribed first-axis direction. -/
theorem exists_firstAxis_isometry (hdim : Module.finrank ℝ E = 2) {u : E} (hu : u ≠ 0) :
    ∃ f : E ≃ₗᵢ[ℝ] Space 2, ∀ y, f y 0 = ‖u‖⁻¹ * ⟪u,y⟫ := by
  obtain ⟨f,hf,_⟩ := exists_firstAxis_isometry_aux hdim hu
  exact ⟨f,hf⟩

/-- A closed quadrant can avoid a weak negative halfspace's nonzero directions. -/
theorem exists_quadrant_avoiding_weak_halfspace (hdim : Module.finrank ℝ E = 2)
    {D : Set E} {u : E} (h0 : 0 ∉ closure D) (hu : u ≠ 0)
    (h : ∀ d ∈ D, ⟪u,d⟫ ≤ 0) :
    ∃ f : E ≃ₗᵢ[ℝ] Space 2, ∃ i : Fin 4, Disjoint (closure D) ((coordinateQuadrants.pullback f).cone i) := by
  let d : Space 2 := WithLp.toLp 2 ![1,1]
  have hd : d ≠ 0 := by
    intro h
    have hh := congrArg (fun x : Space 2 => x 0) h
    norm_num [d] at hh
  obtain ⟨f,_,hf⟩ := exists_map_to_unit hdim hu (e := ‖d‖⁻¹ • d) (norm_smul_inv_norm hd)
  refine ⟨f,0,Set.disjoint_left.mpr ?_⟩
  intro x hx hq
  have hclosed : IsClosed {y : E | ⟪u,y⟫ ≤ 0} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hxH : ⟪u,x⟫ ≤ 0 := closure_minimal h hclosed hx
  obtain ⟨hx₀,hx₁⟩ := (mem_quadrant_zero _).1 hq
  have hdot : ‖d‖⁻¹ * (f x 0 + f x 1) ≤ 0 := by
    have heq := hf x
    rw [real_inner_smul_left, space_inner_eq_sum, Fin.sum_univ_two] at heq
    have hs : d 0 * f x 0 + d 1 * f x 1 = f x 0 + f x 1 := by simp [d]
    rw [hs] at heq
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hxH
  have hsum := nonpos_of_mul_nonpos_right hdot (inv_pos.mpr (norm_pos_iff.mpr hd))
  have hfx : f x = 0 := by
    ext j
    fin_cases j
    · exact (show f x 0 = 0 by linarith only [hx₀,hx₁,hsum])
    · exact (show f x 1 = 0 by linarith only [hx₀,hx₁,hsum])
  have : x = 0 := f.injective (hfx.trans (map_zero f).symm)
  exact h0 (this ▸ hx)

/-- A finite family of nonzero directions strictly on one side of a line, with at most
one exception, misses a closed quadrant in some orientation. -/
theorem exists_quadrant_avoiding_finite_with_exception (hdim : Module.finrank ℝ E = 2)
    {D : Set E} (hD : D.Finite) (h0 : 0 ∉ D) {a u : E}
    (hstrict : ∀ d ∈ D, d ≠ a → ⟪u,d⟫ < 0) :
    ∃ f : E ≃ₗᵢ[ℝ] Space 2, ∃ i : Fin 4,
      Disjoint (closure D) ((coordinateQuadrants.pullback f).cone i) := by
  let H := D \ {a}
  let O : Set E := ⋂ d ∈ H, {v | ⟪v,d⟫ < 0}
  have hO : IsOpen O := (hD.subset (show H ⊆ D from sdiff_subset)).isOpen_biInter
    (fun d _ => isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  have huO : u ∈ O := mem_iInter₂.mpr fun d hd => hstrict d hd.1 hd.2
  let L := ℝ ∙ a
  have hL : L ≠ ⊤ := by
    intro h
    have hf : Module.finrank ℝ L = 2 := by rw [h, finrank_top, hdim]
    by_cases ha : a = 0
    · have hL₀ : L = ⊥ := by simp [L,ha]
      rw [hL₀, finrank_bot] at hf
      omega
    · have hL₁ : Module.finrank ℝ L = 1 := finrank_span_singleton ha
      omega
  have hdense : Dense (L : Set E)ᶜ := by
    rw [← interior_compl_eq_empty_iff_dense, compl_compl, ← not_nonempty_iff_eq_empty]
    intro h
    exact hL (L.eq_top_of_nonempty_interior' h)
  obtain ⟨v,hvO,hvL⟩ := hdense.inter_open_nonempty O hO ⟨u,huO⟩
  have hv : v ≠ 0 := fun h => hvL (h ▸ L.zero_mem)
  obtain ⟨f,hf,hfv⟩ := exists_firstAxis_isometry_aux hdim hv
  have hside : ∀ x ∈ D, x ≠ a → f x 0 < 0 := by
    intro x hx hxa
    rw [hf]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hv))
      (mem_iInter₂.mp hvO x ⟨hx,hxa⟩)
  rw [hD.isClosed.closure_eq]
  by_cases ha : a ∈ D
  · have han : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hfay : f a 1 ≠ 0 := by
      intro he
      have hfax : f a 0 ≠ 0 := by
        intro hx
        apply han
        apply f.injective
        rw [map_zero]
        ext j
        fin_cases j
        · exact hx
        · exact he
      apply hvL
      refine Submodule.mem_span_singleton.mpr ⟨f v 0 / f a 0, f.injective ?_⟩
      rw [map_smul]
      ext j
      fin_cases j
      · change (f v 0 / f a 0) * f a 0 = f v 0
        exact div_mul_cancel₀ _ hfax
      · change (f v 0 / f a 0) * f a 1 = f v 1
        rw [he,hfv,mul_zero]
    rcases lt_or_gt_of_ne hfay with hneg | hpos
    · refine ⟨f,0,Set.disjoint_left.mpr ?_⟩
      intro x hx hq
      obtain ⟨hx₀,hx₁⟩ := (mem_quadrant_zero _).1 hq
      by_cases hxa : x = a
      · exact hneg.not_ge (hxa ▸ hx₁)
      · exact (hside x hx hxa).not_ge hx₀
    · refine ⟨f,1,Set.disjoint_left.mpr ?_⟩
      intro x hx hq
      obtain ⟨hx₀,hx₁⟩ := (mem_quadrant_one _).1 hq
      by_cases hxa : x = a
      · exact hpos.not_ge (hxa ▸ hx₁)
      · exact (hside x hx hxa).not_ge hx₀
  · refine ⟨f,0,Set.disjoint_left.mpr ?_⟩
    intro x hx hq
    exact (hside x hx (fun h => ha (h ▸ hx))).not_ge ((mem_quadrant_zero _).1 hq).1

end BorsukFormal.Cospherical
