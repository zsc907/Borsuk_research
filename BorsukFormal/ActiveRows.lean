module

public import BorsukFormal.PolytopeCones
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- A polyhedron with a finitely indexed list of linear normal vectors and bounds. -/
def normalPolyhedron (a : ι → E) (b : ι → ℝ) : Set E := {x | ∀ i, ⟪a i, x⟫ ≤ b i}

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem isClosed_normalPolyhedron (a : ι → E) (b : ι → ℝ) : IsClosed (normalPolyhedron a b) := by
  rw [normalPolyhedron, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const

omit [FiniteDimensional ℝ E] in
/-- A nonzero common null direction of the active rows excludes extremality. -/
theorem not_extreme_of_active_kernel (a : ι → E) (b : ι → ℝ) {x u : E}
    (hx : x ∈ normalPolyhedron a b) (hu : u ≠ 0)
    (hk : ∀ i, ⟪a i, x⟫ = b i → ⟪a i, u⟫ = 0) :
    x ∉ (normalPolyhedron a b).extremePoints ℝ := by
  classical
  let δ (i : ι) : ℝ := if ⟪a i, x⟫ = b i then 1 else
    (b i - ⟪a i, x⟫) / (1 + |⟪a i, u⟫|)
  have hp (i : ι) : 0 < δ i := by
    by_cases hi : ⟪a i, x⟫ = b i
    · simp [δ, hi]
    · rw [show δ i = _ from ite_eq_right hi]
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hx i) hi)) (by positivity)
  have heps : ∃ ε > 0, ∀ i, ε ≤ δ i := by
    rcases Finset.univ.eq_empty_or_nonempty (α := ι) with he | hne
    · exact ⟨1, zero_lt_one, fun i => False.elim (by simpa [he] using Finset.mem_univ i)⟩
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne δ
      exact ⟨δ i, hp i, fun j => hi ▸ Finset.inf'_le δ (Finset.mem_univ j)⟩
  obtain ⟨ε, hε, hεi⟩ := heps
  have hΔ (i : ι) : ε * |⟪a i, u⟫| ≤ b i - ⟪a i, x⟫ := by
    by_cases hi : ⟪a i, x⟫ = b i
    · rw [hk i hi, hi, abs_zero, mul_zero, sub_self]
    · have h := hεi i
      rw [show δ i = _ from ite_eq_right hi, le_div_iff₀ (by positivity : 0 < 1 + |⟪a i, u⟫|)] at h
      linarith only [h, hε]
  have hp' : x + ε • u ∈ normalPolyhedron a b := by
    intro i
    rw [inner_add_right, real_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left (le_abs_self ⟪a i, u⟫) hε.le
    linarith only [hmul, hΔ i]
  have hn' : x - ε • u ∈ normalPolyhedron a b := by
    intro i
    rw [inner_sub_right, real_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_abs ⟪a i, u⟫) hε.le
    linarith only [hmul, hΔ i]
  have hxseg : x ∈ openSegment ℝ (x + ε • u) (x - ε • u) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  intro h
  have hh := h.2 hp' hn' hxseg
  have hz : ε • u = 0 := by
    rw [← add_right_inj x, add_zero]
    simpa only [add_comm] using hh
  exact hu ((smul_eq_zero.mp hz).resolve_left hε.ne')

/-- Some `finrank` active rows determine every extreme point uniquely. -/
theorem exists_determining_active_rows (a : ι → E) (b : ι → ℝ) {x : E}
    (hx : x ∈ (normalPolyhedron a b).extremePoints ℝ) :
    ∃ I : Finset ι, I.card = Module.finrank ℝ E ∧ (∀ i ∈ I, ⟪a i, x⟫ = b i) ∧
      (∀ u : E, (∀ i ∈ I, ⟪a i, u⟫ = 0) → u = 0) := by
  classical
  let S : Set E := a '' {i | ⟪a i, x⟫ = b i}
  have hspan : Submodule.span ℝ S = ⊤ := by
    by_contra h
    have hn : (Submodule.span ℝ S)ᗮ ≠ ⊥ := fun he => h (Submodule.orthogonal_eq_bot_iff.mp he)
    obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    apply not_extreme_of_active_kernel a b hx.1 hne _ hx
    intro i hi
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_image_of_mem a hi)) hu
  obtain ⟨T, hTS, hTspan, hTli⟩ := exists_linearIndependent ℝ S
  have htfinite : T.Finite := hTli.setFinite
  let : Fintype T := htfinite.fintype
  have hchoose (t : T) : ∃ i, ⟪a i, x⟫ = b i ∧ a i = t.1 := hTS t.2
  choose j hj₁ hj₂ using hchoose
  have hj : Function.Injective j := by
    intro u v he
    apply Subtype.ext
    exact (hj₂ u).symm.trans ((congrArg a he).trans (hj₂ v))
  let e : T ↪ ι := ⟨j, hj⟩
  let I := Finset.univ.map e
  have hTc : Fintype.card T = Module.finrank ℝ E := by
    rw [← finrank_span_eq_card hTli, Subtype.range_coe, hTspan, hspan, finrank_top]
  refine ⟨I, by simpa only [I, Finset.card_map, Finset.card_univ] using hTc, ?_, ?_⟩
  · intro i hi
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
    exact hj₁ t
  · intro u hu
    have huT : u ∈ (Submodule.span ℝ T)ᗮ := by
      let A := (innerSL ℝ u : E →L[ℝ] ℝ).ker
      have hTA : Submodule.span ℝ T ≤ A := by
        apply Submodule.span_le.mpr
        intro t ht
        have h : ⟪a (j ⟨t, ht⟩), u⟫ = 0 := hu _ (Finset.mem_map.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩)
        rw [hj₂] at h
        change ⟪u, t⟫ = 0
        rwa [real_inner_comm]
      refine (Submodule.mem_orthogonal' _ _).mpr ?_
      intro v hv
      exact hTA hv
    rw [hTspan, hspan, Submodule.top_orthogonal_eq_bot] at huT
    exact huT

omit [FiniteDimensional ℝ E] [Fintype ι] in
/-- If the common kernel of the active rows is zero, the feasible point is extreme. -/
theorem extreme_of_determining_rows (a : ι → E) (b : ι → ℝ) {x : E}
    (hx : x ∈ normalPolyhedron a b)
    (hker : ∀ u : E, (∀ i, ⟪a i, x⟫ = b i → ⟪a i, u⟫ = 0) → u = 0) :
    x ∈ (normalPolyhedron a b).extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  intro y hy z hz hseg
  have h₀ : y - x = 0 := hker (y - x) fun i hi => by
    obtain ⟨s, t, hs, ht, hsum, he⟩ := hseg
    have hc := congrArg (fun w => ⟪a i, w⟫) he
    simp only [inner_add_right, real_inner_smul_right, hi] at hc
    have ha : ⟪a i, y⟫ = b i := by
      apply le_antisymm (hy i)
      by_contra! hlt
      have hpos := mul_pos hs (sub_pos.mpr hlt)
      have hnonneg := mul_nonneg ht.le (sub_nonneg.mpr (hz i))
      have hb : (s + t) * b i = b i := by rw [hsum, one_mul]
      nlinarith only [hpos, hnonneg, hc, hb]
    rw [inner_sub_right, ha, hi, sub_self]
  exact sub_eq_zero.mp h₀

end BorsukFormal
