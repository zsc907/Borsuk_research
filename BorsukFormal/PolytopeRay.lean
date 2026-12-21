module

public import BorsukFormal.Brouwer
public import Mathlib.Topology.Order.Lattice

@[expose] public section

open Set Metric Bornology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A polytope described by linear constraints with right-hand side one. -/
def constraintSet (L : ι → E →L[ℝ] ℝ) : Set E := {x | ∀ i, L i x ≤ 1}

theorem zero_mem_constraintSet (L : ι → E →L[ℝ] ℝ) : (0 : E) ∈ constraintSet L := by
  intro i
  rw [map_zero]
  norm_num

theorem convex_constraintSet (L : ι → E →L[ℝ] ℝ) : Convex ℝ (constraintSet L) := by
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 1 := by simpa only [mul_one] using hab

theorem isClosed_constraintSet (L : ι → E →L[ℝ] ℝ) : IsClosed (constraintSet L) := by
  rw [constraintSet, Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_le (L i).continuous continuous_const)

variable [Fintype ι] [Nonempty ι]

/-- The largest of the normalized constraint values. -/
noncomputable def maxConstraint (L : ι → E →L[ℝ] ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => L i x)

theorem continuous_maxConstraint (L : ι → E →L[ℝ] ℝ) : Continuous (maxConstraint L) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => (L i).continuous)

theorem le_maxConstraint (L : ι → E →L[ℝ] ℝ) (x : E) (i : ι) : L i x ≤ maxConstraint L x :=
  Finset.le_sup' (fun i => L i x) (Finset.mem_univ i)

theorem exists_eq_maxConstraint (L : ι → E →L[ℝ] ℝ) (x : E) : ∃ i, L i x = maxConstraint L x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => L i x)
  exact ⟨i, hi.symm⟩

theorem mem_constraintSet_iff (L : ι → E →L[ℝ] ℝ) (x : E) :
    x ∈ constraintSet L ↔ maxConstraint L x ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := exists_eq_maxConstraint L x
    rw [← hi]
    exact hx i
  · intro hx i
    exact (le_maxConstraint L x i).trans hx

private noncomputable def radialClamp (L : ι → E →L[ℝ] ℝ) (x : E) : E :=
    (max 1 (maxConstraint L x))⁻¹ • x

private theorem continuous_radialClamp (L : ι → E →L[ℝ] ℝ) : Continuous (radialClamp L) := by
  have hc : Continuous (fun x => max 1 (maxConstraint L x)) := continuous_const.max (continuous_maxConstraint L)
  exact (hc.inv₀ (fun x => (zero_lt_one.trans_le (le_max_left _ _)).ne')).smul continuous_id

private theorem radialClamp_mem (L : ι → E →L[ℝ] ℝ) (x : E) : radialClamp L x ∈ constraintSet L := by
  intro i
  let t := max 1 (maxConstraint L x)
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  change L i (t⁻¹ • x) ≤ 1
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_one ht]
  exact (le_maxConstraint L x i).trans (le_max_right _ _)

/-- A continuous vector field pointing strictly outwards on each active constraint has a
zero. Brouwer applies directly to the polytope after a radial clamp. -/
theorem exists_zero_of_outward [FiniteDimensional ℝ E]
    (L : ι → E →L[ℝ] ℝ) (hQ : IsCompact (constraintSet L)) {f : E → E} (hf : Continuous f)
    (hout : ∀ x ∈ constraintSet L, ∀ i, L i x = 1 → 0 < L i (f x)) :
    ∃ x ∈ constraintSet L, f x = 0 := by
  let F : C(constraintSet L, constraintSet L) :=
    ⟨fun x => ⟨radialClamp L (x.1 - f x.1), radialClamp_mem L _⟩,
      (((continuous_radialClamp L).comp ((continuous_id.sub hf))).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point (constraintSet L) (convex_constraintSet L) hQ
    ⟨0, zero_mem_constraintSet L⟩ F
  let y := x.1 - f x.1
  let t := max 1 (maxConstraint L y)
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have he : t⁻¹ • y = x.1 := congrArg Subtype.val hx
  have hy : y = t • x.1 := by
    rw [← he, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hy' : f x.1 = (1 - t) • x.1 := by
    change x.1 - f x.1 = t • x.1 at hy
    rw [sub_smul, one_smul, ← hy]
    abel
  refine ⟨x.1, x.2, ?_⟩
  by_cases ht' : t = 1
  · rw [hy', ht', sub_self, zero_smul]
  · have ht₁ : 1 < t := lt_of_le_of_ne (le_max_left ..) (Ne.symm ht')
    have hm : t = maxConstraint L y := by
      rcases le_total (maxConstraint L y) 1 with h | h
      · exact (ht' (max_eq_left h)).elim
      · exact max_eq_right h
    obtain ⟨i, hi⟩ := exists_eq_maxConstraint L y
    rw [← hm, hy, map_smul, smul_eq_mul] at hi
    have hx_i : L i x.1 = 1 := mul_left_cancel₀ ht.ne' (by simpa only [mul_one] using hi)
    have hp := hout x.1 x.2 i hx_i
    rw [hy', map_smul, smul_eq_mul, hx_i, mul_one] at hp
    linarith only [hp, ht₁]

/-- If a vector field points outwards at the active constraints, its values there meet
every positive ray. A compactness margin permits the use of `exists_zero_of_outward`. -/
theorem exists_positive_ray_of_outward [FiniteDimensional ℝ E]
    (L : ι → E →L[ℝ] ℝ) (hQ : IsCompact (constraintSet L)) {f : E → E} (hf : Continuous f)
    (hout : ∀ x ∈ constraintSet L, ∀ i, L i x = 1 → 0 < L i (f x)) {v : E} (hv : ‖v‖ = 1) :
    ∃ x ∈ constraintSet L, ∃ i, L i x = 1 ∧ ∃ t : ℝ, 0 < t ∧ f x = t • v := by
  classical
  by_contra hmiss
  let Q := constraintSet L
  let S := Q ∩ {x | 0 ≤ ⟪v, f x⟫ ∧ f x = ⟪v, f x⟫ • v}
  have hlin : Continuous (fun x => ⟪v, f x⟫) := continuous_const.inner hf
  have hS : IsCompact S := hQ.inter_right
    ((isClosed_le continuous_const hlin).inter (isClosed_eq hf (hlin.smul continuous_const)))
  have hmargin : ∃ ε > 0, ∀ x ∈ S, ε ≤ 1 - maxConstraint L x := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, zero_lt_one, fun x hx => (he ▸ hx).elim⟩
    obtain ⟨x, hx, hm⟩ := hS.exists_isMaxOn hne (continuous_maxConstraint L).continuousOn
    have hlt : maxConstraint L x < 1 := by
      apply lt_of_le_of_ne ((mem_constraintSet_iff L x).mp hx.1)
      intro hmax
      obtain ⟨i, hi⟩ := exists_eq_maxConstraint L x
      have hix : L i x = 1 := hi.trans hmax
      have hp := hout x hx.1 i hix
      have hvf : 0 < ⟪v, f x⟫ := by
        apply lt_of_le_of_ne hx.2.1
        intro hz
        have hzero : f x = 0 := hx.2.2.trans (by rw [← hz, zero_smul])
        simp [hzero] at hp
      exact hmiss ⟨x, hx.1, i, hix, ⟪v, f x⟫, hvf, hx.2.2⟩
    exact ⟨1 - maxConstraint L x, sub_pos.mpr hlt, fun y hy => sub_le_sub_left (hm hy) _⟩
  obtain ⟨ε, hε, hεs⟩ := hmargin
  obtain ⟨z, hz, hmax⟩ := hQ.exists_isMaxOn ⟨0, zero_mem_constraintSet L⟩ hf.norm.continuousOn
  let M := (‖f z‖ + 1) / ε
  have hM : 0 < M := div_pos (by positivity) hε
  let g (x : E) := f x - (M * (1 - maxConstraint L x)) • v
  have hg : Continuous g := hf.sub ((continuous_const.mul
    (continuous_const.sub (continuous_maxConstraint L))).smul continuous_const)
  have houtg (x : E) (hx : x ∈ constraintSet L) (i : ι) (hi : L i x = 1) : 0 < L i (g x) := by
    have hM' : maxConstraint L x = 1 :=
      le_antisymm ((mem_constraintSet_iff L x).mp hx) (hi ▸ le_maxConstraint L x i)
    simpa only [g, hM', sub_self, mul_zero, zero_smul, sub_zero] using hout x hx i hi
  obtain ⟨x, hx, hzero⟩ := exists_zero_of_outward L hQ hg houtg
  let t := M * (1 - maxConstraint L x)
  have ht : 0 ≤ t := mul_nonneg hM.le (sub_nonneg.mpr ((mem_constraintSet_iff L x).mp hx))
  have he : f x = t • v := sub_eq_zero.mp hzero
  have hi : ⟪v, f x⟫ = t := by
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  have hxS : x ∈ S := ⟨hx, hi.symm ▸ ht, by rw [hi]; exact he⟩
  have hlo : M * ε ≤ t := mul_le_mul_of_nonneg_left (hεs x hxS) hM.le
  have hm : M * ε = ‖f z‖ + 1 := div_mul_cancel₀ _ hε.ne'
  have hnorm : ‖f x‖ = t := by rw [he, norm_smul, Real.norm_of_nonneg ht, hv, mul_one]
  have hhi : ‖f x‖ ≤ ‖f z‖ := hmax hx
  linarith only [hlo, hm, hnorm, hhi]

end BorsukFormal
