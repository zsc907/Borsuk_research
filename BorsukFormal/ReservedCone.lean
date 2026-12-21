module

public import BorsukFormal.RotationAvoidance
public import BorsukFormal.UnequalChord
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Apply the same isometric change of coordinates to every cone of the cover. -/
def AcuteConeCover.pullback {N : ℕ} (D : AcuteConeCover X N) (f : W ≃ₗᵢ[ℝ] X) : AcuteConeCover W N where
  cone i := f ⁻¹' D.cone i
  closed i := (D.closed i).preimage f.continuous
  zero_mem i := by simpa only [mem_preimage, map_zero] using D.zero_mem i
  smul_mem i := by
    intro t ht x hx
    change f (t • x) ∈ D.cone i
    rw [map_smul]
    exact D.smul_mem i ht hx
  acute i x hx y hy := by
    rw [← f.inner_map_map x y]
    exact D.acute i _ hx _ hy
  cover x := D.cover (f x)

/-- A compact acute subset of the unit sphere lies in an open hemisphere. -/
private theorem exists_positive_dot {S : Set W} (hS : IsCompact S)
    (hunit : ∀ x ∈ S, ‖x‖ = 1) (hacute : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪x, y⟫) :
    ∃ a : W, ∀ x ∈ S, 0 < ⟪a, x⟫ := by
  classical
  let V (s : S) : Set W := {x | 0 < ⟪(s : W), x⟫}
  have hV (s : S) : IsOpen (V s) := by
    have hc : Continuous (fun x : W => ⟪(s : W), x⟫) := continuous_const.inner continuous_id
    exact isOpen_lt continuous_const hc
  have hcov : S ⊆ ⋃ s, V s := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change 0 < ⟪x, x⟫
    simp [hunit x hx]
  obtain ⟨I, hI⟩ := hS.elim_finite_subcover V hV hcov
  refine ⟨∑ i ∈ I, (i : W), ?_⟩
  intro x hx
  obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hI hx)
  rw [sum_inner]
  have hn (i : S) (_ : i ∈ I) : 0 ≤ ⟪(i : W), x⟫ := hacute _ i.2 x hx
  exact (show 0 < ⟪(i : W), x⟫ from hix).trans_le (Finset.single_le_sum hn hi)

private theorem isOpen_negative_dot {S : Set W} (hS : IsCompact S) :
    IsOpen {a : W | ∀ x ∈ S, ⟪a, x⟫ < 0} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let B : Set (W × S) := {p | 0 ≤ ⟪p.1, p.2.1⟫}
  have hc : Continuous (fun p : W × S => ⟪p.1, p.2.1⟫) :=
    continuous_fst.inner (continuous_subtype_val.comp continuous_snd)
  have hB : IsClosed B := isClosed_le continuous_const hc
  have hclosed := isClosedMap_fst_of_compactSpace B hB
  convert hclosed.isOpen_compl using 1
  ext a
  constructor
  · intro h hc
    obtain ⟨⟨b, x⟩, hx, rfl⟩ := hc
    exact (h x.1 x.2).not_ge hx
  · intro ha x hx
    exact lt_of_not_ge (fun hh => ha ⟨(a, ⟨x, hx⟩), hh, rfl⟩)

private theorem exists_reserve_orientation {k N : ℕ} (D : AcuteConeCover (Space k) N)
    (i₀ : Fin N) {P : Set (Space k)}
    (hP : ∀ x ∈ P, ‖x‖ = 1)
    (hhalf : P = ∅ ∨ ∃ a : Space k, a ≠ 0 ∧ ∀ x ∈ P, 0 ≤ ⟪a, x⟫) :
    ∃ O : Set (Ortho k), IsOpen O ∧ O.Nonempty ∧
      ∀ g ∈ O, ∀ x ∈ P, orthoIsometry g x ∉ D.cone i₀ := by
  rcases hhalf with rfl | ⟨a, ha, hhalf⟩
  · exact ⟨univ, isOpen_univ, ⟨1, mem_univ _⟩, fun _ _ _ hx => hx.elim⟩
  let S := D.cone i₀ ∩ sphere (0 : Space k) 1
  have hS : IsCompact S := (isCompact_sphere _ _).inter_left (D.closed i₀)
  have hunit (x) (hx : x ∈ S) : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx.2
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨univ, isOpen_univ, ⟨1, mem_univ _⟩, ?_⟩
    intro g _ x hx hmem
    have hxS : orthoIsometry g x ∈ S := ⟨hmem, by
      rw [mem_sphere, dist_zero_right, (orthoIsometry g).norm_map, hP x hx]⟩
    rw [hSe] at hxS
    exact hxS.elim
  obtain ⟨a', ha'⟩ := exists_positive_dot hS hunit (fun x hx y hy => D.acute i₀ x hx.1 y hy.1)
  have ha'₀ : a' ≠ 0 := by
    obtain ⟨x, hx⟩ := hSne
    intro hz
    simpa [hz] using ha' x hx
  let b : Space k := -((‖a‖ / ‖a'‖) • a')
  have hb : ‖b‖ = ‖a‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha'₀)]
  let O : Set (Ortho k) := (fun g => orthoIsometry g a) ⁻¹' {c | ∀ x ∈ S, ⟪c, x⟫ < 0}
  have hO : IsOpen O := (isOpen_negative_dot hS).preimage (continuous_orthoIsometry_apply a)
  have hOne : O.Nonempty := by
    obtain ⟨g, hg⟩ := orthoIsometry_surjective ((ℝ ∙ (a - b))ᗮ.reflection)
    refine ⟨g, ?_⟩
    change ∀ x ∈ S, ⟪orthoIsometry g a, x⟫ < 0
    rw [hg, Submodule.reflection_sub hb.symm]
    intro x hx
    have hpos : 0 < ‖a‖ / ‖a'‖ := div_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr ha'₀)
    simp only [b, inner_neg_left, real_inner_smul_left, neg_lt_zero]
    exact mul_pos hpos (ha' x hx)
  refine ⟨O, hO, hOne, ?_⟩
  intro g hg x hx hmem
  have hxS : orthoIsometry g x ∈ S := ⟨hmem, by
    rw [mem_sphere, dist_zero_right, (orthoIsometry g).norm_map, hP x hx]⟩
  have h := hg (orthoIsometry g x) hxS
  rw [(orthoIsometry g).inner_map_map] at h
  exact h.not_ge (hhalf x hx)

/-- Choose an orientation that reserves one block and excludes all specified orthogonal
pairs from every block. -/
theorem AcuteConeCover.exists_oriented {k N : ℕ} (D : AcuteConeCover (Space k) N)
    (hk : 2 ≤ k) (i₀ : Fin N) {P : Set (Space k)} (hP : ∀ x ∈ P, ‖x‖ = 1)
    (hhalf : P = ∅ ∨ ∃ a : Space k, a ≠ 0 ∧ ∀ x ∈ P, 0 ≤ ⟪a, x⟫)
    {ι : Type*} [Fintype ι] (U V : ι → Set (Space k))
    (hUV : ∀ i, ∀ u ∈ U i, ∀ v ∈ V i, 0 ≤ ⟪u, v⟫) :
    ∃ G : AcuteConeCover (Space k) N, Disjoint P (G.cone i₀) ∧
      ∀ i j u, u ∈ U i → ∀ v ∈ V i, IsFrame (u, v) → ¬(u ∈ G.cone j ∧ v ∈ G.cone j) := by
  obtain ⟨O, hO, hOne, hreserve⟩ := exists_reserve_orientation D i₀ hP hhalf
  obtain ⟨g, hg, havoid⟩ := exists_rotation_avoiding_orthogonal_pairs hk U V D.cone hUV D.acute hO hOne
  refine ⟨D.pullback (orthoIsometry g), Set.disjoint_left.mpr ?_, havoid⟩
  intro x hx
  exact hreserve g hg x hx

/-- Choose the orientation after identifying an abstract transverse space with coordinate
space. -/
theorem AcuteConeCover.exists_oriented_via {k N : ℕ} (D : AcuteConeCover (Space k) N)
    (hk : 2 ≤ k) (f : W ≃ₗᵢ[ℝ] Space k) (i₀ : Fin N) {P : Set W} (hP : ∀ x ∈ P, ‖x‖ = 1)
    (hhalf : P = ∅ ∨ ∃ a : W, a ≠ 0 ∧ ∀ x ∈ P, 0 ≤ ⟪a, x⟫)
    {ι : Type*} [Fintype ι] (U V : ι → Set W) (hUV : ∀ i, ∀ u ∈ U i, ∀ v ∈ V i, 0 ≤ ⟪u, v⟫) :
    ∃ G : AcuteConeCover W N, Disjoint P (G.cone i₀) ∧
      ∀ i j u, u ∈ U i → ∀ v ∈ V i, IsFrame (u, v) → ¬(u ∈ G.cone j ∧ v ∈ G.cone j) := by
  have hP' : ∀ x ∈ f '' P, ‖x‖ = 1 := by
    rintro x ⟨y, hy, rfl⟩
    exact (f.norm_map y).trans (hP y hy)
  have hhalf' : f '' P = ∅ ∨ ∃ a : Space k, a ≠ 0 ∧ ∀ x ∈ f '' P, 0 ≤ ⟪a, x⟫ := by
    rcases hhalf with h | ⟨a, ha, h⟩
    · left
      rw [h, image_empty]
    · refine Or.inr ⟨f a, ?_, ?_⟩
      · exact fun hh => ha (f.injective (hh.trans (map_zero f).symm))
      · rintro _ ⟨x, hx, rfl⟩
        rw [f.inner_map_map]
        exact h x hx
  have hUV' (i) : ∀ u ∈ f '' U i, ∀ v ∈ f '' V i, 0 ≤ ⟪u, v⟫ := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [f.inner_map_map]
    exact hUV i u hu v hv
  obtain ⟨G, hG, havo⟩ := D.exists_oriented hk i₀ hP' hhalf' (fun i => f '' U i) (fun i => f '' V i) hUV'
  refine ⟨G.pullback f, Set.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hxc
    exact Set.disjoint_left.mp hG (mem_image_of_mem _ hx) hxc
  · intro i j u hu v hv hf hcon
    have hf' : IsFrame (f u, f v) :=
      ⟨(f.norm_map u).trans hf.1, (f.norm_map v).trans hf.2.1, (f.inner_map_map u v).trans hf.2.2⟩
    exact havo i j (f u) (mem_image_of_mem _ hu) (f v) (mem_image_of_mem _ hv) hf' hcon

end BorsukFormal
