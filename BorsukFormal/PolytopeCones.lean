module

public import BorsukFormal.PolytopeRay
public import BorsukFormal.UnequalChord
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal

variable {E ρ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ρ]

/- A representation with zero coefficients off the selected facet simplifies both the
closure proof and the later construction of continuous weights. -/
def finiteCone (y : ρ → E) (active : ρ → Prop) : Set E :=
  {x | ∃ a : ρ → ℝ, (∀ j, 0 ≤ a j) ∧ (∀ j, ¬ active j → a j = 0) ∧ ∑ j, a j • y j = x}

theorem zero_mem_finiteCone (y : ρ → E) (active : ρ → Prop) : (0 : E) ∈ finiteCone y active :=
  ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩

theorem smul_mem_finiteCone {y : ρ → E} {active : ρ → Prop} {t : ℝ} (ht : 0 ≤ t)
    {x : E} (hx : x ∈ finiteCone y active) : t • x ∈ finiteCone y active := by
  obtain ⟨a, ha₁, ha₂, rfl⟩ := hx
  refine ⟨fun j => t * a j, fun j => mul_nonneg ht (ha₁ j), fun j hj => by simp [ha₂ j hj], ?_⟩
  simp only [Finset.smul_sum, smul_smul]

theorem finiteCone_acute {y : ρ → E} {active : ρ → Prop}
    (h : ∀ a b, active a → active b → 0 ≤ ⟪y a, y b⟫) :
    ∀ x ∈ finiteCone y active, ∀ z ∈ finiteCone y active, 0 ≤ ⟪x, z⟫ := by
  rintro x ⟨a, ha₁, ha₂, rfl⟩ z ⟨b, hb₁, hb₂, rfl⟩
  rw [sum_inner]
  apply Finset.sum_nonneg
  intro i _
  rw [real_inner_smul_left]
  by_cases hi : active i
  · rw [inner_sum]
    apply mul_nonneg (ha₁ i)
    apply Finset.sum_nonneg
    intro j _
    rw [real_inner_smul_right]
    by_cases hj : active j
    · exact mul_nonneg (hb₁ j) (h i j hi hj)
    · rw [hb₂ j hj, zero_mul]
  · rw [ha₂ i hi, zero_mul]

theorem isClosed_finiteCone {y : ρ → E} {active : ρ → Prop} (L : E →L[ℝ] ℝ)
    (hpos : ∀ j, active j → 0 < L (y j)) : IsClosed (finiteCone y active) := by
  classical
  apply IsSeqClosed.isClosed
  intro s x hs hx
  choose a ha₁ ha₂ haeq using hs
  let M := max 1 (L x + 1)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let b (j : ρ) : ℝ := if active j then M / L (y j) else 0
  let B : Set (ρ → ℝ) := {a | (∀ j, a j ∈ Icc 0 (b j)) ∧ ∀ j, ¬ active j → a j = 0}
  let U : Set (ρ → ℝ) := ⋂ j, ⋂ (_ : ¬ active j), {a | a j = 0}
  have hU : IsClosed U := isClosed_iInter
    (fun j => isClosed_iInter (fun _ => isClosed_eq (continuous_apply j) continuous_const))
  have hB : IsCompact B := by
    have hbox := isCompact_univ_pi (fun j => isCompact_Icc (a := (0 : ℝ)) (b := b j))
    convert hbox.inter_right hU using 1
    ext a
    simp only [B, U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_iInter]
  have hLs := (L.continuous.tendsto x).comp hx
  have hev : ∀ᶠ n in atTop, L (s n) < M := hLs.eventually
    (gt_mem_nhds (lt_of_lt_of_le (lt_add_one (L x)) (le_max_right ..)))
  have hsub : ∀ᶠ n in atTop, a n ∈ B := hev.mono (fun n hLn => by
    have hsum := congrArg L (haeq n)
    simp only [map_sum, map_smul, smul_eq_mul] at hsum
    have hnonneg (j : ρ) (_ : j ∈ Finset.univ) : 0 ≤ a n j * L (y j) := by
      by_cases hj : active j
      · exact mul_nonneg (ha₁ n j) (hpos j hj).le
      · rw [ha₂ n j hj, zero_mul]
    refine ⟨fun j => ⟨ha₁ n j, ?_⟩, ha₂ n⟩
    by_cases hj : active j
    · rw [show b j = _ from ite_eq_left hj, le_div_iff₀ (hpos j hj)]
      exact (Finset.single_le_sum hnonneg (Finset.mem_univ j)).trans (hsum ▸ hLn.le)
    · exact le_of_eq (by rw [ha₂ n j hj, show b j = 0 from ite_eq_right hj]))
  obtain ⟨c, hc, φ, hφ, hl⟩ := hB.tendsto_subseq' hsub.frequently
  have hsumC : Continuous (fun c : ρ → ℝ => ∑ j, c j • y j) :=
    continuous_finsetSum _ (fun j _ => (continuous_apply j).smul continuous_const)
  have hlim := (hsumC.tendsto c).comp hl
  have hlim' : Tendsto (fun n => ∑ j, a (φ n) j • y j) atTop (𝓝 x) :=
    (hx.comp hφ.tendsto_atTop).congr (fun n => (haeq (φ n)).symm)
  exact ⟨c, fun j => (hc.1 j).1, hc.2, tendsto_nhds_unique hlim hlim'⟩

section Polytope

variable [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
variable (L : Fin m → E →L[ℝ] ℝ) (vertex : ρ → E)

omit [Fintype ρ] [FiniteDimensional ℝ E] [NeZero m] in
private theorem exists_incident_vertex (hQ : IsCompact (constraintSet L))
    (hv : (constraintSet L).extremePoints ℝ ⊆ range vertex) {x : E} (hx : x ∈ constraintSet L) :
    ∃ j, vertex j ∈ constraintSet L ∧ ∀ i, L i x = 1 → L i (vertex j) = 1 := by
  let S : Set E := constraintSet L ∩ ⋂ i : {i : Fin m // L i x = 1}, {y | L i.1 y = 1}
  have hS : IsCompact S := hQ.inter_right
    (isClosed_iInter fun i => isClosed_eq (L i.1).continuous continuous_const)
  have hxs : x ∈ S := ⟨hx, mem_iInter.mpr fun i => i.2⟩
  have hSext : IsExtreme ℝ (constraintSet L) S := by
    refine ⟨inter_subset_left, ?_⟩
    intro a ha b hb c hc hseg
    refine ⟨ha, mem_iInter.mpr ?_⟩
    intro i
    have hc' : L i.1 c = 1 := mem_iInter.mp hc.2 i
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hseg
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hc'
    apply le_antisymm (ha i.1)
    by_contra! hab
    have hslack := mul_pos hs (sub_pos.mpr hab)
    have hslack' := mul_nonneg ht.le (sub_nonneg.mpr (hb i.1))
    nlinarith only [hslack, hslack', hc', hst]
  obtain ⟨v, hvS⟩ := hS.extremePoints_nonempty ⟨x, hxs⟩
  obtain ⟨j, rfl⟩ := hv (hSext.extremePoints_subset_extremePoints hvS)
  exact ⟨j, hvS.1.1, fun i hi => mem_iInter.mp hvS.1.2 ⟨i, hi⟩⟩

/-- Lemma 4. The facet cones of the replaced vertices cover the ambient space under the
outwardness and pairwise inner-product conditions of the proof. -/
theorem acuteConeCover_of_vertex_replacement (y : ρ → E)
    (hQ : IsCompact (constraintSet L)) (hV : ∀ j, vertex j ∈ constraintSet L)
    (hVert : (constraintSet L).extremePoints ℝ ⊆ range vertex)
    (hpos : ∀ i j, L i (vertex j) = 1 → 0 < L i (y j))
    (hacute : ∀ i j j', L i (vertex j) = 1 → L i (vertex j') = 1 → 0 ≤ ⟪y j, y j'⟫) :
    Nonempty (AcuteConeCover E m) := by
  classical
  constructor
  let D (i : Fin m) := finiteCone y (fun j => L i (vertex j) = 1)
  refine ⟨D, fun i => isClosed_finiteCone (L i) (hpos i), fun i => zero_mem_finiteCone _ _,
    fun i _ ht _ hx => smul_mem_finiteCone ht hx, fun i => finiteCone_acute (hacute i), ?_⟩
  let w (x : E) (j : ρ) : ℝ := ∏ i ∈ Finset.univ.filter (fun i => L i (vertex j) < 1), (1 - L i x)
  let f (x : E) := ∑ j, w x j • y j
  have hw_cont (j : ρ) : Continuous (fun x => w x j) :=
    continuous_finsetProd _ (fun i _ => continuous_const.sub (L i).continuous)
  have hf : Continuous f := continuous_finsetSum _ (fun j _ => (hw_cont j).smul continuous_const)
  have hweight (x : E) (hx : x ∈ constraintSet L) (j : ρ) : 0 ≤ w x j :=
    Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hx i))
  have hzero (x : E) (i : Fin m) (hi : L i x = 1) (j : ρ) (hj : L i (vertex j) ≠ 1) : w x j = 0 := by
    have hj' : L i (vertex j) < 1 := lt_of_le_of_ne (hV j i) hj
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj'⟩)
      (sub_eq_zero.mpr hi.symm)
  have hfmem (x : E) (hx : x ∈ constraintSet L) (i : Fin m) (hi : L i x = 1) : f x ∈ D i :=
    ⟨w x, hweight x hx, hzero x i hi, rfl⟩
  have hout (x : E) (hx : x ∈ constraintSet L) (i : Fin m) (hi : L i x = 1) : 0 < L i (f x) := by
    obtain ⟨j, _, hj⟩ := exists_incident_vertex L vertex hQ hVert hx
    have hwp : 0 < w x j := Finset.prod_pos (fun i' hi' => by
      have hv' := (Finset.mem_filter.mp hi').2
      exact sub_pos.mpr (lt_of_le_of_ne (hx i') (fun h => hv'.ne (hj i' h))))
    have hn (l : ρ) (_ : l ∈ Finset.univ) : 0 ≤ w x l * L i (y l) := by
      by_cases hl : L i (vertex l) = 1
      · exact mul_nonneg (hweight x hx l) (hpos i l hl).le
      · rw [hzero x i hi l hl, zero_mul]
    simp only [f, map_sum, map_smul, smul_eq_mul]
    exact (mul_pos hwp (hpos i j (hj i hi))).trans_le (Finset.single_le_sum hn (Finset.mem_univ j))
  intro z
  by_cases hz : z = 0
  · obtain ⟨i⟩ := (inferInstance : Nonempty (Fin m))
    exact ⟨i, hz ▸ zero_mem_finiteCone _ _⟩
  let v := (‖z‖⁻¹ : ℝ) • z
  obtain ⟨x, hx, i, hi, t, ht, he⟩ :=
    exists_positive_ray_of_outward L hQ hf hout (norm_smul_inv_norm (𝕜 := ℝ) hz)
  have hF : f x ∈ D i := hfmem x hx i hi
  have hVmem : v ∈ D i := by
    have hs := smul_mem_finiteCone (inv_nonneg.mpr ht.le) hF
    change t⁻¹ • f x ∈ D i at hs
    rwa [he, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hs
  refine ⟨i, ?_⟩
  have hs := smul_mem_finiteCone (norm_nonneg z) hVmem
  change ‖z‖ • v ∈ D i at hs
  rwa [show v = (‖z‖⁻¹ : ℝ) • z from rfl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul] at hs

end Polytope

end BorsukFormal
