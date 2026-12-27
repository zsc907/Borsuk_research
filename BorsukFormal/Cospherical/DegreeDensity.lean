module

public import BorsukFormal.Cospherical.DegreeDensityExtension
public import BorsukFormal.Cospherical.Core
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Baire.CompleteMetrizable
public import BorsukFormal.Cospherical.MinimalCompact

@[expose] public section

section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem dense_compl_of_affineSubspace_ne_top {A : AffineSubspace ℝ E} (hA : A ≠ ⊤) :
    Dense (A : Set E)ᶜ := by
  rw [← interior_compl_eq_empty_iff_dense, compl_compl, ← not_nonempty_iff_eq_empty]
  intro h
  exact hA (top_unique ((isOpen_interior.affineSpan_eq_top h).symm.trans_le
    (affineSpan_le.mpr interior_subset)))

/-- Perturb finitely many vectors so that every subfamily of at most five is affinely independent. -/
private theorem exists_affine_net (hDim : Module.finrank ℝ E = 4) {ι : Type*}
    (s : Finset ι) (a : ι → E) {η : ℝ} (hη : 0 < η) :
    ∃ v : ι → E, (∀ i ∈ s, dist (v i) (a i) < η) ∧
      ∀ t : Finset ι, t ⊆ s → t.card ≤ 5 → AffineIndepOn ℝ v (t : Set ι) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨a, by simp, fun t ht _ => ?_⟩
    obtain rfl : t = ∅ := Finset.subset_empty.mp ht
    rw [Finset.coe_empty]
    exact affineIndependent_empty_type _ _
  | @insert i s hi ih =>
    obtain ⟨v, hv₁, hv₂⟩ := ih
    let T := {t : Finset ι // t ⊆ s ∧ t.card ≤ 4}
    let A (t : T) := affineSpan ℝ (v '' (t.1 : Set ι))
    have hA (t : T) : A t ≠ ⊤ := by
      intro ht
      have hN : (t.1 : Set ι).Nonempty := by
        by_contra h
        have he := not_nonempty_iff_eq_empty.mp h
        simp [A, he] at ht
      have hv := (hv₂ t.1 t.2.1 (t.2.2.trans (by decide))).finrank_vectorSpan_image
        t.1.finite_toSet hN
      rw [← direction_affineSpan] at hv
      change Module.finrank ℝ (A t).direction = _ at hv
      rw [ht, AffineSubspace.direction_top, finrank_top, hDim, ncard_coe_finset] at hv
      have hc := t.2.2
      omega
    let _ : Finite T := Finite.of_injective
      (fun t => (⟨t.1, Finset.mem_powerset.mpr t.2.1⟩ : s.powerset))
      (fun _ _ h => Subtype.ext (congrArg (fun t : s.powerset => (t : Finset ι)) h))
    have hDense : Dense (⋂ t : T, (A t : Set E)ᶜ) :=
      dense_iInter_of_isOpen (fun t => (A t).closed_of_finiteDimensional.isOpen_compl)
        (fun t => dense_compl_of_affineSubspace_ne_top (hA t))
    obtain ⟨w, hw, havoid⟩ := hDense.inter_open_nonempty (ball (a i) η)
      isOpen_ball ⟨a i, mem_ball_self hη⟩
    let v' := Function.update v i w
    refine ⟨v', ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [v'] using hw
      · simpa [v', show j ≠ i from fun e => hi (e ▸ hj)] using hv₁ j hj
    · intro t ht hcard
      by_cases hit : i ∈ t
      · have hts : t.erase i ⊆ s := by
          intro j hj
          obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
          exact (Finset.mem_insert.mp (ht hjt)).resolve_left hne
        have htc : (t.erase i).card ≤ 4 := by
          rw [Finset.card_erase_of_mem hit]
          omega
        have heq : EqOn v v' (t.erase i : Set ι) := by
          intro j hj
          rw [show v' j = v j from Function.update_of_ne (Finset.mem_erase.mp hj).1 w v]
        have hnew := (hv₂ _ hts (htc.trans (by decide))).congr heq
        have hnot : v' i ∉ affineSpan ℝ (v' '' (t.erase i : Set ι)) := by
          rw [show v' i = w from Function.update_self i w v, ← heq.image_eq]
          exact mem_iInter.mp havoid ⟨t.erase i, hts, htc⟩
        have hi' : insert i (t.erase i : Set ι) = (t : Set ι) := by
          rw [← Finset.coe_insert, Finset.insert_erase hit]
        rw [← hi']
        exact hnew.insert hnot
      · have hts : t ⊆ s := fun j hj =>
          (Finset.mem_insert.mp (ht hj)).resolve_left (fun e => hit (e ▸ hj))
        refine (hv₂ t hts hcard).congr fun j hj => ?_
        have hji : j ≠ i := fun e => hit (e ▸ hj)
        rw [show v' j = v j from Function.update_of_ne hji w v]

/-- A compact subset of a positive-radius sphere in dimension four has a compact refinement
of any five-set open cover, with no point common to the five new blocks. -/
theorem sphere_compact_refinement (hDim : Module.finrank ℝ E = 4)
    {Y : Set E} {o : E} {r : ℝ} (hr : 0 < r) (hY : IsCompact Y) (hYS : Y ⊆ sphere o r)
    (U : Fin 5 → Set E) (hU : ∀ i, IsOpen (U i)) (hYU : Y ⊆ ⋃ i, U i) :
    ∃ C : Fin 5 → Set E, (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ Y ∩ U i) ∧
      ⋃ i, C i = Y ∧ ⋂ i, C i = ∅ := by
  classical
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric hY hU hYU
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η := δ ^ 2 / (4 * r)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨s, hsY, hs, hnet⟩ := hY.finite_cover_balls hδ
  let ι := s
  let _ : Fintype ι := hs.fintype
  let a (j : ι) := (j : E)
  have hnear {x : E} (hx : x ∈ Y) : ∃ j : ι, dist x (a j) < δ := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hnet hx)
    obtain ⟨hjs, hjx⟩ := mem_iUnion.mp hj
    exact ⟨⟨j, hjs⟩, hjx⟩
  obtain ⟨v, hv, hind⟩ := exists_affine_net hDim (Finset.univ : Finset ι) (fun j => a j - o) hη
  let score (x : E) (j : ι) := ⟪x - o, v j⟫
  let cell (i : ι) := ⋂ j, {x | score x j ≤ score x i}
  let piece (i : ι) := Y ∩ cell i
  have hscore (j : ι) : Continuous fun x => score x j :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hpc (j : ι) : IsCompact (piece j) :=
    hY.inter_right (isClosed_iInter fun i => isClosed_le (hscore i) (hscore j))
  have hmax {x : E} {i : ι} (hx : x ∈ cell i) (j : ι) : score x j ≤ score x i :=
    mem_iInter.mp hx j
  have hpieces {x : E} (hx : x ∈ Y) : ∃ j, x ∈ piece j := by
    obtain ⟨k, _⟩ := hnear hx
    let _ : Nonempty ι := ⟨k⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (score x) Finset.univ_nonempty
    exact ⟨j, hx, mem_iInter.mpr fun i => hj i (Finset.mem_univ i)⟩
  have hdist {x : E} {j : ι} (hx : x ∈ piece j) : dist x (a j) < 2 * δ := by
    have hn {y : E} (hy : y ∈ Y) : ‖y - o‖ = r := by
      simpa [dist_eq_norm] using (hYS hy : y ∈ sphere o r)
    have hsq (k : ι) : dist x (a k) ^ 2 = 2 * r ^ 2 - 2 * ⟪x - o, a k - o⟫ := by
      rw [dist_eq_norm, show x - a k = (x - o) - (a k - o) by abel,
        norm_sub_sq_real, hn hx.1, hn (hsY k.2)]
      ring
    have herr (k : ι) : |score x k - ⟪x - o, a k - o⟫| < δ ^ 2 / 4 := by
      change |⟪x - o, v k⟫ - ⟪x - o, a k - o⟫| < δ ^ 2 / 4
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans_lt ?_
      rw [hn hx.1, ← dist_eq_norm]
      have hbound := mul_lt_mul_of_pos_left (hv k (Finset.mem_univ k)) hr
      have hη' : r * η = δ ^ 2 / 4 := by dsimp [η]; field_simp
      exact hη' ▸ hbound
    obtain ⟨k, hk⟩ := hnear hx.1
    have hscorele := hmax hx.2 k
    obtain ⟨hj₁, hj₂⟩ := abs_lt.mp (herr j)
    obtain ⟨hk₁, hk₂⟩ := abs_lt.mp (herr k)
    have hk' : dist x (a k) ^ 2 < δ ^ 2 := by
      have hn : 0 ≤ dist x (a k) := dist_nonneg
      nlinarith
    have hb : dist x (a j) ^ 2 < 2 * δ ^ 2 := by
      linarith [hsq j, hsq k]
    have hn : 0 ≤ dist x (a j) := dist_nonneg
    nlinarith [sq_nonneg δ]
  have hselect (j : ι) : ∃ i, piece j ⊆ U i := by
    rcases (piece j).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact ⟨0, he ▸ empty_subset _⟩
    · obtain ⟨i, hi⟩ := hleb x hx.1
      refine ⟨i, fun y hy => hi ?_⟩
      have hx' := hdist hx
      have hy' := hdist hy
      have htri := dist_triangle_right y x (a j)
      change dist y x < ε
      dsimp [δ] at hx' hy'
      linarith
  choose label hl using hselect
  let C (i : Fin 5) := ⋃ j : {j : ι // label j = i}, piece j.1
  refine ⟨C, fun i => isCompact_iUnion fun j => hpc j.1, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact ⟨hj.1, j.2 ▸ hl j.1 hj⟩
  · refine subset_antisymm (iUnion_subset fun i x hx => ?_) fun x hx => ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact hj.1
    · obtain ⟨j, hj⟩ := hpieces hx
      exact mem_iUnion.mpr ⟨label j, mem_iUnion.mpr ⟨⟨j, rfl⟩, hj⟩⟩
  · refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    choose j hj using fun i : Fin 5 => mem_iUnion.mp (mem_iInter.mp hx i)
    let f (i : Fin 5) : ι := (j i).1
    have hf : Function.Injective f := fun i k h => (j i).2.symm.trans
      ((congrArg label h).trans (j k).2)
    let t : Finset ι := Finset.univ.image f
    have hcard : t.card = 5 := by simp [t, Finset.card_image_of_injective _ hf]
    have h0 : f 0 ∈ (t : Set ι) := Finset.mem_image_of_mem f (Finset.mem_univ 0)
    have ht : vectorSpan ℝ (v '' (t : Set ι)) = ⊤ := by
      have h := (hind t (Finset.subset_univ _) hcard.le).finrank_vectorSpan_image
        t.finite_toSet ⟨f 0, h0⟩
      rw [ncard_coe_finset, hcard] at h
      exact Submodule.eq_top_of_finrank_eq (h.trans (by simpa using hDim.symm))
    let L : E →ₗ[ℝ] ℝ := (innerSL ℝ (x - o)).toLinearMap
    have hker : vectorSpan ℝ (v '' (t : Set ι)) ≤ LinearMap.ker L := by
      rw [vectorSpan_image_eq_span_vsub_set_right_ne ℝ v h0, Submodule.span_le]
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      have hk' : k ∈ t := hk.1
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk'
      have ha := hmax (hj i).2 (f 0)
      have hb := hmax (hj 0).2 (f i)
      change ⟪x - o, v (f i) - v (f 0)⟫ = 0
      rw [inner_sub_right]
      exact sub_eq_zero.mpr (le_antisymm hb ha)
    rw [ht] at hker
    have hz : x - o ∈ LinearMap.ker L := hker (Submodule.mem_top : x - o ∈ (⊤ : Submodule ℝ E))
    change ⟪x - o, x - o⟫ = 0 at hz
    have hnorm : ‖x - o‖ = r := by simpa [dist_eq_norm] using (hYS (hj 0).1)
    rw [real_inner_self_eq_norm_sq, hnorm] at hz
    exact (pow_ne_zero 2 hr.ne') hz

end BorsukFormal.Cospherical

end

section

open Set Metric

namespace BorsukFormal.Cospherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The points with at least two unit neighbors are dense in an inclusion-minimal compact
subset of a four-dimensional sphere without a strict five-cover. -/
theorem closure_multiUnitEndpoints_eq_of_minimal (hDim : Module.finrank ℝ E = 4)
    {M : Set E} {o : E} {r : ℝ} (hr : 0 < r) (hS : M ⊆ sphere o r) (hM : IsCompact M)
    (hdiam : diam M ≤ 1) (hbad : ¬ CompactCover M 5 1)
    (hmin : ∀ L ⊆ M, IsCompact L → L ≠ M → CompactCover L 5 1) :
    closure (multiUnitEndpoints M) = M := by
  classical
  refine subset_antisymm (closure_minimal (fun _ hx => hx.1) hM.isClosed) ?_
  intro x hx
  by_contra hnx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hnx
  let δ := min ε (1 / 4 : ℝ)
  let A := ball x δ
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hA : diam A < 1 := (diam_ball hδ.le).trans_lt (by
    have hd : δ ≤ 1 / 4 := min_le_right _ _
    linarith)
  have hlow : ∀ y ∈ M ∩ A, y ∉ multiUnitEndpoints M := by
    intro y hy he
    have hy' := hball (ball_subset_ball (min_le_left _ _) hy.2)
    exact hy' (subset_closure he)
  let Y := M \ A
  have hY : IsCompact Y := hM.diff isOpen_ball
  have hneq : Y ≠ M := by
    intro heq
    have hxY : x ∈ Y := heq ▸ hx
    exact hxY.2 (mem_ball_self hδ)
  obtain ⟨F, hF, hYcov⟩ := hmin Y sdiff_subset hY hneq
  have hFY (i : Fin 5) : F i ⊆ Y := hYcov ▸ subset_iUnion F i
  choose D V hDc hDd _ hVo hFV hVD using
    fun i => compact_thickening_within hY (hFY i) (hF i).2
  have hYV : Y ⊆ ⋃ i, V i := by rw [← hYcov]; exact iUnion_mono hFV
  obtain ⟨C, hCc, hCV, hCY, hno⟩ :=
    sphere_compact_refinement hDim hr hY (sdiff_subset.trans hS) V hVo hYV
  have hCM (i : Fin 5) : C i ⊆ M := (hCV i).trans (inter_subset_left.trans sdiff_subset)
  have hCd (i : Fin 5) : diam (C i) < 1 := by
    have hsub : C i ⊆ D i := fun y hy => hVD i ⟨(hCV i hy).2, (hCV i hy).1⟩
    exact (diam_mono hsub (hDc i).isBounded).trans_lt (hDd i)
  exact hbad (compactCover_of_lowDegree_remainder hM hdiam isBounded_ball hA hlow C hCc hCd
    hCM hCY.ge hno)

end BorsukFormal.Cospherical

end
