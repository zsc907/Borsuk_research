module

public import BorsukFormal.Cospherical.Core
import Mathlib.Topology.Separation.Basic

@[expose] public section

open Set Metric

namespace BorsukFormal.Cospherical

variable {E : Type*} [MetricSpace E]

/-- Points of the set with two distinct unit neighbors in the set. -/
def multiUnitEndpoints (M : Set E) : Set E :=
  {x | x ∈ M ∧ ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ UnitEdge x y ∧ UnitEdge x z}

private theorem exists_cthickening_without_common_point {M : Set E} (hM : IsCompact M)
    (C : Fin 5 → Set E) (hC : ∀ i, IsClosed (C i)) (hno : ⋂ i, C i = ∅) :
    ∃ ε > 0, Disjoint M (⋂ i, cthickening ε (C i)) := by
  let P := Set.Ioi (0 : ℝ)
  let _ : Nonempty P := ⟨⟨1, zero_lt_one⟩⟩
  let F (ε : P) := ⋂ i, cthickening (ε : ℝ) (C i)
  have hdis : Disjoint M (⋂ ε, F ε) := by
    refine disjoint_left.mpr fun x _ hx => ?_
    have hc : x ∈ ⋂ i, C i := by
      refine mem_iInter.mpr fun i => ?_
      rw [← (hC i).closure_eq, closure_eq_iInter_cthickening]
      refine mem_iInter₂.mpr fun ε hε => ?_
      exact mem_iInter.mp (mem_iInter.mp hx (⟨ε, hε⟩ : P)) i
    simp [hno] at hc
  have hdir : Directed (· ⊇ ·) F := by
    intro a b
    have hsub (x y : P) (h : x ≤ y) : F x ⊆ F y :=
      iInter_mono fun i => cthickening_mono h (C i)
    rcases le_total a b with h | h
    · exact ⟨a, Subset.rfl, hsub a b h⟩
    · exact ⟨b, hsub b a h, Subset.rfl⟩
  obtain ⟨ε, hε⟩ := hM.elim_directed_family_closed F
    (fun _ => isClosed_iInter fun _ => isClosed_cthickening) hdis hdir
  exact ⟨ε, ε.2, hε⟩

private theorem isCompact_neighborHits {M D : Set E} (hM : IsCompact M) (hD : IsCompact D) :
    IsCompact {x ∈ M | ∃ y ∈ D, UnitEdge x y} := by
  let P : Set (E × E) := (M ×ˢ D) ∩ {p | dist p.1 p.2 = (1 : ℝ)}
  have hP : IsCompact P :=
    (hM.prod hD).inter_right (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  have heq : Prod.fst '' P = {x ∈ M | ∃ y ∈ D, UnitEdge x y} := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      exact ⟨ha, b, hb, hab⟩
    · rintro ⟨hx, y, hy, hxy⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
  rw [← heq]
  exact hP.image continuous_fst

/-- Extend five compact blocks with empty common intersection across a small open region whose
points all have degree at most one. -/
theorem compactCover_of_lowDegree_remainder {M U : Set E} (hM : IsCompact M)
    (hdiam : diam M ≤ 1) (hUb : Bornology.IsBounded U) (hU : diam U < 1)
    (hlow : ∀ x ∈ M ∩ U, x ∉ multiUnitEndpoints M)
    (C : Fin 5 → Set E) (hCc : ∀ i, IsCompact (C i)) (hCd : ∀ i, diam (C i) < 1)
    (hCM : ∀ i, C i ⊆ M) (hcov : M \ U ⊆ ⋃ i, C i) (hno : ⋂ i, C i = ∅) :
    CompactCover M 5 1 := by
  classical
  obtain ⟨ε, hε, hempty⟩ := exists_cthickening_without_common_point hM C
    (fun i => (hCc i).isClosed) hno
  choose D V hDc hDd hDM hVo hCV hVD using
    fun i => compact_thickening_within hM (hCM i) (hCd i)
  let D' (i : Fin 5) := D i ∩ cthickening ε (C i)
  let V' (i : Fin 5) := V i ∩ thickening ε (C i)
  have hD'c (i : Fin 5) : IsCompact (D' i) := (hDc i).inter_right isClosed_cthickening
  have hD'd (i : Fin 5) : diam (D' i) < 1 :=
    (diam_mono inter_subset_left (hDc i).isBounded).trans_lt (hDd i)
  have hD'M (i : Fin 5) : D' i ⊆ M := inter_subset_left.trans (hDM i)
  have hV'o (i : Fin 5) : IsOpen (V' i) := (hVo i).inter isOpen_thickening
  have hCV' (i : Fin 5) : C i ⊆ V' i :=
    fun _ hx => ⟨hCV i hx, self_subset_thickening hε _ hx⟩
  have hV'D' (i : Fin 5) : V' i ∩ M ⊆ D' i :=
    fun _ hx => ⟨hVD i ⟨hx.1.1, hx.2⟩, thickening_subset_cthickening _ _ hx.1.2⟩
  let R := M \ ⋃ i, V' i
  have hRc : IsCompact R := hM.diff (isOpen_iUnion hV'o)
  have hRU : R ⊆ U := by
    intro x hx
    by_contra hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨hx.1, hu⟩)
    exact hx.2 (mem_iUnion.mpr ⟨i, hCV' i hi⟩)
  have hRd : diam R < 1 := (diam_mono hRU hUb).trans_lt hU
  let A (i : Fin 5) := {x ∈ M | ∃ y ∈ D' i, UnitEdge x y}ᶜ
  have hAo (i : Fin 5) : IsOpen (A i) := (isCompact_neighborHits hM (hD'c i)).isClosed.isOpen_compl
  have hRA : R ⊆ ⋃ i, A i := by
    intro x hx
    by_contra hn
    have hforall (i : Fin 5) : ∃ y ∈ D' i, UnitEdge x y := by
      have h : x ∉ A i := fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩)
      simpa only [A, mem_compl_iff, not_not, mem_ofPred_eq, hx.1, true_and] using h
    choose y hy he using hforall
    have hy_eq (i : Fin 5) : y 0 = y i := by
      by_contra hne
      exact hlow x ⟨hx.1, hRU hx⟩ ⟨hx.1, y 0, hD'M 0 (hy 0), y i,
        hD'M i (hy i), hne, he 0, he i⟩
    refine (disjoint_left.mp hempty) (hD'M 0 (hy 0)) (mem_iInter.mpr fun i => ?_)
    rw [hy_eq i]
    exact (hy i).2
  obtain ⟨B, hBc, hBA, hBcov⟩ := hRc.finite_compact_cover Finset.univ A
    (fun i _ => hAo i) (by simpa using hRA)
  have hBc' : R = ⋃ i, B i := by simpa using hBcov
  have hBR (i : Fin 5) : B i ⊆ R := hBc' ▸ subset_iUnion B i
  have hB'M (i : Fin 5) : D' i ∪ B i ⊆ M := union_subset (hD'M i) ((hBR i).trans sdiff_subset)
  refine ⟨fun i => D' i ∪ B i, ?_, subset_antisymm (iUnion_subset hB'M) ?_⟩
  · intro i
    have hc := (hD'c i).union (hBc i)
    refine ⟨hc, compact_diam_lt_one hc (hB'M i) hM.isBounded hdiam ?_⟩
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hD'd i).not_ge (he ▸ dist_le_diam_of_mem (hD'c i).isBounded hx hy)
    · exact hBA i hy ⟨(hBR i hy).1, x, hx, by simpa [UnitEdge, dist_comm] using he⟩
    · exact hBA i hx ⟨(hBR i hx).1, y, hy, he⟩
    · exact hRd.not_ge (he ▸ dist_le_diam_of_mem hRc.isBounded (hBR i hx) (hBR i hy))
  · intro x hx
    by_cases hv : x ∈ ⋃ i, V' i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨i, Or.inl (hV'D' i ⟨hi, hx⟩)⟩
    · have hxR : x ∈ R := ⟨hx, hv⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hBc' ▸ hxR)
      exact mem_iUnion.mpr ⟨i, Or.inr hi⟩

end BorsukFormal.Cospherical
