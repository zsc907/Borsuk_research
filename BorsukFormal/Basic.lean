module

public import Mathlib.Order.Disjointed
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section

open Set Metric Bornology
open scoped Pointwise

namespace BorsukFormal

section Metric

variable {E : Type*} [MetricSpace E]

/-- A normalized unit edge. Using distance equality lets compactness turn pointwise strictness
into a strict bound on the diameter of a whole block. -/
def UnitEdge (x y : E) : Prop := dist x y = 1

/-- A finite compact cover, with a strict common upper bound on the block diameters. -/
def CompactCover (s : Set E) (n : ℕ) (r : ℝ) : Prop :=
  ∃ C : Fin n → Set E, (∀ i, IsCompact (C i) ∧ diam (C i) < r) ∧ ⋃ i, C i = s

/-- A partition into at most `n` strictly smaller-diameter blocks. Empty blocks are allowed. -/
def StrictPartition (s : Set E) (n : ℕ) : Prop :=
  ∃ C : Fin n → Set E, Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    (∀ i, diam (C i) < diam s) ∧ ⋃ i, C i = s

theorem exists_dist_eq_diam_of_isCompact {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ x ∈ s, ∃ y ∈ s, dist x y = diam s := by
  obtain ⟨p, hp, hmax⟩ := (hs.prod hs).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨p.1, hp.1, p.2, hp.2, le_antisymm
    (dist_le_diam_of_mem hs.isBounded hp.1 hp.2)
    (diam_le_of_forall_dist_le_of_nonempty hne fun x hx y hy =>
      hmax (show (x, y) ∈ s ×ˢ s from ⟨hx, hy⟩))⟩

theorem compact_diam_lt_one {C K : Set E} (hC : IsCompact C) (hsub : C ⊆ K)
    (hK : IsBounded K) (hd : diam K ≤ 1)
    (hno : ∀ x ∈ C, ∀ y ∈ C, ¬ UnitEdge x y) : diam C < 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [diam_empty]
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam_of_isCompact hC hne
  refine lt_of_le_of_ne ((diam_mono hsub hK).trans hd) ?_
  intro heq
  exact hno x hx y hy (hxy.trans heq)

/-- Enlarge a compact cover block without losing strictness or leaving the parent compact set. -/
theorem compact_thickening_within {K C : Set E} (hK : IsCompact K) (hsub : C ⊆ K)
    {r : ℝ} (hd : diam C < r) :
    ∃ D U : Set E, IsCompact D ∧ diam D < r ∧ D ⊆ K ∧
      IsOpen U ∧ C ⊆ U ∧ U ∩ K ⊆ D := by
  let ε := (r - diam C) / 4
  have he : 0 < ε := by dsimp [ε]; linarith
  refine ⟨cthickening ε C ∩ K, thickening ε C, hK.inter_left isClosed_cthickening, ?_,
    inter_subset_right, isOpen_thickening, self_subset_thickening he _, ?_⟩
  · have hb : IsBounded (cthickening ε C) := (hK.isBounded.subset hsub).cthickening
    have h : diam (cthickening ε C ∩ K) ≤ diam C + 2 * ε :=
      (diam_mono inter_subset_left hb).trans (diam_cthickening_le C he.le)
    dsimp [ε] at h
    linarith
  · exact inter_subset_inter (thickening_subset_cthickening _ _) (Subset.rfl)

theorem partition_of_strictCover {s : Set E} {n : ℕ} {C : Fin n → Set E}
    (hb : ∀ i, IsBounded (C i)) (hd : ∀ i, diam (C i) < diam s)
    (hcover : ⋃ i, C i = s) : StrictPartition s n := by
  refine ⟨disjointed C, disjoint_disjointed _, ?_, (iUnion_disjointed (f := C)).trans hcover⟩
  intro i
  exact (diam_mono (disjointed_subset C i) (hb i)).trans_lt (hd i)

theorem CompactCover.partition {s : Set E} {n : ℕ} (h : CompactCover s n (diam s)) :
    StrictPartition s n := by
  obtain ⟨C, hC, hcover⟩ := h
  exact partition_of_strictCover (fun i => (hC i).1.isBounded) (fun i => (hC i).2) hcover

end Metric

section Normalize

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Restores arbitrary bounded, positive-diameter inputs from the diameter-one compact case. -/
theorem partition_of_normalized {n : ℕ}
    (h : ∀ K : Set E, IsCompact K → diam K = 1 → CompactCover K n 1)
    {s : Set E} (hs : IsBounded s) (hpos : 0 < diam s) : StrictPartition s n := by
  let a := diam s
  have ha : 0 < a := hpos
  let K : Set E := a⁻¹ • closure s
  have hK : IsCompact K := hs.isCompact_closure.smul a⁻¹
  have hdK : diam K = 1 := by
    dsimp [K]
    rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    have hcl : diam (closure s) = a := by
      change (ediam (closure s)).toReal = (ediam s).toReal
      rw [ediam_closure]
    rw [hcl, inv_mul_cancel₀ (ne_of_gt ha)]
  obtain ⟨C, hC, hcover⟩ := h K hK hdK
  let D : Fin n → Set E := fun i => (a • C i) ∩ s
  have hD₀ (i : Fin n) : IsBounded (a • C i) := ((hC i).1.smul a).isBounded
  refine partition_of_strictCover (C := D) (fun i => (hD₀ i).subset inter_subset_left) ?_ ?_
  · intro i
    exact (diam_mono inter_subset_left (hD₀ i)).trans_lt (by
      rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos ha]
      simpa [a] using mul_lt_mul_of_pos_left (hC i).2 ha)
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi.2
    · intro hx
      have hxK : a⁻¹ • x ∈ K := ⟨x, subset_closure hx, rfl⟩
      rw [← hcover] at hxK
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxK
      refine mem_iUnion.mpr ⟨i, ⟨⟨a⁻¹ • x, hi, ?_⟩, hx⟩⟩
      change a • (a⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ha), one_smul]

end Normalize

end BorsukFormal
