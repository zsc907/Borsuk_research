module

public import BorsukFormal.Cospherical.Core
import Mathlib.Order.Zorn

@[expose] public section

open Set Metric

namespace BorsukFormal.Cospherical

variable {E : Type*} [MetricSpace E]

theorem _root_.BorsukFormal.CompactCover.restrict {K L : Set E} {n : ℕ} {r : ℝ}
    (h : CompactCover K n r) (hL : IsCompact L) (hLK : L ⊆ K) : CompactCover L n r := by
  obtain ⟨C, hC, hcov⟩ := h
  refine ⟨fun i => L ∩ C i, fun i => ⟨hL.inter_right (hC i).1.isClosed,
    (diam_mono inter_subset_right (hC i).1.isBounded).trans_lt (hC i).2⟩, ?_⟩
  rw [← inter_iUnion, hcov, inter_eq_left.mpr hLK]

/-- Strict compact covers extend to a relative open neighborhood in the ambient compact set. -/
theorem _root_.BorsukFormal.CompactCover.thicken {K L : Set E} {n : ℕ} {r : ℝ}
    (h : CompactCover L n r) (hK : IsCompact K) (hLK : L ⊆ K) :
    ∃ U D : Set E, IsOpen U ∧ L ⊆ U ∧ U ∩ K ⊆ D ∧ CompactCover D n r := by
  obtain ⟨C, hC, hcov⟩ := h
  have hCK (i : Fin n) : C i ⊆ K := fun x hx => hLK (hcov ▸ mem_iUnion.mpr ⟨i, hx⟩)
  choose D U hDc hDd _ hUo hCU hUD using fun i =>
    compact_thickening_within hK (hCK i) (hC i).2
  refine ⟨⋃ i, U i, ⋃ i, D i, isOpen_iUnion hUo, ?_, ?_,
    ⟨D, fun i => ⟨hDc i, hDd i⟩, rfl⟩⟩
  · rw [← hcov]
    exact iUnion_mono hCU
  · rw [iUnion_inter]
    exact iUnion_mono hUD

/-- A compact set without a strict cover contains an inclusion-minimal compact
subset without such a cover. In the normalized setting its diameter is one. -/
theorem exists_minimal_without_cover {K : Set E} (hK : IsCompact K) (hd : diam K ≤ 1)
    (h : ¬ CompactCover K 5 1) :
    ∃ M ⊆ K, IsCompact M ∧ diam M = 1 ∧ ¬ CompactCover M 5 1 ∧
      ∀ L ⊆ M, IsCompact L → L ≠ M → CompactCover L 5 1 := by
  classical
  let S : Set (Set E) := {L | L ⊆ K ∧ IsCompact L ∧ ¬ CompactCover L 5 1}
  have hchain (c : Set (Set E)) (hc : c ⊆ S) (hcc : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ L ∈ S, ∀ A ∈ c, L ⊆ A := by
    let L := ⋂ s : c, (s : Set E)
    obtain ⟨A, hA⟩ := hne
    let _ : Nonempty c := ⟨⟨A,hA⟩⟩
    have hsub : L ⊆ K := (iInter_subset (fun s : c => (s : Set E)) ⟨A,hA⟩).trans (hc hA).1
    have hc' (A : c) : IsClosed (A : Set E) := (hc A.2).2.1.isClosed
    have hLc : IsCompact L := hK.of_isClosed_subset (isClosed_iInter hc') hsub
    refine ⟨L, ⟨hsub, hLc, ?_⟩, fun A hA =>
      iInter_subset (fun s : c => (s : Set E)) ⟨A,hA⟩⟩
    intro hL
    obtain ⟨U, D, hU, hLU, hUD, hD⟩ := hL.thicken hK hsub
    have hdir : Directed (· ⊇ ·) (fun A : c => (A : Set E)) := by
      intro A B
      by_cases hab : A = B
      · subst B; exact ⟨A, Subset.rfl, Subset.rfl⟩
      · rcases hcc A.2 B.2 (fun he => hab (Subtype.ext he)) with hab | hba
        · exact ⟨A, Subset.rfl, hab⟩
        · exact ⟨B, hba, Subset.rfl⟩
    have hdis : Disjoint (K \ U) L := disjoint_left.mpr fun x hx hl => hx.2 (hLU hl)
    obtain ⟨B, hB⟩ := (hK.diff hU).elim_directed_family_closed _ hc' hdis hdir
    have hBK := (hc B.2).1
    have hBD : (B : Set E) ⊆ D := fun x hx =>
      hUD ⟨by by_contra hn; exact disjoint_left.mp hB ⟨hBK hx,hn⟩ hx, hBK hx⟩
    exact (hc B.2).2.2 (hD.restrict (hc B.2).2.1 hBD)
  obtain ⟨M, _, hm⟩ := zorn_superset_nonempty S hchain K ⟨Subset.rfl, hK, h⟩
  have hmK : M ⊆ K := hm.1.1
  have hmC : IsCompact M := hm.1.2.1
  have hbad : ¬ CompactCover M 5 1 := hm.1.2.2
  have hdiam : diam M = 1 := by
    refine le_antisymm ((diam_mono hmK hK.isBounded).trans hd) ?_
    by_contra! hd'
    exact hbad ⟨fun _ => M, fun _ => ⟨hmC,hd'⟩, iUnion_const M⟩
  refine ⟨M, hmK, hmC, hdiam, hbad, fun L hLM hLc hLne => ?_⟩
  by_contra hLb
  have hML := hm.2 (show L ∈ S from ⟨hLM.trans hmK, hLc, hLb⟩) hLM
  exact hLne (subset_antisymm hLM hML)

end BorsukFormal.Cospherical
