module

public import BorsukFormal.UnequalChord

@[expose] public section

open Set Metric

namespace BorsukFormal

variable {E : Type*} [MetricSpace E]

/-- Absorb a distinguished point into one compact block and remove its open neighborhood
from the other blocks. -/
theorem rearrange_at_point {A : Set E} (hA : IsCompact A) (hd : diam A ≤ 1)
    {N : ℕ} (C : Fin N → Set E) (hc : ∀ i, IsCompact (C i)) (hsub : ∀ i, C i ⊆ A)
    (hcov : ⋃ i, C i = A) {p : E} {i₀ : Fin N} (hp : p ∈ C i₀)
    (h₀ : ∀ x ∈ C i₀, ∀ y ∈ C i₀, ¬ UnitEdge x y)
    (hno : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ p → y ≠ p → ¬ UnitEdge x y) :
    CompactCover A N 1 := by
  classical
  have hdiam := compact_diam_lt_one (hc i₀) (hsub i₀) hA.isBounded hd h₀
  obtain ⟨C₀, U₀, hC₀, hC₀d, hC₀A, hU₀, hCU, hUC⟩ := compact_thickening_within hA (hsub i₀) hdiam
  let G (i : Fin N) := if i = i₀ then C₀ else C i \ U₀
  refine ⟨G, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · simp [G, hi, hC₀, hC₀d]
    · simp only [G, ite_eq_right hi]
      have hG := (hc i).diff hU₀
      refine ⟨hG, compact_diam_lt_one hG (sdiff_subset.trans (hsub i)) hA.isBounded hd ?_⟩
      intro x hx y hy
      have hx' : x ≠ p := fun h => hx.2 (h ▸ hCU hp)
      have hy' : y ≠ p := fun h => hy.2 (h ▸ hCU hp)
      exact hno i x hx.1 y hy.1 hx' hy'
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases he : i = i₀
      · exact hC₀A (by simpa [G, he] using hi)
      · exact hsub i ((show x ∈ C i \ U₀ from by simpa [G, he] using hi).1)
    · intro hx
      by_cases hu : x ∈ U₀
      · exact ⟨i₀, by simpa [G] using hUC ⟨hu, hx⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ hx)
        have he : i ≠ i₀ := fun he => hu (hCU (he ▸ hi))
        exact ⟨i, by simpa [G, he] using (show x ∈ C i \ U₀ from ⟨hi, hu⟩)⟩

/-- Complete a cover after transferring every lower-half neighbor of the reserved block. -/
theorem closed_rearrangement_finish {A F H Q B O : Set E} (hA : IsCompact A) (hd : diam A ≤ 1)
    (hF : IsCompact F) (hQ : IsCompact Q) (hFA : F ⊆ A) (hHA : H ⊆ A)
    (hQA : Q ⊆ A) (hFH : A ⊆ F ∪ H) (_hO : IsOpen O) (hOQ : O ∩ A ⊆ Q)
    (hQd : diam Q < 1) (hBQ : ∀ x ∈ F, ∀ y ∈ Q, UnitEdge x y → x ∈ B)
    (hFedge : ∀ x ∈ F, ∀ y ∈ F, UnitEdge x y → x ∈ H) {N : ℕ}
    (hcover : CompactCover ((H \ O) ∪ B) N 1) (hBF : B ⊆ F) :
    CompactCover A (N + 1) 1 := by
  have symm {x y : E} (h : UnitEdge x y) : UnitEdge y x := by simpa only [UnitEdge, dist_comm] using h
  let M := (H \ O) ∪ B
  have hMA : M ⊆ A := union_subset (sdiff_subset.trans hHA) (hBF.trans hFA)
  obtain ⟨G, hG, hGc⟩ := hcover
  change ⋃ i, G i = M at hGc
  have hGsub (i : Fin N) : G i ⊆ A := fun x hx => hMA (hGc ▸ mem_iUnion.mpr ⟨i, hx⟩)
  choose D U hD hDd hDA hU hGU hUD using fun i =>
    compact_thickening_within hA (hGsub i) (hG i).2
  let V := ⋃ i, U i
  have hV : IsOpen V := isOpen_iUnion hU
  have hMV : M ⊆ V := by
    rw [← hGc]
    exact iUnion_mono hGU
  have hBV : B ⊆ V := subset_union_right.trans hMV
  have hHQ : H \ V ⊆ Q := by
    rintro x ⟨hx, hxV⟩
    have hxO : x ∈ O := by
      by_contra h
      exact hxV (hMV (Or.inl ⟨hx, h⟩))
    exact hOQ ⟨hxO, hHA hx⟩
  let R := Q ∪ (F \ V)
  have hR : IsCompact R := hQ.union (hF.diff hV)
  have hRA : R ⊆ A := union_subset hQA (sdiff_subset.trans hFA)
  have hRd : diam R < 1 := by
    apply compact_diam_lt_one hR hRA hA.isBounded hd
    intro x hx y hy he
    have hQedge : ∀ a ∈ Q, ∀ b ∈ Q, ¬ UnitEdge a b := by
      intro a ha b hb he
      exact hQd.not_ge (he ▸ dist_le_diam_of_mem hQ.isBounded ha hb)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hQedge x hx y hy he
    · exact hy.2 (hBV (hBQ y hy.1 x hx (symm he)))
    · exact hx.2 (hBV (hBQ x hx.1 y hy he))
    · exact hQedge x (hHQ ⟨hFedge x hx.1 y hy.1 he, hx.2⟩) y
        (hHQ ⟨hFedge y hy.1 x hx.1 (symm he), hy.2⟩) he
  let J : Fin (N + 1) → Set E := Fin.cases R D
  refine ⟨J, Fin.cases ⟨hR, hRd⟩ (fun i => ⟨hD i, hDd i⟩), ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.cases (fun hx => hRA hx) (fun i hx => hDA i hx) i hi
  · intro hx
    by_cases hxV : x ∈ V
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxV
      exact ⟨i.succ, hUD i ⟨hi, hx⟩⟩
    · rcases hFH hx with h | h
      · exact ⟨0, Or.inr ⟨h, hxV⟩⟩
      · exact ⟨0, Or.inl (hHQ ⟨h, hxV⟩)⟩

/-- The compact rearrangement at the end of the equal-radius argument. `T` lies in the
relative interior of `Q`, and `B` contains every lower-half point joined to `Q` by a unit edge. -/
theorem closed_rearrangement {A F H T Q B O : Set E} (hA : IsCompact A) (hd : diam A ≤ 1)
    (hF : IsCompact F) (hH : IsCompact H) (hQ : IsCompact Q) (hB : IsCompact B)
    (hFA : F ⊆ A) (hHA : H ⊆ A) (hQA : Q ⊆ A) (hBF : B ⊆ F) (hFH : A ⊆ F ∪ H)
    (hO : IsOpen O) (hTO : T ⊆ O) (hOQ : O ∩ A ⊆ Q) (hBT : Disjoint B T) (hQd : diam Q < 1)
    (hBQ : ∀ x ∈ F, ∀ y ∈ Q, UnitEdge x y → x ∈ B)
    (hFedge : ∀ x ∈ F, ∀ y ∈ F, UnitEdge x y → x ∈ H) {N : ℕ}
    (C : Fin N → Set E) (hc : ∀ i, IsClosed (C i)) (hcov : A ⊆ ⋃ i, C i)
    {p : E} {i₀ : Fin N} (hpB : p ∈ B) (hpC : p ∈ C i₀)
    (hpNo : ∀ y ∈ A, y ∉ T → y ∈ C i₀ → ¬ UnitEdge p y)
    (hHedge : ∀ i, ∀ x ∈ H, ∀ y ∈ H, x ∉ T → y ∉ T → x ≠ p → y ≠ p →
      x ∈ C i → y ∈ C i → ¬ UnitEdge x y)
    (hBedge : ∀ i, ∀ x ∈ B, x ≠ p → ∀ y ∈ A, x ∈ C i → y ∈ C i → ¬ UnitEdge x y) :
    CompactCover A (N + 1) 1 := by
  classical
  have symm {x y : E} (h : UnitEdge x y) : UnitEdge y x := by simpa only [UnitEdge, dist_comm] using h
  let M := (H \ O) ∪ B
  let P (i : Fin N) := M ∩ C i
  have hM : IsCompact M := (hH.diff hO).union hB
  have hMA : M ⊆ A := union_subset (sdiff_subset.trans hHA) (hBF.trans hFA)
  have hMT : Disjoint M T := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) ht
    · exact hx.2 (hTO ht)
    · exact Set.disjoint_left.mp hBT hx ht
  have hPc : ∀ i, IsCompact (P i) := fun i => hM.inter_right (hc i)
  have hPM : ∀ i, P i ⊆ M := fun _ => inter_subset_left
  have hPCov : ⋃ i, P i = M := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi.1
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hMA hx))
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hPEdge : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, x ≠ p → y ≠ p → ¬ UnitEdge x y := by
    intro i x hx y hy hxp hyp he
    rcases hx.1 with hxM | hxB
    · rcases hy.1 with hyM | hyB
      · exact hHedge i x hxM.1 y hyM.1 (Set.disjoint_left.mp hMT hx.1)
          (Set.disjoint_left.mp hMT hy.1) hxp hyp hx.2 hy.2 he
      · exact hBedge i y hyB hyp x (hMA hx.1) hy.2 hx.2 (symm he)
    · exact hBedge i x hxB hxp y (hMA hy.1) hx.2 hy.2 he
  have hP₀ : ∀ x ∈ P i₀, ∀ y ∈ P i₀, ¬ UnitEdge x y := by
    intro x hx y hy he
    by_cases hx' : x = p
    · exact hpNo y (hMA hy.1) (Set.disjoint_left.mp hMT hy.1) hy.2 (hx' ▸ he)
    by_cases hy' : y = p
    · exact hpNo x (hMA hx.1) (Set.disjoint_left.mp hMT hx.1) hx.2 (hy' ▸ symm he)
    exact hPEdge i₀ x hx y hy hx' hy' he
  obtain ⟨G, hG, hGc⟩ := rearrange_at_point hM ((diam_mono hMA hA.isBounded).trans hd)
    P hPc hPM hPCov (show p ∈ P i₀ from ⟨Or.inr hpB, hpC⟩) hP₀ hPEdge
  exact closed_rearrangement_finish hA hd hF hQ hFA hHA hQA hFH hO hOQ hQd hBQ hFedge
    ⟨G, hG, hGc⟩ hBF

end BorsukFormal
