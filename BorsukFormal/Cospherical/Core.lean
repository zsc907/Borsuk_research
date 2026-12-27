module

public import BorsukFormal.Basic

@[expose] public section

open Set Metric

namespace BorsukFormal.Cospherical

variable {E : Type*} [MetricSpace E]

/-- The endpoints of the unit edges of a normalized set. -/
def unitEndpoints (K : Set E) : Set E :=
  {x | x ∈ K ∧ ∃ y ∈ K, UnitEdge x y}

theorem unitEndpoints_subset (K : Set E) : unitEndpoints K ⊆ K :=
  fun _ hx => hx.1

theorem isCompact_unitEndpoints {K : Set E} (hK : IsCompact K) :
    IsCompact (unitEndpoints K) := by
  let P : Set (E × E) := (K ×ˢ K) ∩ {p | dist p.1 p.2 = (1 : ℝ)}
  have hP : IsCompact P :=
    (hK.prod hK).inter_right (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  have hproj : Prod.fst '' P = unitEndpoints K := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      exact ⟨ha, b, hb, hab⟩
    · rintro ⟨hx, y, hy, hxy⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
  rw [← hproj]
  exact hP.image continuous_fst

theorem diam_unitEndpoints_eq_one {K : Set E} (hK : IsCompact K) (hd : diam K = 1) :
    diam (unitEndpoints K) = 1 := by
  have hne : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with he | hn
    · simp [he] at hd
    · exact hn
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam_of_isCompact hK hne
  have hxy₁ : UnitEdge x y := hxy.trans hd
  have hyx₁ : UnitEdge y x := by simpa only [UnitEdge, dist_comm] using hxy₁
  have hxE : x ∈ unitEndpoints K := ⟨hx, y, hy, hxy₁⟩
  have hyE : y ∈ unitEndpoints K := ⟨hy, x, hx, hyx₁⟩
  exact le_antisymm ((diam_mono (unitEndpoints_subset K) hK.isBounded).trans hd.le)
    (hxy₁.ge.trans (dist_le_diam_of_mem (isCompact_unitEndpoints hK).isBounded hxE hyE))

/-- Intersect closed covering sets with the compact ambient set and use the absence
of unit edges to obtain a uniform strict diameter bound on each block. -/
theorem compactCover_of_closed_cover {K : Set E} {n : ℕ} (hK : IsCompact K)
    (hd : diam K ≤ 1) (C : Fin n → Set E) (hc : ∀ i, IsClosed (C i))
    (hcov : K ⊆ ⋃ i, C i)
    (hno : ∀ i, ∀ x ∈ K ∩ C i, ∀ y ∈ K ∩ C i, ¬ UnitEdge x y) :
    CompactCover K n 1 := by
  refine ⟨fun i => K ∩ C i, ?_, subset_antisymm (iUnion_subset fun _ => inter_subset_left) ?_⟩
  · intro i
    have hi := hK.inter_right (hc i)
    exact ⟨hi, compact_diam_lt_one hi inter_subset_left hK.isBounded hd (hno i)⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩

/-- A strict cover of the endpoints extends to the entire compact set. -/
theorem compactCover_of_unitEndpoints {K : Set E} (hK : IsCompact K) (hd : diam K ≤ 1)
    (hc : CompactCover (unitEndpoints K) 5 1) : CompactCover K 5 1 := by
  classical
  obtain ⟨C, hC, hcov⟩ := hc
  have hCK (i : Fin 5) : C i ⊆ K := by
    intro x hx
    have he : x ∈ unitEndpoints K := hcov ▸ mem_iUnion.mpr ⟨i, hx⟩
    exact he.1
  choose D U hDc hDd hDK hUo hCU hUD using fun i =>
    compact_thickening_within hK (hCK i) (hC i).2
  let G := ⋃ i, U i
  let R := K \ G
  have hRc : IsCompact R := hK.diff (isOpen_iUnion hUo)
  have heG : unitEndpoints K ⊆ G := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ hx)
    exact mem_iUnion.mpr ⟨i, hCU i hi⟩
  have hno {x y : E} (hx : x ∈ R) (hy : y ∈ K) : ¬ UnitEdge x y :=
    fun h => hx.2 (heG ⟨hx.1, y, hy, h⟩)
  let B (i : Fin 5) := if i = 0 then D i ∪ R else D i
  have hb0 : B 0 = D 0 ∪ R := by simp [B]
  have hsub : D 0 ∪ R ⊆ K := union_subset (hDK 0) sdiff_subset
  have hb (i : Fin 5) : B i ⊆ K := by
    by_cases hi : i = 0
    · subst i
      rw [hb0]
      exact hsub
    · simpa only [B, ite_eq_right hi] using hDK i
  refine ⟨B, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      rw [hb0]
      refine ⟨(hDc 0).union hRc, compact_diam_lt_one ((hDc 0).union hRc)
        hsub hK.isBounded hd ?_⟩
      intro x hx y hy h
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · have hle := dist_le_diam_of_mem (hDc 0).isBounded hx hy
        exact (hDd 0).not_ge (h ▸ hle)
      · exact hno hy (hDK 0 hx) (by simpa only [UnitEdge, dist_comm] using h)
      · exact hno hx (hDK 0 hy) h
      · exact hno hx hy.1 h
    · simpa only [B, ite_eq_right hi] using And.intro (hDc i) (hDd i)
  · ext x
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hb i hi
    · intro hx
      by_cases hg : x ∈ G
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hg
        have hxD := hUD i ⟨hi, hx⟩
        refine mem_iUnion.mpr ⟨i, ?_⟩
        by_cases hi0 : i = 0
        · subst i
          rw [hb0]
          exact Or.inl hxD
        · simpa only [B, ite_eq_right hi0] using hxD
      · exact mem_iUnion.mpr ⟨0, by rw [hb0]; exact Or.inr ⟨hx, hg⟩⟩

/-- Finite color fibres are compact, so a proper unit-edge coloring gives a strict cover. -/
theorem compactCover_of_finite_coloring {K : Set E} {n : ℕ}
    (hK : K.Finite) (hd : diam K ≤ 1) (color : K → Fin n)
    (proper : ∀ x y : K, UnitEdge x.1 y.1 → color x ≠ color y) :
    CompactCover K n 1 := by
  let C (i : Fin n) : Set E := {x | ∃ hx : x ∈ K, color ⟨x, hx⟩ = i}
  have hsub (i : Fin n) : C i ⊆ K := fun _ hx => hx.1
  refine ⟨C, ?_, ?_⟩
  · intro i
    have hc := (hK.subset (hsub i)).isCompact
    refine ⟨hc, compact_diam_lt_one hc (hsub i) hK.isCompact.isBounded hd ?_⟩
    intro x hx y hy h
    obtain ⟨hxK, hxcolor⟩ := hx
    obtain ⟨hyK, hycolor⟩ := hy
    exact proper ⟨x, hxK⟩ ⟨y, hyK⟩ h (hxcolor.trans hycolor.symm)
  · exact subset_antisymm (iUnion_subset hsub) fun x hx =>
      mem_iUnion.mpr ⟨color ⟨x, hx⟩, hx, rfl⟩

end BorsukFormal.Cospherical
