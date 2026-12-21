module

public import BorsukFormal.CenterSelection

@[expose] public section

open Set Metric Bornology

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E]

/-- The smaller endpoint norm squared, maximized over all unit chords. -/
def ActiveCut (K : Set E) (r : ℝ) : Prop :=
  (∃ p ∈ K, ∃ q ∈ K, UnitEdge p q ∧ min (‖p‖ ^ 2) (‖q‖ ^ 2) = r) ∧
    ∀ x ∈ K, ∀ y ∈ K, UnitEdge x y → min (‖x‖ ^ 2) (‖y‖ ^ 2) ≤ r

def CentralCut (K : Set E) (r : ℝ) : Set E := K ∩ {x | ‖x‖ ^ 2 ≤ r}

theorem exists_activeCut {K : Set E} (hK : IsCompact K) (hd : diam K = 1) :
    ∃ r, ActiveCut K r := by
  have hne : K.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    simp [h] at hd
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam_of_isCompact hK hne
  let S : Set (E × E) := (K ×ˢ K) ∩ {z | dist z.1 z.2 = 1}
  have hS : IsCompact S := (hK.prod hK).inter_right
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  have hSne : S.Nonempty := ⟨(x, y), ⟨hx, hy⟩, hxy.trans hd⟩
  obtain ⟨z, hz, hm⟩ := hS.exists_isMaxOn hSne
    (((continuous_fst.norm.pow 2).min (continuous_snd.norm.pow 2))).continuousOn
  exact ⟨_, ⟨z.1, hz.1.1, z.2, hz.1.2, hz.2, rfl⟩,
    fun x hx y hy he => hm (show (x, y) ∈ S from ⟨⟨hx, hy⟩, he⟩)⟩

theorem isCompact_centralCut {K : Set E} (hK : IsCompact K) (r : ℝ) :
    IsCompact (CentralCut K r) := hK.inter_right
  (isClosed_le (continuous_norm.pow 2) continuous_const)

theorem activeCut_edge_meets {K : Set E} {r : ℝ} (hr : ActiveCut K r) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (he : UnitEdge x y) :
    x ∈ CentralCut K r ∨ y ∈ CentralCut K r := by
  have h := hr.2 x hx y hy he
  rw [min_le_iff] at h
  exact h.imp (fun h => ⟨hx, h⟩) (fun h => ⟨hy, h⟩)

theorem balanced_of_equal_activeChords {K : Set E} {r : ℝ}
    (hall : ∀ x ∈ K, ∀ y ∈ K, UnitEdge x y → min (‖x‖ ^ 2) (‖y‖ ^ 2) = r → ‖x‖ = ‖y‖)
    {p q : E} (hp : p ∈ K) (hq : q ∈ K) (he : UnitEdge p q) (hp' : ‖p‖ ^ 2 = r)
    (hq' : ‖q‖ = ‖p‖) : BalancedAt K 0 p := by
  constructor
  · exact ⟨q, ⟨hq, he⟩, by simpa only [sub_zero] using hq'⟩
  · rintro y ⟨hy, hpy⟩
    simp only [sub_zero]
    by_contra! hh
    have hmin : min (‖p‖ ^ 2) (‖y‖ ^ 2) = r := by
      rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hh.le 2), hp']
    exact hh.ne (hall p hp y hy hpy hmin)

/-- Compact blocks of the cut can be thickened in the parent set. The closed remainder
misses the cut, so it has no unit chord. -/
theorem ActiveCut.extend_cover {K : Set E} {r : ℝ} (hr : ActiveCut K r)
    (hK : IsCompact K) (hd : diam K ≤ 1) {n : ℕ}
    (hcover : CompactCover (CentralCut K r) n 1) : CompactCover K (n + 1) 1 := by
  classical
  obtain ⟨C, hC, hCov⟩ := hcover
  have hsub (i : Fin n) : C i ⊆ K := fun x hx =>
    (show x ∈ CentralCut K r from hCov ▸ (mem_iUnion.mpr ⟨i, hx⟩)).1
  choose D U hD hDdiam hDK hU hCU hUD using
    fun i => compact_thickening_within hK (hsub i) (hC i).2
  let R := K \ ⋃ i, U i
  have hR : IsCompact R := hK.diff (isOpen_iUnion hU)
  have hcutU : CentralCut K r ⊆ ⋃ i, U i := by
    rw [← hCov]
    exact iUnion_mono hCU
  have hRdiam : diam R < 1 := compact_diam_lt_one hR sdiff_subset hK.isBounded hd (by
    intro x hx y hy hxy
    rcases activeCut_edge_meets hr hx.1 hy.1 hxy with h | h
    · exact hx.2 (hcutU h)
    · exact hy.2 (hcutU h))
  let G : Fin (n + 1) → Set E := Fin.cases R D
  refine ⟨G, Fin.cases ⟨hR, hRdiam⟩ (fun i => ⟨hD i, hDdiam i⟩), ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.cases (fun hi => hi.1) (fun i hi => hDK i hi) i hi
  · intro hx
    by_cases h : x ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨i.succ, hUD i ⟨hi, hx⟩⟩
    · exact ⟨0, hx, h⟩

end BorsukFormal
