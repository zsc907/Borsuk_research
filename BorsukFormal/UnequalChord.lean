module

public import BorsukFormal.ActiveChord

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal

/-- A finite cover by closed cones that have nonnegative internal inner products. -/
structure AcuteConeCover (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : ℕ) where
  cone : Fin N → Set E
  closed : ∀ i, IsClosed (cone i)
  zero_mem : ∀ i, 0 ∈ cone i
  smul_mem : ∀ i {t : ℝ}, 0 ≤ t → ∀ {x}, x ∈ cone i → t • x ∈ cone i
  acute : ∀ i x, x ∈ cone i → ∀ y, y ∈ cone i → 0 ≤ ⟪x, y⟫
  cover : ∀ x, ∃ i, x ∈ cone i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem exists_cap_threshold {A : Set E} (hA : IsCompact A) {f : E → ℝ}
    (hf : Continuous f) (hno : ∀ x ∈ A, ∀ y ∈ A, f x ≤ 0 → f y ≤ 0 → ¬ UnitEdge x y) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, f x ≤ δ → f y ≤ δ → ¬ UnitEdge x y := by
  let S := (A ×ˢ A) ∩ {p : E × E | UnitEdge p.1 p.2}
  have hS : IsCompact S := (hA.prod hA).inter_right
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  rcases S.eq_empty_or_nonempty with hEmpty | hne
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx y hy _ _ he
    have h : (x, y) ∈ S := ⟨⟨hx, hy⟩, he⟩
    rw [hEmpty] at h
    exact h.elim
  · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne
      (((hf.comp continuous_fst).max (hf.comp continuous_snd))).continuousOn
    have hp' : 0 < max (f p.1) (f p.2) := by
      by_contra! h
      exact hno p.1 hp.1.1 p.2 hp.1.2 ((le_max_left ..).trans h) ((le_max_right ..).trans h) hp.2
    refine ⟨max (f p.1) (f p.2) / 2, by positivity, ?_⟩
    intro x hx y hy hxδ hyδ he
    have hm : max (f p.1) (f p.2) ≤ max (f x) (f y) := hmin
      (show (x, y) ∈ S from ⟨⟨hx, hy⟩, he⟩)
    linarith only [hp', hm.trans (max_le hxδ hyδ)]

/-- If two points in the closed midpoint half-ball have unit distance, both are on its
boundary. This also handles the closed remainder of the equal-radius branch. -/
theorem Chord.midpoint_boundary {C : Chord E} {x y : E}
    (hx : (C.coord x).normSq ≤ 1 / 4) (hy : (C.coord y).normSq ≤ 1 / 4)
    (he : UnitEdge x y) : (C.coord x).normSq = 1 / 4 ∧ (C.coord y).normSq = 1 / 4 := by
  simp only [C.coord_normSq] at hx hy ⊢
  have hxn : ‖x - C.midpoint‖ ≤ 1 / 2 :=
    le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) (by nlinarith only [hx])
  have hyn : ‖y - C.midpoint‖ ≤ 1 / 2 :=
    le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) (by nlinarith only [hy])
  have h := dist_triangle x C.midpoint y
  change dist x y = 1 at he
  rw [he, dist_comm C.midpoint y, dist_eq_norm, dist_eq_norm] at h
  rw [show ‖x - C.midpoint‖ = 1 / 2 by linarith,
    show ‖y - C.midpoint‖ = 1 / 2 by linarith]
  norm_num

/-- Lemma 3, unequal-radius branch. The nonpositive cap can be enlarged strictly, and the
remaining points shrink in every closed transverse block. -/
theorem Chord.unequal_cover {C : Chord E} {A : Set E} {N : ℕ}
    (hA : IsCompact A) (hd : diam A ≤ 1) (hh : 0 < C.h) (hβ : 4 * C.β ^ 2 < 1)
    (ha : ∀ x ∈ A, (C.coord x).InCut C.β C.h) (D : AcuteConeCover C.axes.transverse N) :
    CompactCover A (N + 1) 1 := by
  let f (x : E) := (C.coord x).xi
  have hfc : Continuous f := C.axes.continuous_xi C.midpoint
  have hno : ∀ x ∈ A, ∀ y ∈ A, f x ≤ 0 → f y ≤ 0 → ¬ UnitEdge x y := by
    intro x hx y hy hxf hyf he
    have hnx := ChordPoint.nonpos_normSq_le C.β_nonneg C.h_nonneg (ha x hx) hxf
    have hny := ChordPoint.nonpos_normSq_le C.β_nonneg C.h_nonneg (ha y hy) hyf
    obtain ⟨hbx, hby⟩ := C.midpoint_boundary hnx hny he
    have heq (z : E) (hz : z ∈ A) (hfz : f z ≤ 0) (hb : (C.coord z).normSq = 1 / 4) : z = C.left := by
      obtain ⟨hxi, hz', hw⟩ := ChordPoint.nonpos_boundary_eq_endpoint C.β_nonneg hh (ha z hz) hfz hb
      apply C.eq_left_of_coord_eq
      cases hcz : C.coord z with
      | mk xi a w =>
        simp only [hcz] at hxi hz' hw
        simp [ChordPoint.leftEndpoint, hxi, hz', hw]
    change dist x y = 1 at he
    simp [heq x hx hxf hbx, heq y hy hyf hby] at he
  obtain ⟨δ, hδ, hcap⟩ := exists_cap_threshold hA hfc hno
  let L : Set E := A ∩ {x | f x ≤ δ}
  let H (i : Fin N) : Set E := A ∩ ({x | δ ≤ f x} ∩ {x | (C.coord x).w ∈ D.cone i})
  have hL : IsCompact L := hA.inter_right (isClosed_le hfc continuous_const)
  have hH (i : Fin N) : IsCompact (H i) := hA.inter_right
    ((isClosed_le continuous_const hfc).inter ((D.closed i).preimage (C.axes.continuous_w C.midpoint)))
  have hLd : diam L < 1 := compact_diam_lt_one hL inter_subset_left hA.isBounded hd
    (fun x hx y hy => hcap x hx.1 y hy.1 hx.2 hy.2)
  have hHd (i : Fin N) : diam (H i) < 1 := by
    apply compact_diam_lt_one (hH i) inter_subset_left hA.isBounded hd
    intro x hx y hy he
    have h := ChordPoint.dist_slack_ge C.β_nonneg C.h_nonneg (ha x hx.1) (ha y hy.1)
      (hδ.le.trans hx.2.1) (hδ.le.trans hy.2.1) (D.acute i _ hx.2.2 _ hy.2.2)
    change dist x y = 1 at he
    rw [C.coord_distSq, he] at h
    have hxpos : 0 < (C.coord x).xi := hδ.trans_le hx.2.1
    have hypos : 0 < (C.coord y).xi := hδ.trans_le hy.2.1
    have hpos : 0 < 2 * (1 - 4 * C.β ^ 2) * (C.coord x).xi * (C.coord y).xi := by
      positivity
    linarith only [h, hpos]
  let B : Fin (N + 1) → Set E := Fin.cases L H
  refine ⟨B, Fin.cases ⟨hL, hLd⟩ (fun i => ⟨hH i, hHd i⟩), ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.cases (fun hi => hi.1) (fun i hi => hi.1) i hi
  · intro hx
    rcases le_total (f x) δ with hl | hh
    · exact ⟨0, hx, hl⟩
    · obtain ⟨i, hi⟩ := D.cover (C.coord x).w
      exact ⟨i.succ, hx, hh, hi⟩

end BorsukFormal
