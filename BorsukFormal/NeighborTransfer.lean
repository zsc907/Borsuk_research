module

public import BorsukFormal.TransverseLimits
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def transferRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem transferRadius_pos (n : ℕ) : 0 < transferRadius n := by unfold transferRadius; positivity

theorem tendsto_transferRadius : Tendsto transferRadius atTop (𝓝 0) := by
  unfold transferRadius
  exact tendsto_one_div_add_atTop_nhds_zero_nat

namespace Chord

variable (C : Chord E)

def lowerHalf (A : Set E) : Set E := A ∩ {x | (C.coord x).xi ≤ 0}
def upperHalf (A : Set E) : Set E := A ∩ {x | 0 ≤ (C.coord x).xi}

def transferZone (A : Set E) (r : ℝ) : Set E := A ∩ cthickening r (C.planarNeighbors A)

def transferred (A : Set E) (r : ℝ) : Set E :=
  {x ∈ C.lowerHalf A | ∃ y ∈ C.transferZone A r, UnitEdge x y}

theorem isCompact_lowerHalf {A : Set E} (hA : IsCompact A) : IsCompact (C.lowerHalf A) :=
  hA.inter_right (isClosed_le (C.axes.continuous_xi C.midpoint) continuous_const)

theorem isCompact_upperHalf {A : Set E} (hA : IsCompact A) : IsCompact (C.upperHalf A) :=
  hA.inter_right (isClosed_le continuous_const (C.axes.continuous_xi C.midpoint))

theorem isCompact_transferZone {A : Set E} (hA : IsCompact A) (r : ℝ) :
    IsCompact (C.transferZone A r) := hA.inter_right isClosed_cthickening

theorem isCompact_transferred {A : Set E} (hA : IsCompact A) (r : ℝ) :
    IsCompact (C.transferred A r) := by
  let B := (C.lowerHalf A ×ˢ C.transferZone A r) ∩ {p : E × E | UnitEdge p.1 p.2}
  have hB : IsCompact B := ((C.isCompact_lowerHalf hA).prod (C.isCompact_transferZone hA r)).inter_right
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  have he : C.transferred A r = Prod.fst '' B := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, he⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, he⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact ⟨h.1.1, y, h.1.2, h.2⟩
  rw [he]
  exact hB.image continuous_fst

set_option maxHeartbeats 800000 in
private theorem limit_mem_planarNeighbors {A : Set E} (hA : IsCompact A) {y : E}
    {Y : ℕ → E} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hY : ∀ n, Y n ∈ C.transferZone A (transferRadius (φ n))) (hlim : Tendsto Y atTop (𝓝 y)) :
    y ∈ C.planarNeighbors A := by
  let T := C.planarNeighbors A
  have hT := C.isCompact_planarNeighbors hA
  have hTne : T.Nonempty := by
    by_contra! hn
    have hy := (hY 0).2
    change Y 0 ∈ cthickening _ T at hy
    rw [hn, cthickening_empty] at hy
    exact hy.elim
  have hlevel (n : ℕ) : infDist (Y n) T ≤ transferRadius (φ n) := by
    have hn := (hY n).2
    change Y n ∈ cthickening _ T at hn
    rw [hT.cthickening_eq_biUnion_closedBall (transferRadius_pos _).le] at hn
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hn
    exact (infDist_le_dist_of_mem ht).trans hyt
  have hf : Tendsto (fun n => infDist (Y n) T) atTop (𝓝 (infDist y T)) :=
    ((continuous_infDist_pt (s := T)).tendsto y).comp hlim
  have hr : Tendsto (fun n => transferRadius (φ n)) atTop (𝓝 0) :=
    tendsto_transferRadius.comp hφ
  exact (hT.isClosed.mem_iff_infDist_zero hTne).mpr
    (le_antisymm (le_of_tendsto_of_tendsto' hf hr hlevel) infDist_nonneg)

set_option maxHeartbeats 1200000 in
/-- At sufficiently small transfer radii, moving lower-half points joined to the planar
neighborhood have no same-cone unit edge in the cut. -/
theorem eventually_transferred_no_edge [ProperSpace E] {A : Set E} (hA : IsCompact A) (hd : diam A ≤ 1)
    (hp : C.left ∈ A) (hh : C.h = 0) (hb : 0 < C.β) (hCut : ∀ x ∈ A, (C.coord x).InCut C.β C.h)
    (hangle : ∀ y ∈ C.planarNeighbors A, (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2))
    (hTO : C.planarNeighbors A ⊆ C.planarNeighborhood C.β) {N : ℕ} (D : AcuteConeCover C.axes.transverse N)
    (havoid : ∀ i u, u ∈ C.pureLimitDirections A → ∀ v ∈ C.projectedNeighborDirections A,
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → ¬(u ∈ D.cone i ∧ v ∈ D.cone i)) :
    ∀ᶠ n in atTop, ∀ i x, x ∈ C.transferred A (transferRadius n) → x ≠ C.left →
      ∀ z ∈ A, (C.coord x).w ∈ D.cone i → (C.coord z).w ∈ D.cone i → ¬ UnitEdge x z := by
  classical
  rw [eventually_all]
  intro i
  by_contra! hbad
  rw [Filter.frequently_atTop] at hbad
  choose g hg X hXB hXp Z hZA hXcone hZcone hXZ using hbad
  choose Y hY hXY using fun n => (hXB n).2
  let V (n : ℕ) := unitDisplacement C.left (X n)
  have hVnorm (n) : ‖V n‖ = 1 := norm_unitDisplacement (hXp n)
  let S := C.lowerHalf A ×ˢ (A ×ˢ (A ×ˢ sphere (0 : E) 1))
  have hS : IsCompact S := (C.isCompact_lowerHalf hA).prod
    (hA.prod (hA.prod (isCompact_sphere _ _)))
  let seq (n : ℕ) := (X n, Y n, Z n, V n)
  have hseq (n : ℕ) : seq n ∈ S := ⟨(hXB n).1, (hY n).1, hZA n,
    by simpa only [mem_sphere, dist_zero_right] using hVnorm n⟩
  obtain ⟨⟨x, y, z, v⟩, hxyzv, φ, hφ, hl⟩ := hS.tendsto_subseq hseq
  have hXlim := (continuous_fst.tendsto (x, y, z, v)).comp hl
  have hYZV := (continuous_snd.tendsto (x, y, z, v)).comp hl
  have hYlim := (continuous_fst.tendsto (y, z, v)).comp hYZV
  have hZV := (continuous_snd.tendsto (y, z, v)).comp hYZV
  have hZlim := (continuous_fst.tendsto (z, v)).comp hZV
  have hVlim := (continuous_snd.tendsto (z, v)).comp hZV
  change Tendsto (X ∘ φ) atTop (𝓝 x) at hXlim
  change Tendsto (Y ∘ φ) atTop (𝓝 y) at hYlim
  change Tendsto (Z ∘ φ) atTop (𝓝 z) at hZlim
  change Tendsto (V ∘ φ) atTop (𝓝 v) at hVlim
  have hgφ : Tendsto (g ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun n => hg (φ n)) hφ.tendsto_atTop
  have hyT : y ∈ C.planarNeighbors A := C.limit_mem_planarNeighbors hA hgφ
    (fun n => hY (φ n)) hYlim
  have hxy : UnitEdge x y := by
    exact tendsto_nhds_unique (hXlim.dist hYlim)
      (tendsto_const_nhds.congr (fun n => (hXY (φ n)).symm))
  have hxp : x = C.left := by
    by_contra hx'
    have hyw : (C.coord y).w = 0 := hyT.2
    have hpy := (dist_le_diam_of_mem hA.isBounded hp hyT.1.1).trans hd
    exact C.nonpos_planar_neighborhood_no_edge hb hh (hCut x hxyzv.1.1) hxyzv.1.2 hx'
      (hTO hyT) hpy (by rw [hyw, inner_zero_right]) hxy
  subst x
  have hxA (n : ℕ) : X (φ n) ∈ A ∧ X (φ n) ≠ C.left := ⟨(hXB (φ n)).1.1, hXp (φ n)⟩
  obtain ⟨_, hvy⟩ := unitDisplacement_limit_orthogonal hA.isBounded hd hp hyT.1.1 hxA
    (fun n => (hY (φ n)).1) (fun n => hXY (φ n)) hXlim hYlim hVlim
  obtain ⟨hpz, hvz⟩ := unitDisplacement_limit_orthogonal hA.isBounded hd hp hxyzv.2.2.1 hxA
    (fun n => hZA (φ n)) (fun n => hXZ (φ n)) hXlim hZlim hVlim
  have hα : 0 < (C.coord y).z + 1 / 2 := by
    have hy' := hTO hyT
    have hyy : 0 < 2 * ((C.coord y).z + 1 / 2) - 1 := hy'.1
    linarith only [hyy]
  have hvW := C.limit_mem_transverse hh (fun n =>
    ⟨hXp (φ n), (hXB (φ n)).1.2, hCut _ (hxA n).1⟩) hVlim hyT hα (hangle y hyT) hvy
  let u : C.axes.transverse := ⟨v, hvW⟩
  have hu : u ∈ C.pureLimitDirections A := ⟨X ∘ φ, hxA, hXlim, hVlim⟩
  have hu1 : ‖u‖ = 1 := by
    change ‖v‖ = 1
    simpa only [mem_sphere, dist_zero_right] using hxyzv.2.2.2
  have huI : u ∈ D.cone i := by
    have hproj := (C.axes.continuous_project.tendsto v).comp hVlim
    have hpvu : C.axes.project v = u := C.axes.project_coe u
    rw [hpvu] at hproj
    exact (D.closed i).mem_of_tendsto hproj (Eventually.of_forall (fun n => by
      change C.axes.project (unitDisplacement C.left (X (φ n))) ∈ D.cone i
      rw [C.project_unitDisplacement]
      exact D.smul_mem i (by positivity) (hXcone (φ n))))
  by_cases hzT : z ∈ C.planarNeighbors A
  · have hzNear : ∀ᶠ n in atTop, Z (φ n) ∈ C.planarNeighborhood C.β :=
      hZlim.eventually ((C.isOpen_planarNeighborhood C.β).mem_nhds (hTO hzT))
    obtain ⟨n, hn⟩ := hzNear.exists
    have hpy : dist C.left (Z (φ n)) ≤ 1 := (dist_le_diam_of_mem hA.isBounded hp (hZA (φ n))).trans hd
    exact C.nonpos_planar_neighborhood_no_edge hb hh (hCut _ (hxA n).1) (hXB (φ n)).1.2 (hxA n).2
      hn hpy (D.acute i _ (hXcone (φ n)) _ (hZcone (φ n))) (hXZ (φ n))
  · have hzW : (C.coord z).w ≠ 0 := fun he => hzT ⟨⟨hxyzv.2.2.1, hpz⟩, he⟩
    let w := (‖(C.coord z).w‖⁻¹ : ℝ) • (C.coord z).w
    have hw : w ∈ C.projectedNeighborDirections A := ⟨z, ⟨hxyzv.2.2.1, hpz⟩, hzW, rfl⟩
    have hwI₀ : (C.coord z).w ∈ D.cone i := (D.closed i).mem_of_tendsto
      (((C.axes.continuous_w C.midpoint).tendsto z).comp hZlim)
      (Eventually.of_forall (fun n => hZcone (φ n)))
    have hwI : w ∈ D.cone i := D.smul_mem i (by positivity) hwI₀
    have hw1 : ‖w‖ = 1 := norm_smul_inv_norm hzW
    have huv : ⟪u, w⟫ = 0 := by
      have hvz' : ⟪u, (C.coord z).w⟫ = 0 := (C.inner_transverse_delta u z).symm.trans hvz
      rw [real_inner_smul_right, hvz', mul_zero]
    exact havoid i u hu w hw hu1 hw1 huv ⟨huI, hwI⟩

end Chord

end BorsukFormal
