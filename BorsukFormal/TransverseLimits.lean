module

public import BorsukFormal.EqualChordGeometry

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def unitDisplacement (p x : E) : E := (‖x - p‖⁻¹ : ℝ) • (x - p)

theorem norm_unitDisplacement {p x : E} (hx : x ≠ p) : ‖unitDisplacement p x‖ = 1 :=
  norm_smul_inv_norm (sub_ne_zero.mpr hx)

private theorem unitDisplacement_inner (p x y : E) :
    ⟪unitDisplacement p x, y - p⟫ = ‖x - p‖⁻¹ * ⟪x - p, y - p⟫ :=
  real_inner_smul_left _ _ _

private theorem norm_sub_edge_identity (p x y : E) :
    dist x y ^ 2 = ‖x - p‖ ^ 2 + dist p y ^ 2 - 2 * ⟪x - p, y - p⟫ := by
  rw [dist_eq_norm x y, show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real,
    dist_comm p y, dist_eq_norm]
  ring

theorem unitDisplacement_inner_lower {p x y : E} (hx : x ≠ p) (hpy : UnitEdge p y)
    (hxy : dist x y ≤ 1) : ‖x - p‖ ≤ 2 * ⟪unitDisplacement p x, y - p⟫ := by
  change dist p y = 1 at hpy
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hd := pow_le_pow_left₀ dist_nonneg hxy 2
  rw [norm_sub_edge_identity p, hpy, one_pow] at hd
  rw [unitDisplacement_inner, show 2 * (‖x - p‖⁻¹ * ⟪x - p, y - p⟫) =
      (2 * ⟪x - p, y - p⟫) / ‖x - p‖ by ring]
  exact (le_div_iff₀ hn).2 (by nlinarith only [hd])

theorem unitDisplacement_inner_upper {p x y : E} (hx : x ≠ p) (hpy : dist p y ≤ 1)
    (hxy : UnitEdge x y) : 2 * ⟪unitDisplacement p x, y - p⟫ ≤ ‖x - p‖ := by
  change dist x y = 1 at hxy
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hd := pow_le_pow_left₀ dist_nonneg hpy 2
  have h := norm_sub_edge_identity p x y
  rw [hxy, one_pow] at h
  rw [unitDisplacement_inner, show 2 * (‖x - p‖⁻¹ * ⟪x - p, y - p⟫) =
      (2 * ⟪x - p, y - p⟫) / ‖x - p‖ by ring]
  exact (div_le_iff₀ hn).2 (by nlinarith only [hd, h])

/-- A limiting unit displacement along one endpoint is orthogonal to the limiting unit
edge, even when the other endpoint moves along the sequence. -/
theorem unitDisplacement_limit_orthogonal {A : Set E} (hA : Bornology.IsBounded A) (hd : diam A ≤ 1)
    {p y v : E} (hp : p ∈ A) (hy : y ∈ A) {X Y : ℕ → E}
    (hX : ∀ n, X n ∈ A ∧ X n ≠ p) (hY : ∀ n, Y n ∈ A) (he : ∀ n, UnitEdge (X n) (Y n))
    (hXp : Tendsto X atTop (𝓝 p)) (hYy : Tendsto Y atTop (𝓝 y))
    (hv : Tendsto (fun n => unitDisplacement p (X n)) atTop (𝓝 v)) :
    UnitEdge p y ∧ ⟪v, y - p⟫ = 0 := by
  have hpy : UnitEdge p y := by
    have h := hXp.dist hYy
    have hconst : Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr (fun n => (he n).symm)
    exact tendsto_nhds_unique h hconst
  have hpc : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  have hN : Tendsto (fun n => ‖X n - p‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hXp.sub hpc).norm
  have hI : Tendsto (fun n => 2 * ⟪unitDisplacement p (X n), y - p⟫) atTop
      (𝓝 (2 * ⟪v, y - p⟫)) := tendsto_const_nhds.mul (hv.inner tendsto_const_nhds)
  have hI' : Tendsto (fun n => 2 * ⟪unitDisplacement p (X n), Y n - p⟫) atTop
      (𝓝 (2 * ⟪v, y - p⟫)) := tendsto_const_nhds.mul (hv.inner (hYy.sub hpc))
  have hlo := le_of_tendsto_of_tendsto' hN hI (fun n =>
    unitDisplacement_inner_lower (hX n).2 hpy ((dist_le_diam_of_mem hA (hX n).1 hy).trans hd))
  have hhi := le_of_tendsto_of_tendsto' hI' hN (fun n =>
    unitDisplacement_inner_upper (hX n).2 ((dist_le_diam_of_mem hA hp (hY n)).trans hd) (he n))
  exact ⟨hpy, by linarith only [hlo, hhi]⟩

namespace Chord

variable (C : Chord E)

theorem inner_delta_e (x : E) : ⟪C.axes.e, x - C.left⟫ = -(C.coord x).xi := by
  rw [← neg_sub, inner_neg_right, C.left_sub_coord, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, C.axes.en, (C.axes.mem_transverse.mp (C.coord x).w.2).1,
    real_inner_self_eq_norm_sq, C.axes.e_unit]
  ring

theorem inner_delta_n (x : E) : ⟪C.axes.n, x - C.left⟫ = (C.coord x).z + 1 / 2 := by
  have hne : ⟪C.axes.n, C.axes.e⟫ = 0 := by rw [real_inner_comm]; exact C.axes.en
  rw [← neg_sub, inner_neg_right, C.left_sub_coord, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, hne, (C.axes.mem_transverse.mp (C.coord x).w.2).2,
    real_inner_self_eq_norm_sq, C.axes.n_unit]
  ring

theorem inner_transverse_delta (u : C.axes.transverse) (x : E) :
    ⟪(u : E), x - C.left⟫ = ⟪u, (C.coord x).w⟫ := by
  have hue : ⟪(u : E), C.axes.e⟫ = 0 := by rw [real_inner_comm]; exact (C.axes.mem_transverse.mp u.2).1
  have hun : ⟪(u : E), C.axes.n⟫ = 0 := by rw [real_inner_comm]; exact (C.axes.mem_transverse.mp u.2).2
  rw [← neg_sub, inner_neg_right, C.left_sub_coord, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, hue, hun]
  change -( _ * 0 - _ * 0 - ⟪(u : E), ((C.coord x).w : E)⟫) = _
  simp

theorem project_unitDisplacement (x : E) :
    C.axes.project (unitDisplacement C.left x) = (‖x - C.left‖⁻¹ : ℝ) • (C.coord x).w := by
  rw [unitDisplacement, C.axes.project_smul, C.transverse_delta]

theorem nonpos_delta_bound {x : E} (hh : C.h = 0) (hx : (C.coord x).InCut C.β C.h)
    (hf : (C.coord x).xi ≤ 0) :
    0 ≤ ⟪C.axes.e, x - C.left⟫ ∧
    ‖x - C.left‖ ^ 2 ≤ ⟪C.axes.n, x - C.left⟫ - 2 * C.β * ⟪C.axes.e, x - C.left⟫ := by
  have hz := hx.2
  rw [hh] at hz
  have hdist := C.coord_distSq x C.left
  rw [C.coord_left, ChordPoint.distSq_leftEndpoint, dist_eq_norm] at hdist
  rw [C.inner_delta_e, C.inner_delta_n]
  exact ⟨neg_nonneg.mpr hf, by linarith only [hz, hdist]⟩

/-- Orthogonality to a planar unit neighbor forces both chord-plane components of the
limit displacement to vanish. -/
theorem limit_mem_transverse {v y : E} {A : Set E} (hh : C.h = 0)
    {X : ℕ → E} (hX : ∀ n, X n ≠ C.left ∧ (C.coord (X n)).xi ≤ 0 ∧
      (C.coord (X n)).InCut C.β C.h)
    (hv : Tendsto (fun n => unitDisplacement C.left (X n)) atTop (𝓝 v))
    (hy : y ∈ C.planarNeighbors A) (hα : 0 < (C.coord y).z + 1 / 2)
    (hangle : (C.coord y).xi < 2 * C.β * ((C.coord y).z + 1 / 2))
    (hortho : ⟪v, y - C.left⟫ = 0) : v ∈ C.axes.transverse := by
  let S := ⟪C.axes.e, v⟫
  let L := ⟪C.axes.n, v⟫
  have hse : Tendsto (fun n => ⟪C.axes.e, unitDisplacement C.left (X n)⟫) atTop (𝓝 S) :=
    tendsto_const_nhds.inner hv
  have hle : Tendsto (fun n => ⟪C.axes.n, unitDisplacement C.left (X n)⟫) atTop (𝓝 L) :=
    tendsto_const_nhds.inner hv
  have hnorm (n : ℕ) : 0 < ‖X n - C.left‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hX n).1)
  have hs : 0 ≤ S := ge_of_tendsto hse (Eventually.of_forall (fun n => by
    rw [unitDisplacement, real_inner_smul_right]
    exact mul_nonneg (by positivity) (C.nonpos_delta_bound hh (hX n).2.2 (hX n).2.1).1))
  have hl : 2 * C.β * S ≤ L := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.mul hse) hle (fun n => by
      simp only [unitDisplacement, real_inner_smul_right]
      have h := (C.nonpos_delta_bound hh (hX n).2.2 (hX n).2.1).2
      have hlin : 2 * C.β * ⟪C.axes.e, X n - C.left⟫ ≤ ⟪C.axes.n, X n - C.left⟫ := by
        linarith only [h, sq_nonneg ‖X n - C.left‖]
      calc
        _ = ‖X n - C.left‖⁻¹ * (2 * C.β * ⟪C.axes.e, X n - C.left⟫) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (hnorm n).le))
  have hyw : (C.coord y).w = 0 := hy.2
  have hY : y - C.left = ((C.coord y).z + 1 / 2) • C.axes.n - (C.coord y).xi • C.axes.e := by
    rw [← neg_sub, C.left_sub_coord, hyw, Submodule.coe_zero, sub_zero, neg_sub]
  have hn' : ⟪v, C.axes.n⟫ = L := by exact real_inner_comm _ _
  have he' : ⟪v, C.axes.e⟫ = S := by exact real_inner_comm _ _
  rw [hY, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hn', he'] at hortho
  let α := (C.coord y).z + 1 / 2
  let η := (C.coord y).xi
  change α * L - η * S = 0 at hortho
  change η < 2 * C.β * α at hangle
  change 0 < α at hα
  have hfin := mul_le_mul_of_nonneg_left hl hα.le
  have hs0 : S = 0 := by
    by_contra hz
    have hpos := mul_pos (sub_pos.mpr hangle) (lt_of_le_of_ne hs (Ne.symm hz))
    nlinarith only [hpos, hfin, hortho]
  have hl0 : L = 0 := by
    rw [hs0, mul_zero, sub_zero, mul_eq_zero] at hortho
    exact hortho.resolve_left hα.ne'
  exact C.axes.mem_transverse.mpr ⟨hs0, hl0⟩

/-- Pure transverse limit directions approached from within the cut. -/
def pureLimitDirections (A : Set E) : Set C.axes.transverse :=
  {v | ∃ x : ℕ → E, (∀ n, x n ∈ A ∧ x n ≠ C.left) ∧
      Tendsto x atTop (𝓝 C.left) ∧ Tendsto (fun n => unitDisplacement C.left (x n)) atTop (𝓝 v.1)}

/-- Unit directions of nonzero transverse projections of points of a set. -/
def projectedDirections (A : Set E) : Set C.axes.transverse :=
  {w | ∃ y ∈ A, (C.coord y).w ≠ 0 ∧
    w = (‖(C.coord y).w‖⁻¹ : ℝ) • (C.coord y).w}

/-- Unit transverse directions of all unit neighbors except the planar neighbors. -/
def projectedNeighborDirections (A : Set E) : Set C.axes.transverse :=
  C.projectedDirections (UnitNeighbors A C.left)

theorem norm_projectedDirection {A : Set E} {w : C.axes.transverse}
    (hw : w ∈ C.projectedDirections A) : ‖w‖ = 1 := by
  obtain ⟨y, _, hy, rfl⟩ := hw
  exact norm_smul_inv_norm hy

theorem pureLimit_mixed_nonneg {A : Set E} (hA : IsCompact A) (hd : diam A ≤ 1) :
    ∀ u ∈ C.pureLimitDirections A, ∀ v ∈ C.projectedNeighborDirections A, 0 ≤ ⟪u, v⟫ := by
  rintro u ⟨x, hx, _, hlim⟩ v ⟨y, hy, _, rfl⟩
  have hl : Tendsto (fun n => ⟪unitDisplacement C.left (x n), y - C.left⟫) atTop
      (𝓝 ⟪(u : E), y - C.left⟫) := hlim.inner tendsto_const_nhds
  have h₀ : 0 ≤ ⟪(u : E), y - C.left⟫ := ge_of_tendsto hl (Eventually.of_forall (fun n => by
    have hp := unitDisplacement_inner_lower (hx n).2 hy.2
      ((dist_le_diam_of_mem hA.isBounded (hx n).1 hy.1).trans hd)
    linarith only [hp, norm_nonneg (x n - C.left)]))
  rw [C.inner_transverse_delta u y] at h₀
  rw [real_inner_smul_right]
  exact mul_nonneg (by positivity) h₀

end Chord

end BorsukFormal
