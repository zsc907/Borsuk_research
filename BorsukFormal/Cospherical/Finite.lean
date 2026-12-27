module

public import BorsukFormal.Cospherical.FiniteTriangle
public import BorsukFormal.Cospherical.SmallRadius
import BorsukFormal.ActiveChord

@[expose] public section

open Set Metric

namespace BorsukFormal.Cospherical

open PolarPoint

noncomputable section

private def planePair (x : Space 2) : Plane.V := (x 0, x 1)

private theorem sq_planePair (x : Space 2) : Plane.sq (planePair x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  unfold Plane.sq Plane.dot planePair
  ring

private theorem planePair_sub (x y : Space 2) : planePair (x-y) = planePair x - planePair y := rfl

/-- An isometric chord-coordinate representation taking the ordered endpoints to left and right. -/
theorem exists_polar_coordinates {K : Set (Space 4)} {o p q : Space 4} {R : ℝ}
    (hK : Bornology.IsBounded K) (hd : diam K ≤ 1) (hS : K ⊆ sphere o R)
    (hl : 3/10 ≤ R^2) (hu : R^2 < 1/2) (hp : p ∈ K) (hq : q ∈ K)
    (he : UnitEdge p q) :
    ∃ (r : ℝ) (φ : Space 4 → PolarPoint), PolarConfig r (φ '' K) ∧
      r^2 = 4*R^2-1 ∧ φ p = left ∧ φ q = right ∧ ∀ x y, distSq (φ x) (φ y) = dist x y ^ 2 := by
  have hor (x : Space 4) (hx : x ∈ K) : ‖x-o‖ = R :=
    (dist_eq_norm x o).symm.trans (mem_sphere.mp (hS hx))
  have hdist (x y : Space 4) : dist (x-o) (y-o) = dist x y := by
    simp only [dist_eq_norm]
    congr 1
    abel
  have he' : UnitEdge (p-o) (q-o) := by rwa [UnitEdge, hdist]
  obtain ⟨C, hpC, hqC⟩ := Chord.exists_of_unitEdge
    (by simp [Space] : 2 ≤ Module.finrank ℝ (Space 4)) he'
    (by rw [hor p hp, hor q hq])
  have hpNorm := C.normSq_left
  have hqNorm := C.normSq_right
  rw [hpC, hor p hp] at hpNorm
  rw [hqC, hor q hq] at hqNorm
  have hheight : C.h = 0 := by linarith only [hpNorm, hqNorm]
  have hrSq : R^2 = C.β^2 + 1/4 := by
    rw [hheight] at hpNorm
    linarith only [hpNorm]
  have hrPos : 0 < C.β := by
    by_contra! hn
    have hz := le_antisymm hn C.β_nonneg
    rw [hz] at hrSq
    nlinarith only [hrSq, hl]
  have hβ : 2*C.β < 1 := by
    by_contra! hn
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ 2*C.β+1 by linarith only [hrPos]), hrSq, hu]
  have hk : Module.finrank ℝ C.axes.transverse = 2 := by
    rw [C.axes.finrank_transverse]
    simp [Space]
  obtain ⟨f₂⟩ : Nonempty (C.axes.transverse ≃ₗᵢ[ℝ] Space 2) := by
    rw [← hk]
    exact ⟨(stdOrthonormalBasis ℝ C.axes.transverse).repr⟩
  let φ (x : Space 4) : PolarPoint :=
    let a := C.coord (x - o)
    ⟨a.z, a.xi, planePair (f₂ a.w)⟩
  have hnorm (x : Space 4) : normSq (φ x) = (C.coord (x-o)).normSq := by
    unfold φ normSq ChordPoint.normSq
    rw [sq_planePair, f₂.norm_map]
    ring
  have hφdist (x y : Space 4) : distSq (φ x) (φ y) = dist x y ^ 2 := by
    rw [← hdist x y, ← C.coord_distSq]
    unfold φ distSq ChordPoint.distSq
    rw [← planePair_sub, ← map_sub, sq_planePair, f₂.norm_map]
    ring
  have hpφ : φ p = left := by
    dsimp only [φ]
    rw [← hpC, C.coord_left]
    norm_num [left, ChordPoint.leftEndpoint, planePair]
  have hqφ : φ q = right := by
    dsimp only [φ]
    rw [← hqC, C.coord_right]
    simp [right, ChordPoint.rightEndpoint, planePair]
  refine ⟨2*C.β, φ, ⟨by positivity, hβ, hpφ ▸ mem_image_of_mem φ hp,
    hqφ ▸ mem_image_of_mem φ hq, ?_, ?_⟩, by nlinarith only [hrSq], hpφ, hqφ, hφdist⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hn := C.normSq_eq (x-o)
    rw [hor x hx, hheight] at hn
    unfold OnSphere
    rw [hnorm, show (φ x).h = (C.coord (x-o)).xi from rfl]
    nlinarith only [hrSq, hn]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hφdist]
    have hxy := (dist_le_diam_of_mem hK hx hy).trans hd
    exact (pow_le_pow_left₀ dist_nonneg hxy 2).trans_eq (by norm_num)

/-- Five strictly shorter blocks for a finite cospherical set in the middle radius range. -/
theorem compactCover_of_finite_middle_sphere {K : Set (Space 4)} {o : Space 4} {R : ℝ}
    (hK : K.Finite) (hd : diam K ≤ 1) (hs : K ⊆ sphere o R)
    (hl : 3/10 ≤ R^2) (hu : R^2 < 1/2) : CompactCover K 5 1 := by
  classical
  by_cases he : ∃ p ∈ K, ∃ q ∈ K, UnitEdge p q
  · obtain ⟨p, hp, q, hq, hpq⟩ := he
    obtain ⟨r, φ, config, _, _, _, hφdist⟩ :=
      exists_polar_coordinates hK.isCompact.isBounded hd hs hl hu hp hq hpq
    let _ : Fintype (φ '' K) := (hK.image φ).fintype
    have hc : ∃ c, ProperFive (pointEdge (X := φ '' K)) c := by
      by_cases hao : apex r ∈ φ '' K
      · exact config.finite_coloring_with_apex hao
      · exact config.finite_coloring_without_apex hao
    obtain ⟨color, hproper⟩ := hc
    let f (x : K) : Fin 5 := color ⟨φ x.1, mem_image_of_mem _ x.2⟩
    apply compactCover_of_finite_coloring hK hd f
    intro x y hxy
    apply hproper
    change distSq (φ x.1) (φ y.1) = 1
    rw [hφdist, show dist x.1 y.1 = 1 from hxy, one_pow]
  · exact compactCover_of_finite_coloring hK hd (fun _ => 0) fun x y h =>
      False.elim (he ⟨x.1, x.2, y.1, y.2, h⟩)

/-- Finite cospherical five-cover for the entire range below squared radius 1/2. -/
theorem compactCover_of_finite_sphere {K : Set (Space 4)} {o : Space 4} {R : ℝ}
    (hK : K.Finite) (hd : diam K ≤ 1) (hs : K ⊆ sphere o R)
    (hr : R^2 < 1/2) : CompactCover K 5 1 := by
  rcases lt_or_ge (R^2) (3/10) with hl | hl
  · exact compactCover_of_small_sphere hK.isCompact hs hl
  · exact compactCover_of_finite_middle_sphere hK hd hs hl hr

end

end BorsukFormal.Cospherical


