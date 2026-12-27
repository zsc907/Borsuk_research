module

public import BorsukFormal.Cospherical.ProjectionPolytope
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.ProjectionCertificate

noncomputable section

def octaRadius : ℝ := Real.sqrt 3 / 2
def octaSize (x : Space 3) : ℝ := |x 0| + |x 1| + |x 2|

theorem inner_realNormal_coords (a : Normal) (x : Space 3) :
    ⟪realNormal a, x⟫ = (a.1 : ℝ)*x 0 + (a.2.1 : ℝ)*x 1 + (a.2.2 : ℝ)*x 2 := by
  rw [space_inner_eq_sum, Fin.sum_univ_three]
  rfl

theorem poly_append (rows more : List Row) : poly (rows ++ more) = poly rows ∩ poly more := by
  ext x
  rw [mem_inter_iff, mem_poly_iff, mem_poly_iff, mem_poly_iff]
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩
  · intro ⟨h, h'⟩ a ha
    exact (List.mem_append.mp ha).elim (h a) (h' a)

private def sign (x : ℝ) : ℚ := if 0 ≤ x then 1 else -1

private theorem sign_mem (x : ℝ) : sign x ∈ ([-1, 1] : List ℚ) := by
  unfold sign
  split_ifs <;> simp

private theorem sign_mul (x : ℝ) : (sign x : ℝ) * x = |x| := by
  unfold sign
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

private theorem sign_bound (a : ℚ) (h : a ∈ ([-1, 1] : List ℚ)) (x : ℝ) :
    (a : ℝ)*x ≤ |x| := by
  simp at h
  rcases h with rfl | rfl
  · simpa using neg_le_abs x
  · simpa using le_abs_self x

theorem mem_octahedron {x : Space 3} : x ∈ poly octahedron ↔ octaSize x ≤ octaRadius := by
  rw [mem_poly_iff]
  constructor
  · intro h
    let a : Row := ⟨(sign (x 0), sign (x 1), sign (x 2)), (0, 1/2)⟩
    have ha : a ∈ octahedron := by
      apply List.mem_flatMap.mpr
      refine ⟨sign (x 0), sign_mem _, List.mem_flatMap.mpr ⟨sign (x 1), sign_mem _, ?_⟩⟩
      exact List.mem_map.mpr ⟨sign (x 2), sign_mem _, rfl⟩
    have h' := h a ha
    rw [inner_realNormal_coords] at h'
    change (sign (x 0) : ℝ)*x 0 + (sign (x 1) : ℝ)*x 1 + (sign (x 2) : ℝ)*x 2
      ≤ eval (0, 1/2) at h'
    rw [sign_mul, sign_mul, sign_mul] at h'
    simpa [eval, octaRadius, octaSize, div_eq_mul_inv, mul_comm] using h'
  · intro h row hr
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    rw [inner_realNormal_coords]
    have he : eval (0, 1/2) = octaRadius := by simp [eval, octaRadius]; ring
    change (a : ℝ)*x 0 + (b : ℝ)*x 1 + (c : ℝ)*x 2 ≤ eval (0, 1/2)
    rw [he]
    exact (add_le_add (add_le_add (sign_bound a ha _) (sign_bound b hb _))
      (sign_bound c hc _)).trans h

theorem mem_lowerFaces {x : Space 3} : x ∈ poly lowerFaces ↔
    -1/2 ≤ x 0 ∧ -1/2 ≤ x 1 ∧ -1/2 ≤ x 2 := by
  rw [mem_poly_iff]
  simp [lowerFaces, inner_realNormal_coords]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2]⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2]⟩

theorem mem_middle {x : Space 3} : x ∈ poly middle ↔
    (octaSize x ≤ octaRadius ∧ x ∈ poly lowerFaces) ∧
      x 0 ≤ 1/10 ∧ x 1 ≤ 1/10 ∧ x 2 ≤ 1/10 := by
  have h : x ∈ poly [⟨(1,0,0), rational (1/10)⟩, ⟨(0,1,0), rational (1/10)⟩,
      ⟨(0,0,1), rational (1/10)⟩] ↔ x 0 ≤ 1/10 ∧ x 1 ≤ 1/10 ∧ x 2 ≤ 1/10 := by
    rw [mem_poly_iff]
    simp [inner_realNormal_coords]
  unfold middle
  rw [poly_append, poly_append, mem_inter_iff, mem_inter_iff, mem_octahedron, h]

private theorem mem_wingBase {x : Space 3} :
    x ∈ poly wingBase ↔ 1/10 ≤ x 0 ∧ x 1 ≤ x 0 ∧ x 2 ≤ x 0 := by
  simp [mem_poly_iff, wingBase, inner_realNormal_coords]
  intro _ _
  constructor <;> intro h <;> linarith only [h]

theorem mem_wing {x : Space 3} : x ∈ poly wing ↔
    ((octaSize x ≤ octaRadius ∧ x ∈ poly lowerFaces) ∧
      1/10 ≤ x 0 ∧ x 1 ≤ x 0 ∧ x 2 ≤ x 0) ∧ x 1 + x 2 ≤ 1/4 := by
  have h : x ∈ poly [⟨(0,1,1), rational (1/4)⟩] ↔ x 1 + x 2 ≤ 1/4 := by
    rw [mem_poly_iff]
    simp [inner_realNormal_coords]
  unfold wing
  rw [poly_append, poly_append, poly_append, mem_inter_iff, mem_inter_iff,
    mem_inter_iff, mem_octahedron, mem_wingBase, h]

theorem mem_cap {x : Space 3} : x ∈ poly cap ↔
    (octaSize x ≤ octaRadius ∧ 1/10 ≤ x 0 ∧ x 1 ≤ x 0 ∧ x 2 ≤ x 0) ∧ 1/4 ≤ x 1 + x 2 := by
  have h : x ∈ poly [⟨(0,-1,-1), rational (-1/4)⟩] ↔ 1/4 ≤ x 1 + x 2 := by
    rw [mem_poly_iff]
    simp [inner_realNormal_coords]
    constructor <;> intro h <;> linarith only [h]
  unfold cap
  rw [poly_append, poly_append, mem_inter_iff, mem_inter_iff, mem_octahedron, mem_wingBase, h]

theorem sqrt_three_lt_two : Real.sqrt 3 < 2 :=
  (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

private theorem isCompact_of_octaSize_le {S : Set (Space 3)} (hs : IsClosed S)
    (hS : ∀ x ∈ S, octaSize x ≤ octaRadius) : IsCompact S := by
  refine (isCompact_closedBall (0 : Space 3) 2).of_isClosed_subset hs fun x hx => ?_
  have h := hS x hx
  have hL : octaRadius ≤ 1 := by unfold octaRadius; linarith only [sqrt_three_lt_two]
  have h' := h.trans hL
  unfold octaSize at h'
  have h0 : |x 0| ≤ 1 := by linarith only [h', abs_nonneg (x 1), abs_nonneg (x 2)]
  have h1 : |x 1| ≤ 1 := by linarith only [h', abs_nonneg (x 0), abs_nonneg (x 2)]
  have h2 : |x 2| ≤ 1 := by linarith only [h', abs_nonneg (x 0), abs_nonneg (x 1)]
  rw [mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hsq (z : ℝ) (hz : |z| ≤ 1) : z^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  nlinarith only [hsq _ h0, hsq _ h1, hsq _ h2]

theorem compact_middle : IsCompact (poly middle) :=
  isCompact_of_octaSize_le (isClosed_poly _) fun _ hx => (mem_middle.mp hx).1.1

theorem compact_wing : IsCompact (poly wing) :=
  isCompact_of_octaSize_le (isClosed_poly _) fun _ hx => (mem_wing.mp hx).1.1.1

theorem compact_cap : IsCompact (poly cap) :=
  isCompact_of_octaSize_le (isClosed_poly _) fun _ hx => (mem_cap.mp hx).1.1

theorem convex_poly (rows : List Row) : Convex ℝ (poly rows) := by
  intro x hx y hy a b ha hb hab
  apply mem_poly_iff.mpr
  intro row hr
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    _ ≤ a*eval row.bound + b*eval row.bound := add_le_add
      (mul_le_mul_of_nonneg_left (mem_poly_iff.mp hx _ hr) ha)
      (mul_le_mul_of_nonneg_left (mem_poly_iff.mp hy _ hr) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem poly_subset_ball_of_vertices {rows : List Row} (hc : IsCompact (poly rows))
    (hs : soundSystems rows = true) {c : Space 3} {ρ : ℝ}
    (hv : ∀ p ∈ vertices rows, realPoint p ∈ closedBall c ρ) :
    poly rows ⊆ closedBall c ρ := by
  rw [← closure_convexHull_extremePoints hc (convex_poly rows)]
  refine closure_minimal (convexHull_min ?_ (convex_closedBall c ρ)) isClosed_closedBall
  intro x hx
  obtain ⟨p, hp, rfl⟩ := vertex_represented hs hx
  exact hv p hp

private theorem of_distSq_le {x y : Space 3} {b : ℝ} (hb : 0 ≤ b)
    (h : dist x y ^ 2 ≤ b) : dist x y ≤ Real.sqrt b := by
  apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  simpa only [Real.sq_sqrt hb] using h

theorem poly_pair_dist_le {rows : List Row} {b : Q3} (hc : IsCompact (poly rows))
    (hs : soundSystems rows = true) (hb : 0 ≤ eval b) (hq : checkPairBound rows b = true)
    {x y : Space 3} (hx : x ∈ poly rows) (hy : y ∈ poly rows) :
    dist x y ≤ Real.sqrt (eval b) := by
  have pairVertices (p q : Point) (hp : p ∈ vertices rows) (hq' : q ∈ vertices rows) :
      dist (realPoint p) (realPoint q) ≤ Real.sqrt (eval b) := by
    refine of_distSq_le hb ?_
    rw [real_distSq]
    exact (le_iff _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp hq p hp) q hq')
  have hull_y (p : Point) (hp : p ∈ vertices rows) :
      dist y (realPoint p) ≤ Real.sqrt (eval b) := by
    exact poly_subset_ball_of_vertices hc hs (fun q hq' => pairVertices q p hq' hp) hy
  exact poly_subset_ball_of_vertices hc hs
    (fun p hp => by simpa only [mem_closedBall, dist_comm (realPoint p) y] using hull_y p hp) hx

theorem cap_subset_ball :
    poly cap ⊆ closedBall (realPoint centre) (Real.sqrt (eval capBound)) := by
  apply poly_subset_ball_of_vertices compact_cap cap_systems
  intro p hp
  have hb : 0 ≤ eval capBound := by
    simp [eval, capBound]
    linarith only [sqrt_three_lt_two]
  apply of_distSq_le hb
  rw [real_distSq]
  exact (le_iff _ _).mp (List.all_eq_true.mp cap_bound p hp)

end

end BorsukFormal.Cospherical.ProjectionCertificate
