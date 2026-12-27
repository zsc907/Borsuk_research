module

public import BorsukFormal.Cospherical.EquilateralModelAdapter
import Mathlib.Tactic

@[expose] public section

open Set Metric

namespace BorsukFormal.Cospherical

open Equilateral PolarPoint

noncomputable section

private theorem cover_of_near_coloring {E : Type*} [MetricSpace E] {Y : Set E}
    (hY : IsCompact Y) (hDiam : diam Y ≤ 1) {n : ℕ} {ε : ℝ} (he : 0 < ε)
    (c : Y → Fin n) (h : ∀ x y, nearEdge ε x y → c x ≠ c y) : CompactCover Y n 1 := by
  let fibers (i : Fin n) : Set E := {x | ∃ hx : x ∈ Y, c ⟨x,hx⟩ = i}
  let C (i : Fin n) := closure (fibers i)
  apply compactCover_of_closed_cover hY hDiam C (fun _ => isClosed_closure)
  · intro x hx
    exact mem_iUnion.mpr ⟨c ⟨x,hx⟩, subset_closure ⟨hx, rfl⟩⟩
  · intro i x hx y hy hxy
    let P : Set (E × E) := {p | dist p.1 p.2 ^ 2 ≤ 1-ε}
    have hP : IsClosed P := isClosed_le ((continuous_fst.dist continuous_snd).pow 2) continuous_const
    have hSub : fibers i ×ˢ fibers i ⊆ P := by
      rintro ⟨x,y⟩ ⟨⟨hx,hcx⟩,⟨hy,hcy⟩⟩
      change dist x y ^ 2 ≤ 1-ε
      by_contra! hb
      have hn : nearEdge ε (⟨x,hx⟩ : Y) ⟨y,hy⟩ := by
        change 1-dist x y ^ 2 < ε
        linarith only [hb]
      exact h ⟨x,hx⟩ ⟨y,hy⟩ hn (hcx.trans hcy.symm)
    have hh : (x,y) ∈ closure (fibers i ×ˢ fibers i) := by
      rw [closure_prod_eq]
      exact ⟨hx.2, hy.2⟩
    have hz := closure_minimal hSub hP hh
    change dist x y^2 ≤ 1-ε at hz
    rw [show dist x y = 1 from hxy, one_pow] at hz
    linarith only [hz, he]

/-- The compact equilateral layer, when two vertices of a unit triangle have
degree two in the diameter graph. -/
theorem compactCover_of_equilateral_low_degree {K : Set (Space 4)} {O p q r : Space 4} {R : ℝ}
    (hK : IsCompact K) (hd : diam K ≤ 1) (hs : K ⊆ sphere O R) (hR : R^2 = 1/3)
    (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K)
    (hpq : UnitEdge p q) (hpr : UnitEdge p r) (hqr : UnitEdge q r)
    (hpOnly : ∀ x ∈ K, UnitEdge p x → x = q ∨ x = r)
    (hqOnly : ∀ x ∈ K, UnitEdge q x → x = p ∨ x = r) :
    CompactCover K 5 1 := by
  classical
  obtain ⟨ρ, φ, C, hρ, hpφ, hqφ, hDist⟩ := exists_polar_coordinates hK.isBounded hd hs
    (by linarith only [hR]) (by linarith only [hR]) hp hq hpq
  have hρ' : ρ^2 = 1/3 := by linarith only [hρ, hR]
  have hφr : φ r ∈ φ '' K := mem_image_of_mem φ hr
  have hro : φ r = apex ρ := by
    apply eq_apex_of_edges C hρ' (x := ⟨φ r,hφr⟩)
    · change distSq (φ r) left = 1
      rw [← hpφ, hDist, dist_comm r p, show dist p r = 1 from hpr, one_pow]
    · change distSq (φ r) right = 1
      rw [← hqφ, hDist, dist_comm r q, show dist q r = 1 from hqr, one_pow]
  let Y := K \ ball r (1/4)
  have hY : IsCompact Y := hK.diff isOpen_ball
  have hYr : r ∉ Y := fun h => h.2 (mem_ball_self (by norm_num))
  have hpY : p ∈ Y := ⟨hp, by
    intro h
    have hh := mem_ball.mp h
    rw [show dist p r = 1 from hpr] at hh
    norm_num at hh⟩
  have hqY : q ∈ Y := ⟨hq, by
    intro h
    have hh := mem_ball.mp h
    rw [show dist q r = 1 from hqr] at hh
    norm_num at hh⟩
  let P : Y := ⟨p,hpY⟩
  let Q : Y := ⟨q,hqY⟩
  have pAdj (x : Y) (he : dist P x = 1) : x = Q := by
    rcases hpOnly x.1 x.2.1 he with h | h
    · exact Subtype.ext h
    · exact False.elim (hYr (h ▸ x.2))
  have qAdj (x : Y) (he : dist Q x = 1) : x = P := by
    rcases hqOnly x.1 x.2.1 he with h | h
    · exact Subtype.ext h
    · exact False.elim (hYr (h ▸ x.2))
  have hApex (x : Y) : φ x ≠ apex ρ := by
    intro h
    have he := hDist x r
    rw [h, hro, show distSq (apex ρ) (apex ρ) = 0 by simp [distSq, Plane.sq, Plane.dot]] at he
    have hm : dist (x : Space 4) r * dist (x : Space 4) r = 0 := by rw [← pow_two, ← he]
    have hz : (x : Space 4) = r := dist_eq_zero.mp ((mul_eq_zero.mp hm).elim id id)
    exact hYr (hz ▸ x.2)
  obtain ⟨M⟩ := exists_pathModelOfPolar C hρ' (hro ▸ hφr) (fun x : Y => φ x)
    (fun x y => hDist x y) (fun x => mem_image_of_mem φ x.2.1) P Q hpφ hqφ pAdj qAdj hApex
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  obtain ⟨ε, hε, c, hc⟩ := M.exists_proper_near_coloring
  have hDiamY : diam Y ≤ 1 := (diam_mono sdiff_subset hK.isBounded).trans hd
  obtain ⟨blocks, hBlocks, hCover⟩ := cover_of_near_coloring hY hDiamY hε c hc
  let cap := K ∩ closedBall r (1/4)
  have capCompact : IsCompact cap := hK.inter_right isClosed_closedBall
  have capNo : ∀ x ∈ cap, ∀ y ∈ cap, ¬ UnitEdge x y := by
    intro x hx y hy he
    have hh := dist_triangle x r y
    rw [show dist x y = 1 from he, dist_comm r y] at hh
    linarith only [hh, mem_closedBall.mp hx.2, mem_closedBall.mp hy.2]
  have capDiam : diam cap < 1 :=
    compact_diam_lt_one capCompact inter_subset_left hK.isBounded hd capNo
  refine ⟨Fin.cons cap blocks, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using And.intro capCompact capDiam
    · simpa only [Fin.cons_succ] using hBlocks j
  · ext x
    constructor
    · intro hx
      rcases mem_iUnion.mp hx with ⟨i, hi⟩
      refine Fin.cases ?_ (fun j => ?_) i hi
      · exact fun h => (show x ∈ cap from h).1
      · intro h
        have hh : x ∈ Y := hCover ▸ mem_iUnion.mpr ⟨j, show x ∈ blocks j from h⟩
        exact hh.1
    · intro hx
      by_cases hxy : x ∈ Y
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover ▸ hxy)
        exact mem_iUnion.mpr ⟨i.succ, by simpa only [Fin.cons_succ] using hi⟩
      · have hcap : x ∈ cap := ⟨hx, ball_subset_closedBall (by
          by_contra hn
          exact hxy ⟨hx, hn⟩)⟩
        exact mem_iUnion.mpr ⟨0, by simpa only [Fin.cons_zero] using hcap⟩

end

end BorsukFormal.Cospherical



