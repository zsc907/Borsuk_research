module

public import BorsukFormal.Cospherical.EquilateralUniform
public import BorsukFormal.Cospherical.EquilateralRecolor
import Mathlib.Tactic

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral

open Filter Set Metric Relation
open scoped Topology

noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X]

def nearEdge (ε : ℝ) (x y : X) : Prop := 1-dist x y^2 < ε

theorem nearEdge_symm (ε : ℝ) : Symmetric (nearEdge (X := X) ε) := by
  intro x y h
  simpa only [nearEdge, dist_comm x y] using h

theorem eventually_small (a : ℝ) (ha : 0 < a) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < a :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)

theorem near_neighbors {p q : X} (hDist : ∀ x y : X, dist x y ≤ 1)
    (hOnly : ∀ y : X, dist p y = 1 → y = q) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x y : X, dist x p ≤ δ → nearEdge ε x y → dist y q < ρ := by
  let B : Set (X × X) := {u | ρ ≤ dist u.2 q}
  have hB : IsClosed B := isClosed_le continuous_const (continuous_snd.dist continuous_const)
  let g (u : X × X) := dist u.1 p + (1-dist u.1 u.2^2)
  have hg : Continuous g := (continuous_fst.dist continuous_const).add
    (continuous_const.sub ((continuous_fst.dist continuous_snd).pow 2))
  obtain ⟨a, ha, hb⟩ := exists_threshold hB.isCompact hg fun ⟨x,y⟩ hxy => by
    change ρ ≤ dist y q at hxy
    have hn : 0 ≤ 1-dist x y^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hDist x y)) (show 0 ≤ 1+dist x y by positivity)]
    change 0 < dist x p + (1-dist x y^2)
    by_contra! hh
    have hxp : x = p := dist_eq_zero.mp (by linarith only [hh, hn, dist_nonneg (x := x) (y := p)])
    have hdy : dist x y = 1 := by
      by_contra hd
      have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne (hDist x y) hd))
        (show 0 < 1+dist x y by positivity)
      nlinarith only [hh, dist_nonneg (x := x) (y := p), hp]
    subst x
    have hy := hOnly y hdy
    subst y
    rw [dist_self] at hxy
    exact hρ.not_ge hxy
  refine ⟨min ρ (a/2)/2, by positivity, ?_, ?_⟩
  · have hm : min ρ (a/2) ≤ ρ := min_le_left _ _
    linarith only [hm, hρ]
  · filter_upwards [eventually_small (a/2) (by positivity)] with ε hε x y hxp hxy
    by_contra! hn
    have hg := hb (x,y) hn
    change a ≤ dist x p + (1-dist x y^2) at hg
    have hm := min_le_right ρ (a/2)
    unfold nearEdge at hxy
    linarith only [hg, hm, hε, hxp, hxy, ha]

theorem near_internal_small {p : X} {ρ : ℝ} (hρ : ρ < 1/4) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x y : X, dist x p ≤ ρ → dist y p ≤ ρ → ¬ nearEdge ε x y := by
  filter_upwards [eventually_small (1/2) (by norm_num)] with ε hε x y hx hy
  intro he
  have hd : dist x y < 1/2 := by
    linarith only [dist_triangle x p y, hx, hy, hρ, dist_comm p y]
  have hm := mul_pos (sub_pos.mpr hd) (show 0 < 1/2 + dist x y by positivity)
  unfold nearEdge at he
  nlinarith only [hε, he, hm]

/-- Four provisional colors from a pair of real coordinates, with the upper
two regions ending at the strictly positive vertical level η. -/
def provisional (η x y : ℝ) : Fin 4 :=
  if 0 ≤ x then if η ≤ y then 0 else 2 else if η ≤ y then 1 else 3

theorem provisional_zero {η x y : ℝ} (h : provisional η x y = 0) : 0 ≤ x ∧ η ≤ y := by
  unfold provisional at h
  split at h <;> split at h <;> first | exact ⟨by assumption, by assumption⟩ | contradiction

theorem provisional_one {η x y : ℝ} (h : provisional η x y = 1) : x < 0 ∧ η ≤ y := by
  unfold provisional at h
  split at h <;> split at h <;> first | exact ⟨lt_of_not_ge (by assumption), by assumption⟩ | contradiction

private theorem prod_lower_of_vertical {η M a b : ℝ} (hη : 0 ≤ η)
    (ha : a ≤ η) (hb : b ≤ η) (hA : |a| ≤ M) (hB : |b| ≤ M) :
    -M*η ≤ a*b := by
  have hn : 0 ≤ M := (abs_nonneg _).trans hA
  rcases le_or_gt 0 a with h₀ | h₀ <;> rcases le_or_gt 0 b with h₁ | h₁
  · nlinarith only [mul_nonneg h₀ h₁, mul_nonneg hn hη]
  · have hp := (abs_le.mp hB).1
    nlinarith only [mul_nonneg h₀ (show 0 ≤ b+M by linarith only [hp]),
      mul_nonneg hn (sub_nonneg.mpr ha)]
  · have hp := (abs_le.mp hA).1
    nlinarith only [mul_nonneg h₁ (show 0 ≤ a+M by linarith only [hp]),
      mul_nonneg hn (sub_nonneg.mpr hb)]
  · nlinarith only [mul_nonneg_of_nonpos_of_nonpos h₀.le h₁.le, mul_nonneg hn hη]

theorem provisional_dot_lower {η M a b c d : ℝ} (hη : 0 ≤ η)
    (hb : |b| ≤ M) (hd : |d| ≤ M) (h : provisional η a b = provisional η c d) :
    -M*η ≤ a*c+b*d := by
  unfold provisional at h
  split at h <;> split at h <;> split at h <;> split at h <;> try contradiction
  all_goals
    rename_i ha hB hc hD
    have hn : 0 ≤ M := (abs_nonneg _).trans hb
    have hprod : 0 ≤ a*c := by
      first
      | exact mul_nonneg ha hc
      | exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) (le_of_not_ge hc)
    first
    | have hs := mul_nonneg (hη.trans hB) (hη.trans hD)
      nlinarith only [hprod, hs, mul_nonneg hn hη]
    | have hs := prod_lower_of_vertical hη (by linarith) (by linarith) hb hd
      linarith only [hprod, hs]

theorem exists_transverse_margin {B : Set X} (hB : IsClosed B) (hDist : ∀ x y : X, dist x y ≤ 1)
    {wx wy : X → ℝ} (hx : Continuous wx) (hy : Continuous wy)
    (hDot : ∀ x ∈ B, ∀ y ∈ B, dist x y = 1 → wx x*wx y+wy x*wy y < 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ x ∈ B, ∀ y ∈ B, nearEdge ε x y → wx x*wx y+wy x*wy y < -γ := by
  let g (p : X × X) := 1-dist p.1 p.2^2+max 0 (-(wx p.1*wx p.2+wy p.1*wy p.2))
  have hg : Continuous g := by
    unfold g
    fun_prop
  obtain ⟨e, he, hb⟩ := exists_threshold (hB.prod hB).isCompact hg fun ⟨x,y⟩ hxy => by
    have hn : 0 ≤ 1-dist x y^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hDist x y)) (show 0 ≤ 1+dist x y by positivity)]
    have hm := le_max_left 0 (-(wx x*wx y+wy x*wy y))
    change 0 < 1-dist x y^2+max 0 (-(wx x*wx y+wy x*wy y))
    by_contra! hh
    have hxy₁ : dist x y = 1 := by
      have h := mul_nonneg (sub_nonneg.mpr (hDist x y)) (show 0 ≤ 1+dist x y by positivity)
      by_contra hne
      have hlt := lt_of_le_of_ne (hDist x y) hne
      nlinarith only [hh, hm, mul_pos (sub_pos.mpr hlt) (show 0 < 1+dist x y by positivity)]
    exact (not_lt_of_ge (by linarith only [hh, hn, le_max_right 0 (-(wx x*wx y+wy x*wy y))]))
      (hDot x hxy.1 y hxy.2 hxy₁)
  refine ⟨e/2, by positivity, ?_⟩
  filter_upwards [eventually_small (e/2) (by positivity)] with ε hε x hBx y hBy hxy
  have hg := hb (x,y) ⟨hBx,hBy⟩
  change e ≤ 1-dist x y^2+max 0 (-(wx x*wx y+wy x*wy y)) at hg
  unfold nearEdge at hxy
  by_contra! h
  have hm : max 0 (-(wx x*wx y+wy x*wy y)) ≤ e/2 := max_le (by positivity) (by linarith)
  linarith only [hε, hxy, hg, hm]

end

end BorsukFormal.Cospherical.Equilateral


