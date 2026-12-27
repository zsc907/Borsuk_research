module

public import BorsukFormal.Cospherical.EquilateralNeighborhoods
import Mathlib.Tactic

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral

open Set Metric Filter Relation
open scoped Topology

noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X]

def localRadius : ℝ := 1/10000

structure PathModel (X : Type*) [MetricSpace X] where
  p : X
  q : X
  chord : dist p q = 1
  bounded : ∀ x y : X, dist x y ≤ 1
  pOnly : ∀ y : X, dist p y = 1 → y = q
  qOnly : ∀ y : X, dist q y = 1 → y = p
  wx : X → ℝ
  wy : X → ℝ
  cwx : Continuous wx
  cwy : Continuous wy
  dot_neg : ∀ x y, x ≠ p → x ≠ q → y ≠ p → y ≠ q → dist x y = 1 →
    wx x*wx y+wy x*wy y < 0
  model : LocalModel (closedBall p localRadius) (closedBall q localRadius)
  residual_eq : ∀ e, model.residual e = 1-dist (e.1 : X) e.2^2
  leftU_pos : ∀ x : closedBall p localRadius, (x : X) ≠ p → 0 < (model.lv x).u
  rightU_pos : ∀ x : closedBall q localRadius, (x : X) ≠ q → 0 < (model.rv x).u
  left_scale : ∀ x : closedBall p localRadius, ∃ s : ℝ, 1 ≤ s ∧ s ≤ 4 ∧
    (model.lv x).a = s*wx x ∧ (model.lv x).d = s*wy x
  right_scale : ∀ x : closedBall q localRadius, ∃ s : ℝ, 1 ≤ s ∧ s ≤ 4 ∧
    (model.rv x).a = -s*wx x ∧ (model.rv x).d = -s*wy x
  x_p : ∀ x, |wx x| ≤ dist x p
  x_q : ∀ x, |wx x| ≤ dist x q
  y_p : ∀ x, |wy x| ≤ dist x p

namespace PathModel

variable (P : PathModel X)

abbrev L := closedBall P.p localRadius
abbrev R := closedBall P.q localRadius
abbrev EdgeType := P.L × P.R

instance leftCompact : CompactSpace P.L := isCompact_iff_compactSpace.mp isClosed_closedBall.isCompact
instance rightCompact : CompactSpace P.R := isCompact_iff_compactSpace.mp isClosed_closedBall.isCompact

def size (e : P.EdgeType) : ℝ := max (dist e.1.1 P.p) (dist e.2.1 P.q)

private theorem size_cont : Continuous P.size :=
  (continuous_subtype_val.comp continuous_fst |>.dist continuous_const).max
    (continuous_subtype_val.comp continuous_snd |>.dist continuous_const)

def goodSigns (e : P.EdgeType) : Prop :=
  0 ≤ (P.model.lv e.1).a ∧ 0 ≤ (P.model.rv e.2).a ∧
    (P.model.lv e.1).d*(P.model.rv e.2).d ≤ 0

private theorem goodSigns_closed : IsClosed {e | P.goodSigns e} :=
  (isClosed_le continuous_const (P.model.ca.comp continuous_fst)).inter
    ((isClosed_le continuous_const (P.model.cb.comp continuous_snd)).inter
      (isClosed_le ((P.model.cd.comp continuous_fst).mul (P.model.cf.comp continuous_snd))
        continuous_const))

private theorem horiz_pos (e : P.EdgeType) {ρ : ℝ} (hρ : 0 < ρ) (he : ρ ≤ P.size e)
    (hs : P.goodSigns e) (hE : P.model.residual e = 0) :
    0 < (P.model.lv e.1).a ∧ 0 < (P.model.rv e.2).a := by
  have hdist : dist (e.1 : X) e.2 = 1 := by
    have hsq : (dist (e.1 : X) e.2)^2 = 1 := by linarith only [hE, P.residual_eq e]
    by_contra hd
    have hh := lt_of_le_of_ne (P.bounded e.1 e.2) hd
    nlinarith only [hsq, mul_pos (sub_pos.mpr hh) (show 0 < 1+dist (e.1 : X) e.2 by positivity)]
  have hl : (e.1 : X) ≠ P.p := by
    intro h
    have hq := P.pOnly e.2 (h ▸ hdist)
    unfold size at he
    rw [h, hq, dist_self, dist_self, max_self] at he
    exact hρ.not_ge he
  have hr : (e.2 : X) ≠ P.q := by
    intro h
    have hp := P.qOnly e.1 (by rw [dist_comm, ← h]; exact hdist)
    unfold size at he
    rw [h, hp, dist_self, dist_self, max_self] at he
    exact hρ.not_ge he
  have hU := P.leftU_pos e.1 hl
  have hV := P.rightU_pos e.2 hr
  have hg := (P.model.exactGap e).mp hE
  unfold gap at hg
  have hm : 0 < (P.model.lv e.1).a*(P.model.rv e.2).a := by
    linarith only [hg, hs.2.2, (P.model.lv e.1).g_nonneg, (P.model.rv e.2).g_nonneg, mul_pos hU hV]
  exact ⟨pos_of_mul_pos_left hm hs.2.1, pos_of_mul_pos_right hm hs.1⟩

theorem eventually_large_horiz {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ e : P.EdgeType,
      ρ ≤ P.size e → P.goodSigns e → P.model.residual e < ε →
      γ < (P.model.lv e.1).a ∧ γ < (P.model.rv e.2).a := by
  let B : Set P.EdgeType := {e | ρ ≤ P.size e} ∩ {e | P.goodSigns e}
  have hB : IsClosed B := (isClosed_le continuous_const P.size_cont).inter P.goodSigns_closed
  let g (e : P.EdgeType) := P.model.residual e+min (P.model.lv e.1).a (P.model.rv e.2).a
  have hg : Continuous g := P.model.cResidual.add
    ((P.model.ca.comp continuous_fst).min (P.model.cb.comp continuous_snd))
  obtain ⟨δ, hδ, hb⟩ := exists_threshold hB.isCompact hg fun e he => by
    have hs := he.2
    have hn := P.model.nonneg e
    have hmn := le_min hs.1 hs.2.1
    change 0 < P.model.residual e+min (P.model.lv e.1).a (P.model.rv e.2).a
    by_contra! hh
    have hz : P.model.residual e = 0 := by linarith
    have hpos := P.horiz_pos e hρ he.1 he.2 hz
    have hp := lt_min hpos.1 hpos.2
    linarith only [hh, hn, hp]
  refine ⟨δ/2, by positivity, ?_⟩
  filter_upwards [eventually_small (δ/2) (by positivity)] with ε hε e he hs hr
  have hh := hb e ⟨he, hs⟩
  change δ ≤ P.model.residual e+min (P.model.lv e.1).a (P.model.rv e.2).a at hh
  have hmin : δ/2 < min (P.model.lv e.1).a (P.model.rv e.2).a := by linarith only [hh, hε, hr]
  exact lt_min_iff.mp hmin

theorem small_horiz (e : P.EdgeType) :
    |(P.model.lv e.1).a| ≤ 4*P.size e ∧ |(P.model.rv e.2).a| ≤ 4*P.size e := by
  obtain ⟨s, hs, hs', hl, _⟩ := P.left_scale e.1
  obtain ⟨t, ht, ht', hr, _⟩ := P.right_scale e.2
  constructor
  · rw [hl, abs_mul, abs_of_nonneg (by linarith only [hs])]
    exact mul_le_mul hs' ((P.x_p e.1).trans (le_max_left _ _)) (abs_nonneg _) (by norm_num)
  · rw [hr, abs_mul, abs_neg, abs_of_nonneg (by linarith only [ht])]
    exact mul_le_mul ht' ((P.x_q e.2).trans (le_max_right _ _)) (abs_nonneg _) (by norm_num)

theorem eventually_near_both {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x y : X,
      (dist x P.p ≤ δ → nearEdge ε x y → dist y P.q < ρ) ∧
      (dist x P.q ≤ δ → nearEdge ε x y → dist y P.p < ρ) := by
  obtain ⟨a, ha, ha', hA⟩ := near_neighbors P.bounded P.pOnly hρ
  obtain ⟨b, hb, hb', hB⟩ := near_neighbors P.bounded P.qOnly hρ
  refine ⟨min a b, lt_min ha hb, (min_le_left a b).trans_lt ha', ?_⟩
  filter_upwards [hA, hB] with ε h₀ h₁ x y
  exact ⟨fun hx h => h₀ x y (hx.trans (min_le_left a b)) h,
    fun hx h => h₁ x y (hx.trans (min_le_right a b)) h⟩

theorem sides_disjoint : Disjoint P.L P.R := by
  apply Set.disjoint_left.mpr
  intro x hp hq
  have hp' : dist x P.p ≤ localRadius := hp
  have hq' : dist x P.q ≤ localRadius := hq
  have hh := dist_triangle P.p x P.q
  rw [P.chord, dist_comm P.p x] at hh
  norm_num [localRadius] at hp' hq'
  linarith only [hh, hp', hq']

end PathModel

end

end BorsukFormal.Cospherical.Equilateral
