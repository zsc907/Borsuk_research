module

public import BorsukFormal.Cospherical.EquilateralPathModel
import Mathlib.Tactic

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral.PathModel

open Set Metric Filter Relation
open scoped Topology

noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] (P : PathModel X)

def vertical (upper : Bool) (x : X) := if upper then P.wy x else -P.wy x

private theorem vertical_abs (upper : Bool) (x : X) : |P.vertical upper x| ≤ 1 := by
  cases upper <;> simpa [vertical] using (P.y_p x).trans (P.bounded x P.p)

private theorem vertical_mul (upper : Bool) (x y : X) :
    P.vertical upper x * P.vertical upper y = P.wy x*P.wy y := by
  cases upper <;> simp [vertical]

def Kind (upper : Bool) (η : ℝ) (e : P.EdgeType) : Prop :=
  if upper then P.model.up η e else P.model.down η e

def acceptable (upper : Bool) (η ε : ℝ) : Set P.EdgeType :=
  {e | P.Kind upper η e ∧ P.goodSigns e ∧ P.model.residual e < ε}

private def HasEnd (x : X) (e : P.EdgeType) : Prop := x = e.1.1 ∨ x = e.2.1

private theorem share_of_common {e f : P.EdgeType} {x : X}
    (he : P.HasEnd x e) (hf : P.HasEnd x f) : LocalModel.share e f := by
  have hdisj {x : X} (hl : x ∈ P.L) (hr : x ∈ P.R) : False :=
    Set.disjoint_left.mp P.sides_disjoint hl hr
  rcases he with he | he <;> rcases hf with hf | hf
  · exact Or.inl (Subtype.ext (he.symm.trans hf))
  · exact False.elim (hdisj (he ▸ e.1.2) (hf ▸ f.2.2))
  · exact False.elim (hdisj (hf ▸ f.1.2) (he ▸ e.2.2))
  · exact Or.inr (Subtype.ext (he.symm.trans hf))

private theorem mk_acceptable {upper : Bool} {η ε : ℝ} (hη : 0 < η)
    {x y : X} (hx : x ∈ P.L) (hy : y ∈ P.R)
    (hc₀ : provisional η (P.wx x) (P.vertical upper x) = 0)
    (hc₁ : provisional η (P.wx y) (P.vertical upper y) = 1)
    (he : nearEdge ε x y) :
    (⟨x,hx⟩,⟨y,hy⟩) ∈ P.acceptable upper η ε := by
  let e : P.EdgeType := (⟨x,hx⟩,⟨y,hy⟩)
  obtain ⟨s, hs, _, hxa, hxd⟩ := P.left_scale e.1
  obtain ⟨t, ht, _, hya, hyd⟩ := P.right_scale e.2
  change (P.model.lv e.1).d = s*P.wy x at hxd
  change (P.model.rv e.2).d = -t*P.wy y at hyd
  obtain ⟨ha, hd⟩ := provisional_zero hc₀
  obtain ⟨hb, hf⟩ := provisional_one hc₁
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have hz₁ : η ≤ s*P.vertical upper x := by
    nlinarith only [hη, hd, hs, mul_nonneg (sub_nonneg.mpr hs) (hη.le.trans hd)]
  have hz₂ : η ≤ t*P.vertical upper y := by
    nlinarith only [hη, hf, ht, mul_nonneg (sub_nonneg.mpr ht) (hη.le.trans hf)]
  have hsign : P.Kind upper η e := by
    cases upper
    · unfold Kind LocalModel.down
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hxd, hyd]
      simp only [vertical, Bool.false_eq_true, ite_false, mul_neg] at hz₁ hz₂
      constructor <;> nlinarith only [hz₁, hz₂]
    · unfold Kind LocalModel.up
      simp only [↓reduceIte]
      rw [hxd, hyd]
      simp only [vertical, ite_true] at hz₁ hz₂
      constructor <;> nlinarith only [hz₁, hz₂]
  refine ⟨hsign, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hxa]
    exact mul_nonneg hs₀ ha
  · rw [hya]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht₀) hb.le
  · cases upper
    · change (P.model.lv e.1).d ≤ -η ∧ η ≤ (P.model.rv e.2).d at hsign
      exact mul_nonpos_of_nonpos_of_nonneg (hsign.1.trans (neg_nonpos.mpr hη.le))
        (hη.le.trans hsign.2)
    · change η ≤ (P.model.lv e.1).d ∧ (P.model.rv e.2).d ≤ -η at hsign
      exact mul_nonpos_of_nonneg_of_nonpos (hη.le.trans hsign.1)
        (hsign.2.trans (neg_nonpos.mpr hη.le))
  · rw [P.residual_eq e]
    exact he

/-- For either vertical half-plane, failure of the recoloring constructs an
alternating edge sequence starting near the chord endpoints and escaping a
prescribed outer layer. -/
theorem exists_edge_run {τ a b c η ε : ℝ} (hτ : 0 < τ) (hτa : τ < a)
    (hab : a < b) (hbc : b < c) (hc : c < localRadius) (hη : 0 < η)
    (hF : ∀ x y : X, dist x P.p ≤ τ → dist y P.p ≤ τ → ¬ nearEdge ε x y)
    (hG : ∀ x y : X, dist x P.q ≤ τ → dist y P.q ≤ τ → ¬ nearEdge ε x y)
    (hNearτ : ∀ x y : X,
      (dist x P.p ≤ τ → nearEdge ε x y → dist y P.q < a) ∧
      (dist x P.q ≤ τ → nearEdge ε x y → dist y P.p < a))
    (hNeara : ∀ x y : X,
      (dist x P.p ≤ a → nearEdge ε x y → dist y P.q < b) ∧
      (dist x P.q ≤ a → nearEdge ε x y → dist y P.p < b))
    (hNearc : ∀ x y : X,
      (dist x P.p ≤ c → nearEdge ε x y → dist y P.q < localRadius) ∧
      (dist x P.q ≤ c → nearEdge ε x y → dist y P.p < localRadius))
    (hDot : ∀ x y : X, τ ≤ dist x P.p → τ ≤ dist x P.q →
      τ ≤ dist y P.p → τ ≤ dist y P.q → nearEdge ε x y →
      P.wx x*P.wx y+P.wy x*P.wy y < -η)
    (hBad : ¬ ∃ c : X → Fin 4, ∀ x y, nearEdge ε x y → c x ≠ c y) (upper : Bool) :
    ∃ run : ℕ → P.EdgeType, ∃ n, (∀ i, run i ∈ P.acceptable upper η ε) ∧
      (∀ i, LocalModel.share (run i) (run (i+1))) ∧
      P.size (run 0) ≤ b ∧ c ≤ P.size (run n) := by
  let F := closedBall P.p τ
  let G := closedBall P.q τ
  let color (x : X) := provisional η (P.wx x) (P.vertical upper x)
  let A := recolorLeft color F G P.L
  let B := recolorRight color F G P.R
  let start := (A ∩ closedBall P.p a) ∪ (B ∩ closedBall P.q a)
  let inside := ball P.p c ∪ ball P.q c
  have hτc : τ < localRadius := hτa.trans (hab.trans (hbc.trans hc))
  have haL : a < localRadius := hab.trans (hbc.trans hc)
  have hFL : F ⊆ P.L := closedBall_subset_closedBall hτc.le
  have hGR : G ⊆ P.R := closedBall_subset_closedBall hτc.le
  have hStart : start ⊆ A ∪ B := by
    rintro x (hx | hx)
    exacts [Or.inl hx.1, Or.inr hx.1]
  have hStartIn : start ⊆ inside := by
    rintro x (hx | hx)
    · exact Or.inl ((mem_closedBall.mp hx.2).trans_lt (hab.trans hbc))
    · exact Or.inr ((mem_closedBall.mp hx.2).trans_lt (hab.trans hbc))
  have hLNear : ∀ x ∈ P.L ∩ inside, ∀ y, nearEdge ε x y → y ∈ P.R := by
    rintro x ⟨hxL, hxP | hxQ⟩ y he
    · exact ((hNearc x y).1 hxP.le he).le
    · exact False.elim ((Set.disjoint_left.mp P.sides_disjoint) hxL
        (show x ∈ P.R from (mem_ball.mp hxQ).le.trans hc.le))
  have hRNear : ∀ x ∈ P.R ∩ inside, ∀ y, nearEdge ε x y → y ∈ P.L := by
    rintro x ⟨hxR, hxP | hxQ⟩ y he
    · exact False.elim ((Set.disjoint_left.mp P.sides_disjoint)
        (show x ∈ P.L from (mem_ball.mp hxP).le.trans hc.le) hxR)
    · exact ((hNearc x y).2 hxQ.le he).le
  have hFB : ∀ x ∈ F, ∀ y, y ∉ F → y ∉ G → nearEdge ε x y → color y = 1 → y ∈ start := by
    intro x hx y hyF hyG he hyc
    have hyl := (hNearτ x y).1 hx he
    exact Or.inr ⟨⟨hyl.le.trans haL.le, hyF, hyG, hyc⟩, hyl.le⟩
  have hGB : ∀ x ∈ G, ∀ y, y ∉ F → y ∉ G → nearEdge ε x y → color y = 0 → y ∈ start := by
    intro x hx y hyF hyG he hyc
    have hyl := (hNearτ x y).2 hx he
    exact Or.inl ⟨⟨hyl.le.trans haL.le, hyF, hyG, hyc⟩, hyl.le⟩
  have hcol : ∀ x y, x ∉ F → x ∉ G → y ∉ F → y ∉ G → nearEdge ε x y → color x ≠ color y := by
    intro x y hxF hxG hyF hyG he hh
    have hlt := hDot x y (le_of_not_ge hxF) (le_of_not_ge hxG) (le_of_not_ge hyF)
      (le_of_not_ge hyG) he
    have hle := provisional_dot_lower hη.le (P.vertical_abs upper x) (P.vertical_abs upper y) hh
    rw [P.vertical_mul, neg_mul, one_mul] at hle
    exact hlt.not_ge hle
  obtain ⟨x, hx, y, hy, hpath⟩ := exists_recolor_path (nearEdge_symm ε) P.sides_disjoint hFL hGR
    (fun x hx y hy => hF x y hx hy) (fun x hx y hy => hG x y hx hy)
    hcol hStart hStartIn hFB hGB hLNear hRNear hBad
  let α := P.acceptable upper η ε
  let step (a b : α) := LocalModel.share a.1 b.1
  have edges {z w} (he : nearEdge ε z w)
      (ht : (z ∈ A ∧ w ∈ B) ∨ (z ∈ B ∧ w ∈ A)) :
      ∃ e : α, P.HasEnd z e.1 ∧ P.HasEnd w e.1 := by
    rcases ht with ⟨hz, hw⟩ | ⟨hz, hw⟩
    · exact ⟨⟨_, P.mk_acceptable hη hz.1 hw.1 hz.2.2.2 hw.2.2.2 he⟩, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨⟨_, P.mk_acceptable hη hw.1 hz.1 hw.2.2.2 hz.2.2.2 ((nearEdge_symm ε) he)⟩,
        Or.inr rfl, Or.inl rfl⟩
  have lift {z : X} (h : ReflTransGen
      (fun a b => nearEdge ε a b ∧ a ∈ inside ∧ ((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A))) x z) :
      z = x ∨ ∃ e f : α, P.HasEnd x e.1 ∧ P.HasEnd z f.1 ∧ ReflTransGen step e f := by
    induction h with
    | refl => exact Or.inl rfl
    | @tail z w _ hzw ih =>
      obtain ⟨g, hg₁, hg₂⟩ := edges hzw.1 hzw.2.2
      rcases ih with he | ⟨e,f,he,hf,hef⟩
      · exact Or.inr ⟨g,g,he ▸ hg₁,hg₂,.refl⟩
      · exact Or.inr ⟨e,g,he,hg₂,hef.tail (P.share_of_common hf hg₁)⟩
  obtain ⟨e, f, he, hf, hEF⟩ := (lift hpath).resolve_left (fun h => hy (h.symm ▸ hStartIn hx))
  obtain ⟨run, n, h₀, hN, hs⟩ := ReflTransGen.exists_sequence hEF
  refine ⟨fun n => (run n).1, n, fun n => (run n).2, ?_, ?_, ?_⟩
  · intro i
    exact (hs i).elim id (fun h => Or.inl (congrArg (fun a : α => a.1.1) h))
  · change P.size (run 0).1 ≤ b
    rw [h₀]
    have hE : nearEdge ε (e.1.1 : X) e.1.2 := by
      have he := e.2.2.2
      rw [P.residual_eq] at he
      exact he
    have hdisj {x : X} (hl : x ∈ P.L) (hr : x ∈ P.R) : False :=
      Set.disjoint_left.mp P.sides_disjoint hl hr
    unfold size
    rcases hx with hx | hx <;> rcases he with hxp | hxq
    · have hP : dist (e.1.1 : X) P.p ≤ a := by rw [← hxp]; exact hx.2
      exact max_le (hP.trans hab.le) ((hNeara _ _).1 hP hE).le
    · exact False.elim (hdisj hx.1.1 (hxq ▸ e.1.2.2))
    · exact False.elim (hdisj (hxp ▸ e.1.1.2) hx.1.1)
    · have hQ : dist (e.1.2 : X) P.q ≤ a := by rw [← hxq]; exact hx.2
      exact max_le ((hNeara _ _).2 hQ ((nearEdge_symm ε) hE)).le (hQ.trans hab.le)
  · change c ≤ P.size (run n).1
    rw [hN]
    rcases hf with h | h
    · exact le_max_of_le_left (by rw [← h]; exact le_of_not_gt (fun ht => hy (Or.inl ht)))
    · exact le_max_of_le_right (by rw [← h]; exact le_of_not_gt (fun ht => hy (Or.inr ht)))

end

end BorsukFormal.Cospherical.Equilateral.PathModel

namespace BorsukFormal.Cospherical.Equilateral.PathModel

open Set Metric Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] (P : PathModel X)

private theorem size_of_shared {e f : P.EdgeType} {ε a b : ℝ}
    (hab : a < b) (hs : LocalModel.share e f) (he : P.size e < a)
    (hf : P.model.residual f < ε)
    (hNear : ∀ x y : X, (dist x P.p ≤ a → nearEdge ε x y → dist y P.q < b) ∧
      (dist x P.q ≤ a → nearEdge ε x y → dist y P.p < b)) :
    P.size f ≤ b := by
  have hE : nearEdge ε (f.1 : X) f.2 := by rwa [P.residual_eq] at hf
  have h₁ := (lt_of_le_of_lt (le_max_left (dist (e.1 : X) P.p) (dist (e.2 : X) P.q)) he).le
  have h₂ := (lt_of_le_of_lt (le_max_right (dist (e.1 : X) P.p) (dist (e.2 : X) P.q)) he).le
  unfold size
  rcases hs with h | h
  · rw [h] at h₁
    exact max_le (h₁.trans hab.le) ((hNear _ _).1 h₁ hE).le
  · rw [h] at h₂
    exact max_le ((hNear _ _).2 h₂ ((nearEdge_symm ε) hE)).le (h₂.trans hab.le)

private theorem exists_middle {e : ℕ → P.EdgeType} {ε a b c : ℝ}
    (hab : a < b) (hac : a ≤ c) (h₀ : P.size (e 0) < a) {n : ℕ}
    (hN : c ≤ P.size (e n)) (hs : ∀ i, LocalModel.share (e i) (e (i+1)))
    (he : ∀ i, P.model.residual (e i) < ε)
    (hNear : ∀ x y : X, (dist x P.p ≤ a → nearEdge ε x y → dist y P.q < b) ∧
      (dist x P.q ≤ a → nearEdge ε x y → dist y P.p < b)) :
    ∃ i, a ≤ P.size (e i) ∧ P.size (e i) ≤ b := by
  classical
  let h : ∃ i, a ≤ P.size (e i) := ⟨n, hac.trans hN⟩
  have hh := Nat.find_spec h
  have hn : Nat.find h ≠ 0 := by
    intro hz
    rw [hz] at hh
    exact h₀.not_ge hh
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hk' : k < Nat.find h := by omega
  have hprev : P.size (e k) < a := lt_of_not_ge (Nat.find_min h hk')
  have hcur := P.size_of_shared hab (hs k) hprev (he (k+1)) hNear
  exact ⟨k+1, by rwa [hk] at hh, hcur⟩

include P in
/-- A compact metric model of two low-degree endpoints of an equilateral
triangle admits a four-color assignment with a uniform separation of edges. -/
theorem exists_proper_near_coloring :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : X → Fin 4, ∀ x y, nearEdge ε x y → c x ≠ c y := by
  classical
  by_contra! hBad
  have hL : 0 < localRadius := by norm_num [localRadius]
  obtain ⟨c, hc₀, hc, hNearc⟩ := P.eventually_near_both hL
  obtain ⟨γc, hγc, hLargec⟩ := P.eventually_large_horiz hc₀
  let b₁ := min c (γc/8)/2
  have hb₁₀ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₁ : b₁ < c := by
    have hh := min_le_left c (γc/8)
    dsimp [b₁]
    linarith only [hh, hc₀]
  have hsmall₁ : 4*b₁ < γc := by
    have hh := min_le_right c (γc/8)
    dsimp [b₁]
    linarith only [hh, hγc]
  obtain ⟨a₁, ha₁₀, ha₁, hNeara₁⟩ := P.eventually_near_both hb₁₀
  obtain ⟨γa, hγa, hLargea⟩ := P.eventually_large_horiz ha₁₀
  let b₂ := min a₁ (γa/8)/2
  have hb₂₀ : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₂ : b₂ < a₁ := by
    have hh := min_le_left a₁ (γa/8)
    dsimp [b₂]
    linarith only [hh, ha₁₀]
  have hsmall₂ : 4*b₂ < γa := by
    have hh := min_le_right a₁ (γa/8)
    dsimp [b₂]
    linarith only [hh, hγa]
  obtain ⟨a₂, ha₂₀, ha₂, hNeara₂⟩ := P.eventually_near_both hb₂₀
  obtain ⟨τ, hτ₀, hτ, hNearτ⟩ := P.eventually_near_both ha₂₀
  have hτ₄ : τ < 1/4 := hτ.trans (ha₂.trans (hb₂.trans (ha₁.trans (hb₁.trans
    (hc.trans (by norm_num [localRadius]))))))
  let D : Set X := {x | τ ≤ dist x P.p ∧ τ ≤ dist x P.q}
  have hD : IsClosed D := (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨η, hη, hDot⟩ := exists_transverse_margin hD P.bounded P.cwx P.cwy
    (fun x hx y hy hxy => P.dot_neg x y
      (fun he => hτ₀.not_ge (by simpa [he] using hx.1))
      (fun he => hτ₀.not_ge (by simpa [he] using hx.2))
      (fun he => hτ₀.not_ge (by simpa [he] using hy.1))
      (fun he => hτ₀.not_ge (by simpa [he] using hy.2)) hxy)
  obtain ⟨δ, hδ, hGrid⟩ := P.model.uniform_no_grid hη
  have hE : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < δ ∧
      (∀ x y : X, dist x P.p ≤ τ → dist y P.p ≤ τ → ¬ nearEdge ε x y) ∧
      (∀ x y : X, dist x P.q ≤ τ → dist y P.q ≤ τ → ¬ nearEdge ε x y) ∧
      (∀ x y : X, (dist x P.p ≤ τ → nearEdge ε x y → dist y P.q < a₂) ∧
        (dist x P.q ≤ τ → nearEdge ε x y → dist y P.p < a₂)) ∧
      (∀ x y : X, (dist x P.p ≤ a₂ → nearEdge ε x y → dist y P.q < b₂) ∧
        (dist x P.q ≤ a₂ → nearEdge ε x y → dist y P.p < b₂)) ∧
      (∀ x y : X, (dist x P.p ≤ a₁ → nearEdge ε x y → dist y P.q < b₁) ∧
        (dist x P.q ≤ a₁ → nearEdge ε x y → dist y P.p < b₁)) ∧
      (∀ x y : X, (dist x P.p ≤ c → nearEdge ε x y → dist y P.q < localRadius) ∧
        (dist x P.q ≤ c → nearEdge ε x y → dist y P.p < localRadius)) ∧
      (∀ x y : X, τ ≤ dist x P.p → τ ≤ dist x P.q →
        τ ≤ dist y P.p → τ ≤ dist y P.q → nearEdge ε x y →
        P.wx x*P.wx y+P.wy x*P.wy y < -η) ∧
      (∀ e : P.EdgeType, c ≤ P.size e → P.goodSigns e → P.model.residual e < ε →
        γc < (P.model.lv e.1).a ∧ γc < (P.model.rv e.2).a) ∧
      (∀ e : P.EdgeType, a₁ ≤ P.size e → P.goodSigns e → P.model.residual e < ε →
        γa < (P.model.lv e.1).a ∧ γa < (P.model.rv e.2).a) := by
    filter_upwards [self_mem_nhdsWithin, eventually_small δ hδ,
      near_internal_small (p := P.p) hτ₄, near_internal_small (p := P.q) hτ₄,
      hNearτ, hNeara₂, hNeara₁, hNearc, hDot, hLargec, hLargea]
      with ε hε hd hF hG hτ h₂ h₁ hc hD hQ hR
    exact ⟨hε, hd, hF, hG, hτ, h₂, h₁, hc,
      fun x y hx hqx hy hqy he => hD x ⟨hx,hqx⟩ y ⟨hy,hqy⟩ he, hQ, hR⟩
  obtain ⟨ε, hε, hδ', hF, hG, hτ', h₂, h₁, hc', hD', hγc', hγa'⟩ := hE.exists
  have hNo : ¬ ∃ c : X → Fin 4, ∀ x y, nearEdge ε x y → c x ≠ c y := by
    push_neg
    exact hBad ε hε
  obtain ⟨e, ne, he, hse, h₀e, hNe⟩ := P.exists_edge_run hτ₀ hτ ha₂
    (hb₂.trans (ha₁.trans hb₁)) hc hη hF hG hτ' h₂ hc' hD' hNo true
  obtain ⟨f, nf, hf, hsf, h₀f, hNf⟩ := P.exists_edge_run hτ₀ hτ ha₂
    (hb₂.trans (ha₁.trans hb₁)) hc hη hF hG hτ' h₂ hc' hD' hNo false
  obtain ⟨i, hei, hei'⟩ := P.exists_middle ha₁ (ha₁.trans hb₁).le (h₀e.trans_lt hb₂) hNe
    hse (fun n => (he n).2.2) h₁
  obtain ⟨j, hfj, hfj'⟩ := P.exists_middle ha₁ (ha₁.trans hb₁).le (h₀f.trans_lt hb₂) hNf
    hsf (fun n => (hf n).2.2) h₁
  have hge := hγa' (e i) hei (he i).2.1 (he i).2.2
  have hgf := hγa' (f j) hfj (hf j).2.1 (hf j).2.2
  have hlastE := hγc' (e ne) hNe (he ne).2.1 (he ne).2.2
  have hlastF := hγc' (f nf) hNf (hf nf).2.1 (hf nf).2.2
  have hSmall e {b γ} (hs : P.size e ≤ b) (hγ : 4*b < γ) :
      (P.model.lv e.1).a < γ ∧ (P.model.rv e.2).a < γ := by
    obtain ⟨hl, hr⟩ := P.small_horiz e
    exact ⟨(le_abs_self _).trans_lt (hl.trans_lt (by linarith only [hs, hγ])),
      (le_abs_self _).trans_lt (hr.trans_lt (by linarith only [hs, hγ]))⟩
  have hfrontE := hSmall (e 0) h₀e hsmall₂
  have hfrontF := hSmall (f 0) h₀f hsmall₂
  have hmidE := hSmall (e i) hei' hsmall₁
  have hmidF := hSmall (f j) hfj' hsmall₁
  have hU n : P.model.up η (e n) := (he n).1
  have hV n : P.model.down η (f n) := (hf n).1
  refine hGrid e f hU hV (fun n => (he n).2.2.trans hδ') (fun n => (hf n).2.2.trans hδ') hse hsf ?_ ?_
  · exact ⟨i, nf, 0,
      P.model.sign_neg_of_lt hη (hU i) (hV nf) (hmidE.1.trans hlastF.1) (hmidE.2.trans hlastF.2),
      P.model.sign_pos_of_lt hη (hU i) (hV 0) (hfrontF.1.trans hge.1) (hfrontF.2.trans hge.2)⟩
  · exact ⟨j, 0, ne,
      P.model.sign_neg_of_lt hη (hU 0) (hV j) (hfrontE.1.trans hgf.1) (hfrontE.2.trans hgf.2),
      P.model.sign_pos_of_lt hη (hU ne) (hV j) (hmidF.1.trans hlastE.1) (hmidF.2.trans hlastE.2)⟩

end

end BorsukFormal.Cospherical.Equilateral.PathModel




