module

public import BorsukFormal.Cospherical.EquilateralCompare
public import BorsukFormal.Cospherical.EquilateralGrid
import Mathlib.Tactic

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral

open Set Metric

noncomputable section

/-- A closed bad-configuration set disjoint from the exact zero set also avoids
a sufficiently small neighborhood of the exact zero set. -/
theorem exists_threshold {X : Type*} [TopologicalSpace X] {B : Set X} (hB : IsCompact B)
    {g : X → ℝ} (hg : Continuous g) (hp : ∀ x ∈ B, 0 < g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ B, ε ≤ g x := by
  rcases B.eq_empty_or_nonempty with hempty | hne
  · exact ⟨1, zero_lt_one, by simp [hempty]⟩
  obtain ⟨x, hx, hxMin⟩ := hB.exists_isMinOn hne hg.continuousOn
  exact ⟨g x, hp x hx, fun _ hy => hxMin hy⟩

section

variable {L R : Type*} [TopologicalSpace L] [TopologicalSpace R]
  [CompactSpace L] [CompactSpace R] [T2Space L] [T2Space R]

/-- The local model supplies four continuous transverse coordinates and a continuous
nonnegative edge residual. -/
structure LocalModel (L R : Type*) [TopologicalSpace L] [TopologicalSpace R] where
  lv : L → Vertex
  rv : R → Vertex
  ca : Continuous (fun x => (lv x).a)
  cd : Continuous (fun x => (lv x).d)
  cb : Continuous (fun x => (rv x).a)
  cf : Continuous (fun x => (rv x).d)
  residual : L × R → ℝ
  cResidual : Continuous residual
  nonneg : ∀ e, 0 ≤ residual e
  exactGap : ∀ e, residual e = 0 ↔ gap (lv e.1) (rv e.2) = 0
  gap_nonneg : ∀ e : L × R, 0 ≤ gap (lv e.1) (rv e.2)

namespace LocalModel

variable (M : LocalModel L R)

def edge (e : L × R) : Vertex × Vertex := (M.lv e.1, M.rv e.2)

def sign (e f : L × R) : ℝ := numerator (M.edge e) (M.edge f)

def up (η : ℝ) (e : L × R) : Prop := η ≤ (M.lv e.1).d ∧ (M.rv e.2).d ≤ -η
def down (η : ℝ) (e : L × R) : Prop := (M.lv e.1).d ≤ -η ∧ η ≤ (M.rv e.2).d

theorem sign_cont : Continuous (fun p : (L × R) × (L × R) => M.sign p.1 p.2) := by
  unfold sign numerator edge
  exact (((M.ca.comp continuous_fst.fst).sub (M.ca.comp continuous_snd.fst)).mul
    ((M.cf.comp continuous_snd.snd).sub (M.cf.comp continuous_fst.snd))).add
    (((M.cb.comp continuous_fst.snd).sub (M.cb.comp continuous_snd.snd)).mul
      ((M.cd.comp continuous_fst.fst).sub (M.cd.comp continuous_snd.fst)))

theorem up_closed (η : ℝ) : IsClosed {e | M.up η e} :=
  (isClosed_le continuous_const (M.cd.comp continuous_fst)).inter
    (isClosed_le (M.cf.comp continuous_snd) continuous_const)

theorem down_closed (η : ℝ) : IsClosed {e | M.down η e} :=
  (isClosed_le (M.cd.comp continuous_fst) continuous_const).inter
    (isClosed_le continuous_const (M.cf.comp continuous_snd))

theorem above_of_up {η : ℝ} (hη : 0 < η) {e : L × R} (he : M.up η e) :
    Above (M.edge e) := ⟨hη.trans_le he.1, he.2.trans_lt (neg_neg_of_pos hη)⟩

theorem below_of_down {η : ℝ} (hη : 0 < η) {e : L × R} (he : M.down η e) :
    Below (M.edge e) := ⟨he.1.trans_lt (neg_neg_of_pos hη), hη.trans_le he.2⟩

private theorem sign_ne_of_true {η : ℝ} (hη : 0 < η) {e f : L × R}
    (hu : M.up η e) (hd : M.down η f) (he : M.residual e = 0) (hf : M.residual f = 0) :
    M.sign e f ≠ 0 := by
  let E := M.edge e
  let F := M.edge f
  have hE := M.above_of_up hη hu
  have hF := M.below_of_down hη hd
  have hgap := sign_ne_zero hE hF ((M.exactGap e).mp he) ((M.exactGap f).mp hf)
    (M.gap_nonneg (e.1,f.2)) (M.gap_nonneg (f.1,e.2))
  unfold sign
  rw [numerator_eq_mul hE hF]
  exact mul_ne_zero hgap (mul_ne_zero (sub_pos.mpr (hF.1.trans hE.1)).ne'
    (sub_pos.mpr (hE.2.trans hF.2)).ne')

theorem uniform_nonzero {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e f, M.up η e → M.down η f →
      M.residual e < ε → M.residual f < ε → M.sign e f ≠ 0 := by
  let B : Set ((L × R) × (L × R)) :=
    {p | M.up η p.1} ∩ {p | M.down η p.2} ∩ {p | M.sign p.1 p.2 = 0}
  have hB : IsClosed B :=
    (((M.up_closed η).preimage continuous_fst).inter
      ((M.down_closed η).preimage continuous_snd)).inter (isClosed_eq M.sign_cont continuous_const)
  let g (p : (L × R) × (L × R)) := M.residual p.1+M.residual p.2
  have hg : Continuous g := (M.cResidual.comp continuous_fst).add (M.cResidual.comp continuous_snd)
  obtain ⟨ε, hε, hbound⟩ := exists_threshold hB.isCompact hg fun ⟨e, f⟩ hBef => by
    have hn₁ := M.nonneg e
    have hn₂ := M.nonneg f
    by_contra! hb
    have he : M.residual e = 0 := by change M.residual e+M.residual f ≤ 0 at hb; linarith
    have hf : M.residual f = 0 := by linarith
    exact M.sign_ne_of_true hη hBef.1.1 hBef.1.2 he hf hBef.2
  refine ⟨ε/2, by positivity, ?_⟩
  intro e f he hf hne hnf hz
  have hh := hbound (e, f) ⟨⟨he, hf⟩, hz⟩
  change ε ≤ M.residual e+M.residual f at hh
  linarith only [hh, hne, hnf]

private theorem flip_of_nonpos_mul {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : s*t ≤ 0) : Flip s t := by
  rcases lt_or_gt_of_ne hs with hs | hs <;> rcases lt_or_gt_of_ne ht with ht | ht
  · exact False.elim ((mul_pos_of_neg_of_neg hs ht).not_ge h)
  · exact Or.inl ⟨hs, ht⟩
  · exact Or.inr ⟨ht, hs⟩
  · exact False.elim ((mul_pos hs ht).not_ge h)

private theorem flip_signValue {e f : L × R} {e' f' : L × R} {η : ℝ} (hη : 0 < η)
    (he : M.up η e) (he' : M.up η e')
    (hf : M.down η f) (hf' : M.down η f')
    (hp : Flip (M.sign e f) (M.sign e' f')) :
    Flip (signValue (M.edge e) (M.edge f)) (signValue (M.edge e') (M.edge f')) := by
  have hE := M.above_of_up hη he
  have hF := M.below_of_down hη hf
  have hE' := M.above_of_up hη he'
  have hF' := M.below_of_down hη hf'
  unfold sign at hp
  rw [numerator_eq_mul hE hF, numerator_eq_mul hE' hF'] at hp
  have h₁ := mul_pos (sub_pos.mpr (hF.1.trans hE.1)) (sub_pos.mpr (hE.2.trans hF.2))
  have h₂ := mul_pos (sub_pos.mpr (hF'.1.trans hE'.1)) (sub_pos.mpr (hE'.2.trans hF'.2))
  rcases hp with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨neg_of_mul_neg_left hl h₁.le, pos_of_mul_pos_left hr h₂.le⟩
  · exact Or.inr ⟨neg_of_mul_neg_left hl h₂.le, pos_of_mul_pos_left hr h₁.le⟩

def share (e e' : L × R) : Prop := e.1 = e'.1 ∨ e.2 = e'.2

private theorem share_closed : IsClosed {p : (L × R) × (L × R) | share p.1 p.2} :=
  (isClosed_eq continuous_fst.fst continuous_snd.fst).union
    (isClosed_eq continuous_fst.snd continuous_snd.snd)

theorem uniform_no_corner {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e e' f f',
      M.up η e → M.up η e' → M.down η f → M.down η f' →
      share e e' → share f f' →
      M.residual e < ε → M.residual e' < ε → M.residual f < ε → M.residual f' < ε →
      M.sign e f * M.sign e' f ≤ 0 → M.sign e f * M.sign e f' ≤ 0 → False := by
  let α := L × R
  let B : Set ((α × α) × (α × α)) :=
    {p | M.up η p.1.1 ∧ M.up η p.1.2 ∧ M.down η p.2.1 ∧ M.down η p.2.2} ∩
    {p | share p.1.1 p.1.2 ∧ share p.2.1 p.2.2} ∩
    {p | M.sign p.1.1 p.2.1*M.sign p.1.2 p.2.1 ≤ 0 ∧ M.sign p.1.1 p.2.1*M.sign p.1.1 p.2.2 ≤ 0}
  have hB : IsClosed B := by
    have h₁ := (M.up_closed η).preimage (continuous_fst.fst :
      Continuous (fun p : (α × α) × (α × α) => p.1.1))
    have h₂ := (M.up_closed η).preimage (continuous_fst.snd :
      Continuous (fun p : (α × α) × (α × α) => p.1.2))
    have h₃ := (M.down_closed η).preimage (continuous_snd.fst :
      Continuous (fun p : (α × α) × (α × α) => p.2.1))
    have h₄ := (M.down_closed η).preimage (continuous_snd.snd :
      Continuous (fun p : (α × α) × (α × α) => p.2.2))
    have h₅ := share_closed.preimage (continuous_fst : Continuous (fun p : (α × α) × (α × α) => p.1))
    have h₆ := share_closed.preimage (continuous_snd : Continuous (fun p : (α × α) × (α × α) => p.2))
    have h₇ := M.sign_cont.comp (continuous_fst.fst.prodMk continuous_snd.fst :
      Continuous (fun p : (α × α) × (α × α) => (p.1.1, p.2.1)))
    have h₈ := M.sign_cont.comp (continuous_fst.snd.prodMk continuous_snd.fst :
      Continuous (fun p : (α × α) × (α × α) => (p.1.2, p.2.1)))
    have h₉ := M.sign_cont.comp (continuous_fst.fst.prodMk continuous_snd.snd :
      Continuous (fun p : (α × α) × (α × α) => (p.1.1, p.2.2)))
    exact (((h₁.inter (h₂.inter (h₃.inter h₄))).inter (h₅.inter h₆))).inter
      ((isClosed_le (h₇.mul h₈) continuous_const).inter (isClosed_le (h₇.mul h₉) continuous_const))
  let g (p : (α × α) × (α × α)) :=
    M.residual p.1.1+M.residual p.1.2+M.residual p.2.1+M.residual p.2.2
  have hg : Continuous g := by
    unfold g
    exact (((M.cResidual.comp continuous_fst.fst).add
      (M.cResidual.comp continuous_fst.snd)).add (M.cResidual.comp continuous_snd.fst)).add
      (M.cResidual.comp continuous_snd.snd)
  obtain ⟨ε, hε, hbound⟩ := exists_threshold hB.isCompact hg fun ⟨⟨e,e'⟩,⟨f,f'⟩⟩ hb => by
    rcases hb with ⟨⟨⟨he, he', hf, hf'⟩, hse, hsf⟩, hm₁, hm₂⟩
    by_contra! h
    change M.residual e+M.residual e'+M.residual f+M.residual f' ≤ 0 at h
    have hn₁ := M.nonneg e
    have hn₂ := M.nonneg e'
    have hn₃ := M.nonneg f
    have hn₄ := M.nonneg f'
    have hE : M.residual e = 0 := by linarith
    have hE' : M.residual e' = 0 := by linarith
    have hF : M.residual f = 0 := by linarith
    have hF' : M.residual f' = 0 := by linarith
    have hs₁ := M.sign_ne_of_true hη he hf hE hF
    have hs₂ := M.sign_ne_of_true hη he' hf hE' hF
    have hs₃ := M.sign_ne_of_true hη he hf' hE hF'
    have hfl₁ := M.flip_signValue hη he he' hf hf (flip_of_nonpos_mul hs₁ hs₂ hm₁)
    have hfl₂ := M.flip_signValue hη he he hf hf' (flip_of_nonpos_mul hs₁ hs₃ hm₂)
    exact no_corner_flips (M.edge e) (M.edge e') (M.edge f) (M.edge f')
      (M.above_of_up hη he) (M.above_of_up hη he') (M.below_of_down hη hf) (M.below_of_down hη hf')
      ((M.exactGap e).mp hE) ((M.exactGap e').mp hE') ((M.exactGap f).mp hF) ((M.exactGap f').mp hF')
      (M.gap_nonneg (e.1,f.2)) (M.gap_nonneg (e'.1,f.2))
      (M.gap_nonneg (f.1,e.2)) (M.gap_nonneg (f.1,e'.2))
      (M.gap_nonneg (e.1,f'.2)) (M.gap_nonneg (f'.1,e.2))
      (hse.elim (fun h => Or.inl (congrArg M.lv h)) (fun h => Or.inr (congrArg M.rv h)))
      (hsf.elim (fun h => Or.inl (congrArg M.lv h)) (fun h => Or.inr (congrArg M.rv h))) hfl₁ hfl₂
  refine ⟨ε/4, by positivity, ?_⟩
  intro e e' f f' he he' hf hf' hse hsf hE hE' hF hF' hf₁ hf₂
  have h := hbound ((e,e'),(f,f')) ⟨⟨⟨he,he',hf,hf'⟩,hse,hsf⟩,hf₁,hf₂⟩
  change ε ≤ M.residual e+M.residual e'+M.residual f+M.residual f' at h
  linarith only [h, hE, hE', hF, hF']

end LocalModel

end

end

end BorsukFormal.Cospherical.Equilateral



namespace BorsukFormal.Cospherical.Equilateral.LocalModel

variable {L R : Type*} [TopologicalSpace L] [TopologicalSpace R]
  [CompactSpace L] [CompactSpace R] [T2Space L] [T2Space R]
  (M : LocalModel L R)

theorem share_symm {e f : L × R} (h : share e f) : share f e :=
  h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

theorem sign_pos_of_lt {e f : L × R} {η : ℝ} (hη : 0 < η)
    (he : M.up η e) (hf : M.down η f)
    (ha : (M.lv f.1).a < (M.lv e.1).a) (hb : (M.rv f.2).a < (M.rv e.2).a) :
    0 < M.sign e f := by
  have hE := M.above_of_up hη he
  have hF := M.below_of_down hη hf
  exact add_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr (hE.2.trans hF.2)))
    (mul_pos (sub_pos.mpr hb) (sub_pos.mpr (hF.1.trans hE.1)))

theorem sign_neg_of_lt {e f : L × R} {η : ℝ} (hη : 0 < η)
    (he : M.up η e) (hf : M.down η f)
    (ha : (M.lv e.1).a < (M.lv f.1).a) (hb : (M.rv e.2).a < (M.rv f.2).a) :
    M.sign e f < 0 := by
  have hE := M.above_of_up hη he
  have hF := M.below_of_down hη hf
  exact add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr (hE.2.trans hF.2)))
    (mul_neg_of_neg_of_pos (sub_neg.mpr hb) (sub_pos.mpr (hF.1.trans hE.1)))

/-- A single uniform residual bound rules out perpendicular sign changes,
independently of the lengths of the two alternating paths. -/
theorem uniform_no_grid {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (e f : ℕ → L × R),
      (∀ n, M.up η (e n)) → (∀ n, M.down η (f n)) →
      (∀ n, M.residual (e n) < ε) → (∀ n, M.residual (f n) < ε) →
      (∀ n, share (e n) (e (n+1))) → (∀ n, share (f n) (f (n+1))) →
      (∃ i j₀ j₁, M.sign (e i) (f j₀) < 0 ∧ 0 < M.sign (e i) (f j₁)) →
      (∃ j i₀ i₁, M.sign (e i₀) (f j) < 0 ∧ 0 < M.sign (e i₁) (f j)) → False := by
  classical
  obtain ⟨ε, hε, hn⟩ := M.uniform_no_corner hη
  refine ⟨ε, hε, ?_⟩
  intro e f he hf hE hF hse hsf hr hc
  let s i j := decide (0 < M.sign (e i) (f j))
  have hmul {i i' j j' : ℕ} (h : s i j ≠ s i' j') :
      M.sign (e i) (f j) * M.sign (e i') (f j') ≤ 0 := by
    by_cases h₀ : 0 < M.sign (e i) (f j) <;> by_cases h₁ : 0 < M.sign (e i') (f j')
    · exact False.elim (h (by simp [s, h₀, h₁]))
    · exact mul_nonpos_of_nonneg_of_nonpos h₀.le (le_of_not_gt h₁)
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h₀) h₁.le
    · exact False.elim (h (by simp [s, h₀, h₁]))
  have hr' : ∃ i j₀ j₁, s i j₀ ≠ s i j₁ := by
    rcases hr with ⟨i, j₀, j₁, hn₀, hp₁⟩
    exact ⟨i, j₀, j₁, by simp [s, hn₀.not_gt, hp₁]⟩
  have hc' : ∃ j i₀ i₁, s i₀ j ≠ s i₁ j := by
    rcases hc with ⟨j, i₀, i₁, hn₀, hp₁⟩
    exact ⟨j, i₀, i₁, by simp [s, hn₀.not_gt, hp₁]⟩
  rcases exists_square_with_two_changes s hr' hc' with ⟨i, j, hr'', hc''⟩
  rcases hr'' with hh | hh <;> rcases hc'' with hv | hv
  · exact hn _ _ _ _ (he i) (he (i+1)) (hf j) (hf (j+1)) (hse i) (hsf j)
      (hE i) (hE (i+1)) (hF j) (hF (j+1)) (hmul hv) (hmul hh)
  · exact hn _ _ _ _ (he i) (he (i+1)) (hf (j+1)) (hf j) (hse i) (share_symm (hsf j))
      (hE i) (hE (i+1)) (hF (j+1)) (hF j) (hmul hv) (hmul hh.symm)
  · exact hn _ _ _ _ (he (i+1)) (he i) (hf j) (hf (j+1)) (share_symm (hse i)) (hsf j)
      (hE (i+1)) (hE i) (hF j) (hF (j+1)) (hmul hv.symm) (hmul hh)
  · exact hn _ _ _ _ (he (i+1)) (he i) (hf (j+1)) (hf j)
      (share_symm (hse i)) (share_symm (hsf j))
      (hE (i+1)) (hE i) (hF (j+1)) (hF j) (hmul hv.symm) (hmul hh.symm)

end BorsukFormal.Cospherical.Equilateral.LocalModel
