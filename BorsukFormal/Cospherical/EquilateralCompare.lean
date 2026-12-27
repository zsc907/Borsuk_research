module

public import BorsukFormal.Cospherical.EquilateralAlgebra

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral

/-- Two successive edges have a shared endpoint. -/
def Shares (e e' : Vertex × Vertex) : Prop := e.1 = e'.1 ∨ e.2 = e'.2

def Above (e : Vertex × Vertex) : Prop := 0 < e.1.d ∧ e.2.d < 0
def Below (e : Vertex × Vertex) : Prop := e.1.d < 0 ∧ 0 < e.2.d

noncomputable def sigma (e f : Vertex × Vertex) : ℝ := (e.1.a-f.1.a)/(e.1.d-f.1.d)
noncomputable def tau (e f : Vertex × Vertex) : ℝ := (e.2.a-f.2.a)/(f.2.d-e.2.d)
noncomputable def signValue (e f : Vertex × Vertex) : ℝ := sigma e f + tau e f
noncomputable def numerator (e f : Vertex × Vertex) : ℝ :=
  (e.1.a-f.1.a)*(f.2.d-e.2.d)+(e.2.a-f.2.a)*(e.1.d-f.1.d)

theorem sign_ne_zero {e f : Vertex × Vertex} (he : Above e) (hf : Below f)
    (h : gap e.1 e.2 = 0) (h' : gap f.1 f.2 = 0)
    (hc : 0 ≤ gap e.1 f.2) (hc' : 0 ≤ gap f.1 e.2) :
    signValue e f ≠ 0 :=
  (ratio_bound_of_edges e.1 e.2 f.1 f.2 h h' hc hc'
    (sub_pos.mpr (hf.1.trans he.1)) (sub_neg.mpr (he.2.trans hf.2))).sum_ne_zero

theorem numerator_eq_mul {e f : Vertex × Vertex} (he : Above e) (hf : Below f) :
    numerator e f = signValue e f*((e.1.d-f.1.d)*(f.2.d-e.2.d)) := by
  have h₁ := sub_pos.mpr (hf.1.trans he.1)
  have h₂ := sub_pos.mpr (he.2.trans hf.2)
  unfold numerator signValue sigma tau
  field_simp [h₁.ne', h₂.ne']

private theorem ratio {e f : Vertex × Vertex} (he : Above e) (hf : Below f)
    (h : gap e.1 e.2 = 0) (h' : gap f.1 f.2 = 0)
    (hc : 0 ≤ gap e.1 f.2) (hc' : 0 ≤ gap f.1 e.2) :
    RatioBound (sigma e f) (tau e f) :=
  ratio_bound_of_edges e.1 e.2 f.1 f.2 h h' hc hc'
    (sub_pos.mpr (hf.1.trans he.1)) (sub_neg.mpr (he.2.trans hf.2))

def Flip (s t : ℝ) : Prop := (s < 0 ∧ 0 < t) ∨ (t < 0 ∧ 0 < s)

private theorem upper_change_left (e e' f : Vertex × Vertex)
    (he : Above e) (he' : Above e') (hf : Below f)
    (h : gap e.1 e.2 = 0) (h' : gap e'.1 e'.2 = 0) (h'' : gap f.1 f.2 = 0)
    (hc : 0 ≤ gap e.1 f.2) (hc' : 0 ≤ gap e'.1 f.2)
    (hc₀ : 0 ≤ gap f.1 e.2) (hs : e.2 = e'.2)
    (hfl : Flip (signValue e f) (signValue e' f)) :
    |tau e f| < 2/100000 ∧ 100 < |sigma e f| ∧ e.2.u < f.2.u := by
  have ht : tau e f = tau e' f := by unfold tau; rw [hs]
  have h₀ := ratio he hf h h'' hc hc₀
  have h₁ := ratio he' hf h' h'' hc' (by rwa [← hs])
  rw [← ht] at h₁
  unfold signValue at hfl
  rw [← ht] at hfl
  have hsmall := h₀.small_fixed_of_flip h₁ hfl
  have hlarge := h₀.large_moving_of_small_fixed hsmall
  have hlarge' := h₁.large_moving_of_small_fixed hsmall
  have hsign := h₀.moving_sign_of_small_fixed hsmall
  have hsign' := h₁.moving_sign_of_small_fixed hsmall
  have flat {a : Vertex × Vertex} (ha : Above a) (hb : 100 < |sigma a f|) :
      a.1.d-f.1.d < |a.1.a-f.1.a|/100 := by
    have hd := sub_pos.mpr (hf.1.trans ha.1)
    rw [sigma, abs_div, abs_of_pos hd, lt_div_iff₀ hd] at hb
    linarith only [hb]
  refine ⟨hsmall, hlarge, ?_⟩
  have ha := sub_pos.mpr (hf.1.trans he.1)
  have ha' := sub_pos.mpr (hf.1.trans he'.1)
  rcases hfl with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · have hlat := hsign.1.mpr hn
    have hlat' := hsign'.2.mpr hp
    rw [sigma, div_lt_iff₀ ha, zero_mul] at hlat
    rw [sigma, lt_div_iff₀ ha', zero_mul] at hlat'
    exact ordered_right_of_flat e.1 e'.1 e.2 f.1 f.2 h (by rwa [hs]) h'' hc hc' hc₀
      he.1 he'.1 hf.1 he.2 hf.2 (sub_neg.mp hlat) (sub_pos.mp hlat') (flat he hlarge)
      (flat he' hlarge')
  · have hlat := hsign.2.mpr hp
    have hlat' := hsign'.1.mpr hn
    rw [sigma, lt_div_iff₀ ha, zero_mul] at hlat
    rw [sigma, div_lt_iff₀ ha', zero_mul] at hlat'
    exact ordered_right_of_flat e'.1 e.1 e.2 f.1 f.2 (by rwa [hs]) h h'' hc' hc hc₀
      he'.1 he.1 hf.1 he.2 hf.2 (sub_neg.mp hlat') (sub_pos.mp hlat) (flat he' hlarge')
      (flat he hlarge)

private def reflect (x : Vertex) : Vertex :=
  { x with
    d := -x.d
    d_bound := by simpa using x.d_bound
    curve := by simpa using x.curve }

private def swap (e : Vertex × Vertex) : Vertex × Vertex := (reflect e.2, reflect e.1)

private theorem reflect_gap (x y : Vertex) : gap (reflect x) (reflect y) = gap x y := by
  simp [reflect, gap]

private theorem swap_gap (e : Vertex × Vertex) : gap (swap e).1 (swap e).2 = gap e.1 e.2 := by
  rw [swap, reflect_gap, gap_comm]

private theorem reflect_to_below (e : Vertex × Vertex) (h : Above e) :
    Below (reflect e.1, reflect e.2) := ⟨neg_neg_of_pos h.1, neg_pos.mpr h.2⟩

private theorem reflect_to_above (e : Vertex × Vertex) (h : Below e) :
    Above (reflect e.1, reflect e.2) := ⟨neg_pos.mpr h.1, neg_neg_of_pos h.2⟩

private theorem upper_change_right (e e' f : Vertex × Vertex)
    (he : Above e) (he' : Above e') (hf : Below f)
    (h : gap e.1 e.2 = 0) (h' : gap e'.1 e'.2 = 0) (h'' : gap f.1 f.2 = 0)
    (hc : 0 ≤ gap e.1 f.2)
    (hc₀ : 0 ≤ gap f.1 e.2) (hc₀' : 0 ≤ gap f.1 e'.2) (hs : e.1 = e'.1)
    (hfl : Flip (signValue e f) (signValue e' f)) :
    |sigma e f| < 2/100000 ∧ 100 < |tau e f| ∧ e.1.u < f.1.u := by
  have hab a (ha : Above a) : Above (swap a) :=
    ⟨neg_pos.mpr ha.2, neg_neg_of_pos ha.1⟩
  have hbe : Below (swap f) := ⟨neg_neg_of_pos hf.2, neg_pos.mpr hf.1⟩
  have hsig a : sigma (swap a) (swap f) = tau a f := by
    unfold sigma tau swap reflect
    congr 1
    ring
  have ht a : tau (swap a) (swap f) = sigma a f := by
    unfold sigma tau swap reflect
    congr 1
    ring
  have hval a : signValue (swap a) (swap f) = signValue a f := by
    rw [signValue, hsig, ht, signValue, add_comm]
  have hh := upper_change_left (swap e) (swap e') (swap f) (hab e he) (hab e' he') hbe
    (by rwa [swap_gap]) (by rwa [swap_gap]) (by rwa [swap_gap])
    (by simpa [swap, reflect_gap, gap_comm] using hc₀)
    (by simpa [swap, reflect_gap, gap_comm] using hc₀')
    (by simpa [swap, reflect_gap, gap_comm] using hc)
    (congrArg reflect hs) (by rwa [hval, hval])
  rwa [ht, hsig] at hh

private def reverseSign (e : Vertex × Vertex) : Vertex × Vertex := (reflect e.1, reflect e.2)

private theorem reverse_sigma (e f : Vertex × Vertex) :
    sigma (reverseSign f) (reverseSign e) = -sigma e f := by
  unfold sigma reverseSign reflect
  rw [← neg_div]
  congr 1 <;> ring

private theorem reverse_tau (e f : Vertex × Vertex) :
    tau (reverseSign f) (reverseSign e) = -tau e f := by
  unfold tau reverseSign reflect
  rw [← neg_div]
  congr 1 <;> ring

private theorem reverse_val (e f : Vertex × Vertex) :
    signValue (reverseSign f) (reverseSign e) = -signValue e f := by
  rw [signValue, reverse_sigma, reverse_tau, signValue, neg_add]

private theorem flip_neg {s t : ℝ} (h : Flip s t) : Flip (-s) (-t) :=
  h.elim (fun ⟨hs, ht⟩ => Or.inr ⟨neg_neg_of_pos ht, neg_pos.mpr hs⟩)
    (fun ⟨ht, hs⟩ => Or.inl ⟨neg_neg_of_pos hs, neg_pos.mpr ht⟩)

/-- Two orthogonal flips through a common corner of an exact edge comparison grid
are incompatible. -/
theorem no_corner_flips (e e' f f' : Vertex × Vertex)
    (he : Above e) (he' : Above e') (hf : Below f) (hf' : Below f')
    (h : gap e.1 e.2 = 0) (h' : gap e'.1 e'.2 = 0)
    (h₀ : gap f.1 f.2 = 0) (h₀' : gap f'.1 f'.2 = 0)
    (hc₁ : 0 ≤ gap e.1 f.2) (hc₂ : 0 ≤ gap e'.1 f.2)
    (hc₃ : 0 ≤ gap f.1 e.2) (hc₄ : 0 ≤ gap f.1 e'.2)
    (hc₅ : 0 ≤ gap e.1 f'.2) (hc₆ : 0 ≤ gap f'.1 e.2)
    (hse : Shares e e') (hsf : Shares f f')
    (hre : Flip (signValue e f) (signValue e' f))
    (hrf : Flip (signValue e f) (signValue e f')) : False := by
  have hflip : Flip (signValue (reverseSign f) (reverseSign e))
      (signValue (reverseSign f') (reverseSign e)) := by
    rw [reverse_val, reverse_val]
    exact flip_neg hrf
  have hc : Below (reverseSign e) := reflect_to_below e he
  have hc' : Above (reverseSign f) := reflect_to_above f hf
  have hc'' : Above (reverseSign f') := reflect_to_above f' hf'
  have hr (ha : f.2 = f'.2) : |tau e f| < 2/100000 ∧ 100 < |sigma e f| ∧ f.2.u < e.2.u := by
    have hh := upper_change_left (reverseSign f) (reverseSign f') (reverseSign e) hc' hc'' hc
      (by simpa [reverseSign, reflect_gap] using h₀)
      (by simpa [reverseSign, reflect_gap] using h₀')
      (by simpa [reverseSign, reflect_gap] using h)
      (by simpa [reverseSign, reflect_gap] using hc₃)
      (by simpa [reverseSign, reflect_gap] using hc₆)
      (by simpa [reverseSign, reflect_gap] using hc₁) (congrArg reflect ha) hflip
    rw [reverse_tau, reverse_sigma, abs_neg, abs_neg] at hh
    exact hh
  have hl (ha : f.1 = f'.1) : |sigma e f| < 2/100000 ∧ 100 < |tau e f| ∧ f.1.u < e.1.u := by
    have hh := upper_change_right (reverseSign f) (reverseSign f') (reverseSign e) hc' hc'' hc
      (by simpa [reverseSign, reflect_gap] using h₀)
      (by simpa [reverseSign, reflect_gap] using h₀')
      (by simpa [reverseSign, reflect_gap] using h)
      (by simpa [reverseSign, reflect_gap] using hc₃)
      (by simpa [reverseSign, reflect_gap] using hc₁)
      (by simpa [reverseSign, reflect_gap] using hc₅) (congrArg reflect ha) hflip
    rw [reverse_tau, reverse_sigma, abs_neg, abs_neg] at hh
    exact hh
  rcases hse with hs | hs
  · have hec := upper_change_right e e' f he he' hf h h' h₀ hc₁ hc₃ hc₄ hs hre
    exact hsf.elim (fun ha => hec.2.2.not_gt (hl ha).2.2)
      (fun ha => by linarith only [hec.1, (hr ha).2.1])
  · have hec := upper_change_left e e' f he he' hf h h' h₀ hc₁ hc₂ hc₃ hs hre
    exact hsf.elim (fun ha => by linarith only [hec.1, (hl ha).2.1])
      (fun ha => hec.2.2.not_gt (hr ha).2.2)

end BorsukFormal.Cospherical.Equilateral


