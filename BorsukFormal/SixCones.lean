module

public import BorsukFormal.Orthants
public import BorsukFormal.PolytopeCones

@[expose] public section

open Set
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal

abbrev SignPattern := Fin 6 → Bool

def intSign (b : Bool) : ℤ := if b then -1 else 1
noncomputable def realSign (b : Bool) : ℝ := (intSign b : ℝ)

def parityProduct (s : SignPattern) : ℤ := ∏ i, intSign (s i)

def flipSign (s : SignPattern) (i j : Fin 6) : Bool := if j = i then !(s j) else s j

def extendEven (s : Fin 5 → Bool) (i : Fin 6) : Bool :=
  if h : i.val < 5 then s ⟨i.val, h⟩ else decide ((∏ j : Fin 5, intSign (s j)) = -1)

theorem sign_parity (s : SignPattern) : parityProduct s = 1 ∨ parityProduct s = -1 := by
  revert s
  decide +kernel

theorem exists_even_label (s : SignPattern) (h : parityProduct s = 1) : ∃ t, extendEven t = s := by
  revert s
  decide +kernel

theorem flip_odd_even (s : SignPattern) (i : Fin 6) (h : parityProduct s = -1) :
    parityProduct (flipSign s i) = 1 := by
  revert s i
  decide +kernel

noncomputable def signsOf (x : Space 6) : SignPattern := fun i => decide (x i < 0)

theorem sign_times_abs (x : Space 6) (i : Fin 6) : realSign (signsOf x i) * |x i| = x i := by
  by_cases hi : x i < 0
  · simp [signsOf, hi, realSign, intSign, abs_of_neg hi]
  · simp [signsOf, hi, realSign, intSign, abs_of_nonneg (le_of_not_gt hi)]

theorem sign_times_coord (x : Space 6) (i : Fin 6) : realSign (signsOf x i) * x i = |x i| := by
  by_cases hi : x i < 0
  · simp [signsOf, hi, realSign, intSign, abs_of_neg hi]
  · simp [signsOf, hi, realSign, intSign, abs_of_nonneg (le_of_not_gt hi)]

theorem flipped_sign_times_coord (x : Space 6) (i j : Fin 6) :
    realSign (flipSign (signsOf x) i j) * x j = if j = i then -|x j| else |x j| := by
  by_cases h : j = i
  · rw [flipSign, ite_eq_left h, ite_eq_left h]
    have hn (b : Bool) : realSign (!b) = -realSign b := by cases b <;> norm_num [realSign, intSign]
    rw [hn, neg_mul, sign_times_coord]
  · rw [flipSign, ite_eq_right h, ite_eq_right h, sign_times_coord]

noncomputable def signTransform (s : SignPattern) (x : Space 6) : Space 6 :=
  WithLp.toLp 2 (fun i => realSign (s i) * x i)

@[simp] theorem signTransform_apply (s : SignPattern) (x : Space 6) (i : Fin 6) :
    signTransform s x i = realSign (s i) * x i := rfl

theorem signTransform_inner (s : SignPattern) (x y : Space 6) :
    ⟪signTransform s x, signTransform s y⟫ = ⟪x, y⟫ := by
  rw [space_inner_eq_sum, space_inner_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [signTransform_apply]
  cases s i <;> norm_num [realSign, intSign]

theorem continuous_signTransform (s : SignPattern) : Continuous (signTransform s) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_const.mul (PiLp.continuous_apply 2 _ i))

theorem signTransform_zero (s : SignPattern) : signTransform s 0 = 0 := by
  ext i
  simp

theorem signTransform_smul (s : SignPattern) (t : ℝ) (x : Space 6) :
    signTransform s (t • x) = t • signTransform s x := by
  ext i
  simp only [signTransform_apply, PiLp.smul_apply, smul_eq_mul]
  ring

def positiveBalanced : Set (Space 6) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ ∑ j ∈ Finset.univ.erase i, x j}

def oneNegativeBalanced (i : Fin 6) : Set (Space 6) :=
  {x | x i ≤ 0 ∧ (∀ j, j ≠ i → -x i ≤ x j) ∧
     ∀ j, j ≠ i → x j ≤ (∑ k ∈ (Finset.univ.erase i).erase j, x k) + 2 * x i}

def baseEvenCone : Set (Space 6) := positiveBalanced ∪ ⋃ i, oneNegativeBalanced i

private theorem coordinate_continuous (i : Fin 6) : Continuous fun x : Space 6 => x i :=
  PiLp.continuous_apply 2 _ i

private theorem coordinate_sum_continuous (S : Finset (Fin 6)) :
    Continuous fun x : Space 6 => ∑ i ∈ S, x i := continuous_finsetSum _ (fun i _ => coordinate_continuous i)

theorem baseEvenCone_closed : IsClosed baseEvenCone := by
  refine IsClosed.union ?_ (isClosed_iUnion_of_finite ?_)
  · have h₁ : IsClosed (⋂ i : Fin 6, {x : Space 6 | 0 ≤ x i}) := isClosed_iInter
      fun i => isClosed_le continuous_const (coordinate_continuous i)
    have h₂ : IsClosed (⋂ i : Fin 6, {x : Space 6 | x i ≤ ∑ j ∈ Finset.univ.erase i, x j}) :=
      isClosed_iInter (fun i => isClosed_le (coordinate_continuous i) (coordinate_sum_continuous _))
    convert h₁.inter h₂ using 1
    ext x
    simp [positiveBalanced]
  · intro i
    have h₁ : IsClosed {x : Space 6 | x i ≤ 0} := isClosed_le (coordinate_continuous i) continuous_const
    have h₂ : IsClosed (⋂ j : Fin 6, ⋂ (_ : j ≠ i), {x : Space 6 | -x i ≤ x j}) :=
      isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (coordinate_continuous i).neg (coordinate_continuous j)
    have h₃ : IsClosed (⋂ j : Fin 6, ⋂ (_ : j ≠ i), {x : Space 6 |
        x j ≤ (∑ k ∈ (Finset.univ.erase i).erase j, x k) + 2 * x i}) :=
      isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (coordinate_continuous j)
        ((coordinate_sum_continuous _).add (continuous_const.mul (coordinate_continuous i)))
    convert h₁.inter (h₂.inter h₃) using 1
    ext x
    simp [oneNegativeBalanced]

theorem zero_mem_baseEvenCone : (0 : Space 6) ∈ baseEvenCone :=
  Or.inl ⟨fun _ => le_rfl, fun _ => by simp⟩

theorem smul_mem_baseEvenCone {t : ℝ} (ht : 0 ≤ t) {x : Space 6} (hx : x ∈ baseEvenCone) :
    t • x ∈ baseEvenCone := by
  rcases hx with h | h
  · refine Or.inl ⟨fun i => mul_nonneg ht (h.1 i), fun i => ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2 i) ht
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    refine ⟨mul_nonpos_of_nonneg_of_nonpos ht hi.1, fun j hj => ?_, fun j hj => ?_⟩
    · simpa only [PiLp.smul_apply, smul_eq_mul, mul_neg] using mul_le_mul_of_nonneg_left (hi.2.1 j hj) ht
    · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (hi.2.2 j hj) ht
      linarith only [h]

private theorem positive_negative_acute {x y : Space 6} {i : Fin 6}
    (hx : x ∈ oneNegativeBalanced i) (hy : y ∈ positiveBalanced) : 0 ≤ ⟪x, y⟫ := by
  rw [space_inner_eq_sum]
  have hsum := Finset.sum_erase_add Finset.univ (fun j => x j * y j) (Finset.mem_univ i)
  rw [← hsum]
  have hm : 0 ≤ -x i := neg_nonneg.mpr hx.1
  have hnon : (-x i) * (∑ j ∈ Finset.univ.erase i, y j) ≤ ∑ j ∈ Finset.univ.erase i, x j * y j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hx.2.1 j (Finset.mem_erase.mp hj).1) (hy.1 j)
  have hy' := mul_le_mul_of_nonneg_left (hy.2 i) hm
  linarith only [hnon, hy']

private theorem two_negative_acute {x y : Space 6} {i j : Fin 6}
    (hx : x ∈ oneNegativeBalanced i) (hy : y ∈ oneNegativeBalanced j) : 0 ≤ ⟪x, y⟫ := by
  rw [space_inner_eq_sum]
  by_cases hij : i = j
  · subst j
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases hk : k = i
    · subst k
      exact mul_nonneg_of_nonpos_of_nonpos hx.1 hy.1
    · exact mul_nonneg ((neg_nonneg.mpr hx.1).trans (hx.2.1 k hk)) ((neg_nonneg.mpr hy.1).trans (hy.2.1 k hk))
  let S := (Finset.univ.erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin 6)).erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  have hS : S.card = 4 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsum (f : Fin 6 → ℝ) : (∑ k, f k) = (∑ k ∈ S, f k) + f j + f i := by
    rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hSj : (Finset.univ.erase j).erase i = S := by ext k; simp only [S, Finset.mem_erase]; tauto
  have hx' : x j ≤ (∑ k ∈ S, x k) + 2 * x i := hx.2.2 j (Ne.symm hij)
  have hy' := hy.2.2 i hij
  rw [hSj] at hy'
  have hterms (k : Fin 6) (hk : k ∈ S) :
      (-y j) * x k + (-x i) * y k - x i * y j ≤ x k * y k := by
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj := (Finset.mem_erase.mp hk).1
    have hprod := mul_nonneg (by linarith only [hx.2.1 k hki] : 0 ≤ x k + x i)
      (by linarith only [hy.2.1 k hkj] : 0 ≤ y k + y j)
    nlinarith only [hprod]
  have hu := Finset.sum_le_sum hterms
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hS] at hu
  norm_num at hu
  have hx'' := mul_le_mul_of_nonneg_left hx' (neg_nonneg.mpr hy.1)
  have hy'' := mul_le_mul_of_nonneg_left hy' (neg_nonneg.mpr hx.1)
  rw [hsum]
  nlinarith only [hu, hx'', hy'']

theorem baseEvenCone_acute : ∀ x ∈ baseEvenCone, ∀ y ∈ baseEvenCone, 0 ≤ ⟪x, y⟫ := by
  intro x hx y hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [space_inner_eq_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx.1 i) (hy.1 i)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rw [real_inner_comm]
    exact positive_negative_acute hi hx
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact positive_negative_acute hi hy
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact two_negative_acute hi hj

end BorsukFormal

end

@[expose] public section

open Set
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal

abbrev AxisIndex := Unit ⊕ ((Fin 6 × Bool) ⊕ SignPattern)

def axisOnly : AxisIndex := Sum.inl ()
def axisPair (k : Fin 6) (b : Bool) : AxisIndex := Sum.inr (Sum.inl (k, b))
def axisFull (s : SignPattern) : AxisIndex := Sum.inr (Sum.inr s)

def axisActive (j : Fin 6) (b : Bool) : AxisIndex → Prop
  | .inl _ => True
  | .inr (.inl (k, _)) => k ≠ j
  | .inr (.inr s) => parityProduct s = -1 ∧ s j = b

instance (j : Fin 6) (b : Bool) (a : AxisIndex) : Decidable (axisActive j b a) := by
  rcases a with _ | (⟨_, _⟩ | _) <;> unfold axisActive <;> infer_instance

def axisInt (j : Fin 6) (b : Bool) : AxisIndex → Fin 6 → ℤ
  | .inl _, i => if i = j then intSign b else 0
  | .inr (.inl (k, c)), i => if i = j then intSign b else if i = k then intSign c else 0
  | .inr (.inr s), i => if i = j then 2 * intSign b else intSign (s i)

noncomputable def axisVector (j : Fin 6) (b : Bool) (a : AxisIndex) : Space 6 :=
  WithLp.toLp 2 (fun i => (axisInt j b a i : ℝ))

theorem axisVector_apply (j : Fin 6) (b : Bool) (a : AxisIndex) (i : Fin 6) :
    axisVector j b a i = (axisInt j b a i : ℝ) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem axis_int_acute : ∀ (j : Fin 6) (b : Bool) (a c : AxisIndex),
    axisActive j b a → axisActive j b c → 0 ≤ ∑ i, axisInt j b a i * axisInt j b c i := by
  decide +kernel

private theorem axis_int_outward : ∀ j b a, axisActive j b a →
    0 < intSign b * axisInt j b a j := by decide +kernel

noncomputable def axisCone (j : Fin 6) (b : Bool) : Set (Space 6) :=
  finiteCone (axisVector j b) (axisActive j b)

theorem axisCone_closed (j : Fin 6) (b : Bool) : IsClosed (axisCone j b) := by
  let L : Space 6 →L[ℝ] ℝ := realSign b • PiLp.proj 2 (fun _ : Fin 6 => ℝ) j
  apply isClosed_finiteCone L
  intro a ha
  change 0 < (intSign b : ℝ) * (axisInt j b a j : ℝ)
  exact_mod_cast (axis_int_outward j b a ha)

theorem axisCone_acute (j : Fin 6) (b : Bool) : ∀ x ∈ axisCone j b, ∀ y ∈ axisCone j b, 0 ≤ ⟪x, y⟫ := by
  apply finiteCone_acute
  intro a c ha hc
  simp only [space_inner_eq_sum, axisVector_apply, ← Int.cast_mul, ← Int.cast_sum]
  exact_mod_cast (axis_int_acute j b a c ha hc)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem mem_axisCone_of_dominant (x : Space 6) (j : Fin 6) {m : ℝ}
    (hm : 0 ≤ m) (hmin : ∀ i, i ≠ j → m ≤ |x i|)
    (ha : 2 * m + (∑ i ∈ Finset.univ.erase j, (|x i| - m)) ≤ |x j|)
    (hodd : m = 0 ∨ parityProduct (signsOf x) = -1) :
    x ∈ axisCone j (signsOf x j) := by
  classical
  let s := signsOf x
  let A := Finset.univ.erase j
  let R := |x j| - (2 * m + ∑ i ∈ A, (|x i| - m))
  let y := axisVector j (s j)
  let c : AxisIndex → ℝ
    | .inl _ => R
    | .inr (.inl (i, b)) => if i ≠ j ∧ b = s i then |x i| - m else 0
    | .inr (.inr t) => if t = s then m else 0
  have hc (a) : 0 ≤ c a := by
    rcases a with _ | (⟨i, b⟩ | t)
    · exact sub_nonneg.mpr ha
    · by_cases h : i ≠ j ∧ b = s i
      · simpa only [c, ite_eq_left h] using sub_nonneg.mpr (hmin i h.1)
      · simp only [c, ite_eq_right h, le_rfl]
    · by_cases h : t = s
      · simpa only [c, ite_eq_left h] using hm
      · simp only [c, ite_eq_right h, le_rfl]
  have hc₀ (a) (hna : ¬ axisActive j (s j) a) : c a = 0 := by
    rcases a with _ | (⟨i, b⟩ | t)
    · exact False.elim (hna trivial)
    · exact ite_eq_right (fun h => hna h.1)
    · by_cases h : t = s
      · subst t
        rcases hodd with he | he
        · simp only [c, ite_true, he]
        · exact False.elim (hna ⟨he, rfl⟩)
      · exact ite_eq_right h
  refine ⟨c, hc, hc₀, ?_⟩
  have hpair (i : Fin 6) : (∑ b : Bool, c (axisPair i b) • y (axisPair i b)) =
      if i = j then 0 else (|x i| - m) • y (axisPair i (s i)) := by
    by_cases hi : i = j
    · subst i
      simp [c, axisPair]
    · rw [ite_eq_right hi, Finset.sum_eq_single (s i)]
      · simp [c, axisPair, hi]
      · intro b _ hb
        simp [c, axisPair, hi, hb]
      · simp
  have hfull : (∑ t : SignPattern, c (axisFull t) • y (axisFull t)) = m • y (axisFull s) := by
    rw [Finset.sum_eq_single s]
    · simp [c, axisFull]
    · intro t _ ht
      simp [c, axisFull, ht]
    · simp
  have hpairs : (∑ i : Fin 6, ∑ b : Bool, c (axisPair i b) • y (axisPair i b)) =
      ∑ i ∈ A, (|x i| - m) • y (axisPair i (s i)) := by
    simp_rw [hpair]
    exact (Finset.sum_erase_add Finset.univ (fun i => if i = j then 0 else
      (|x i| - m) • y (axisPair i (s i))) (Finset.mem_univ j)).symm.trans (by
        simp only [ite_true, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_right (Finset.mem_erase.mp hi).1)
  let F (a : AxisIndex) := c a • y a
  change (∑ a, F a) = x
  rw [Fintype.sum_sum_type]
  have hU : (∑ a : Unit, F (Sum.inl a)) = F axisOnly := Fintype.sum_unique _
  rw [hU]
  rw [Fintype.sum_sum_type]
  have hP : (∑ a : Fin 6 × Bool, F (Sum.inr (Sum.inl a))) = ∑ i : Fin 6, ∑ b : Bool, F (axisPair i b) :=
    Fintype.sum_prod_type _
  rw [hP]
  change R • y axisOnly + ((∑ i : Fin 6, ∑ b : Bool, c (axisPair i b) • y (axisPair i b)) +
    ∑ t : SignPattern, c (axisFull t) • y (axisFull t)) = x
  rw [hpairs, hfull]
  ext i
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hi : i = j
  · subst i
    simp only [y, axisVector_apply, axisOnly, axisPair, axisFull, axisInt, ite_true, Int.cast_mul, Int.cast_ofNat]
    rw [← Finset.sum_mul]
    have hs := sign_times_abs x j
    change (intSign (s j) : ℝ) * |x j| = x j at hs
    dsimp only [R]
    nlinarith only [hs]
  · simp only [y, axisVector_apply, axisOnly, axisPair, axisFull, axisInt, ite_eq_right hi,
      Int.cast_zero, mul_zero, zero_add]
    have hiA : i ∈ A := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem i hiA]
    · simp only [ite_true]
      have hs := sign_times_abs x i
      change (intSign (s i) : ℝ) * |x i| = x i at hs
      nlinarith only [hs]
    · intro k _ hk
      simp [ite_eq_right (Ne.symm hk)]

end BorsukFormal

end

@[expose] public section

open Set
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal

abbrev ConeLabelSix := (Fin 5 → Bool) ⊕ (Fin 6 × Bool)

noncomputable def coneSix : ConeLabelSix → Set (Space 6)
  | .inl t => signTransform (extendEven t) ⁻¹' baseEvenCone
  | .inr (j, b) => axisCone j b

private theorem cover_six_label (x : Space 6) : ∃ i : ConeLabelSix, x ∈ coneSix i := by
  classical
  let s := signsOf x
  let a (i : Fin 6) := |x i|
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hj' (k) : a k ≤ a j := hj k (Finset.mem_univ k)
  have hi' (k) : a i ≤ a k := hi k (Finset.mem_univ k)
  have hsum (k : Fin 6) : (∑ l ∈ Finset.univ.erase k, a l) + a k = ∑ l, a l :=
    Finset.sum_erase_add _ _ (Finset.mem_univ k)
  rcases sign_parity s with hEven | hOdd
  · by_cases h : 2 * a j ≤ ∑ k, a k
    · obtain ⟨t, ht⟩ := exists_even_label s hEven
      refine ⟨Sum.inl t, ?_⟩
      change signTransform (extendEven t) x ∈ baseEvenCone
      rw [ht]
      refine Or.inl ⟨fun k => ?_, fun k => ?_⟩
      · simpa only [signTransform_apply, s, sign_times_coord] using abs_nonneg (x k)
      · simp only [signTransform_apply, s, sign_times_coord]
        change a k ≤ ∑ l ∈ Finset.univ.erase k, a l
        linarith only [h, hj' k, hsum k]
    · refine ⟨Sum.inr (j, s j), mem_axisCone_of_dominant x j (m := 0) le_rfl
        (fun _ _ => abs_nonneg _) ?_ (Or.inl rfl)⟩
      simp only [mul_zero, sub_zero, zero_add]
      change (∑ l ∈ Finset.univ.erase j, a l) ≤ a j
      linarith only [lt_of_not_ge h, hsum j]
  · by_cases h : 2 * a j ≤ (∑ k, a k) - 3 * a i
    · obtain ⟨t, ht⟩ := exists_even_label (flipSign s i) (flip_odd_even s i hOdd)
      refine ⟨Sum.inl t, ?_⟩
      change signTransform (extendEven t) x ∈ baseEvenCone
      rw [ht]
      refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
      let z := signTransform (flipSign s i) x
      have hz₁ : z i = -a i := by simp [z, s, a, flipped_sign_times_coord]
      have hz₂ (k) (hk : k ≠ i) : z k = a k := by
        simp [z, s, a, flipped_sign_times_coord, hk]
      refine ⟨by rw [hz₁]; exact neg_nonpos.mpr (abs_nonneg _), fun k hk => ?_, fun k hk => ?_⟩
      · rw [hz₂ k hk, hz₁, neg_neg]
        exact hi' k
      · let I := (Finset.univ.erase i).erase k
        have hs : (∑ l ∈ I, a l) + a k + a i = ∑ l, a l := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩), hsum]
        have hzSum : (∑ l ∈ I, z l) = ∑ l ∈ I, a l := by
          apply Finset.sum_congr rfl
          intro l hl
          exact hz₂ l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        change z k ≤ (∑ l ∈ I, z l) + 2 * z i
        rw [hz₂ k hk, hz₁, hzSum]
        linarith only [hs, h, hj' k]
    · refine ⟨Sum.inr (j, s j), mem_axisCone_of_dominant x j (abs_nonneg (x i))
        (fun k _ => hi' k) ?_ (Or.inr hOdd)⟩
      change 2 * a i + (∑ k ∈ Finset.univ.erase j, (a k - a i)) ≤ a j
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      norm_num
      linarith only [lt_of_not_ge h, hsum j]

/-- The even labels and the signed half-axes give the 44 transverse cones of Lemma 7. -/
theorem sixDimensional_cover : Nonempty (AcuteConeCover (Space 6) 44) := by
  let e : Fin 44 ≃ ConeLabelSix := Fintype.equivOfCardEq (by simp [ConeLabelSix, Fintype.card_sum, Fintype.card_prod])
  refine ⟨⟨fun i => coneSix (e i), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    rcases e i with t | ⟨j, b⟩
    · exact baseEvenCone_closed.preimage (continuous_signTransform (extendEven t))
    · exact axisCone_closed j b
  · intro i
    rcases e i with t | ⟨j, b⟩
    · change signTransform (extendEven t) 0 ∈ baseEvenCone
      rw [signTransform_zero]
      exact zero_mem_baseEvenCone
    · exact zero_mem_finiteCone _ _
  · intro i a ha x hx
    cases h : e i with
    | inl t =>
      rw [h] at hx
      change signTransform (extendEven t) (a • x) ∈ baseEvenCone
      rw [signTransform_smul]
      exact smul_mem_baseEvenCone ha hx
    | inr j =>
      rw [h] at hx
      exact smul_mem_finiteCone ha hx
  · intro i x hx y hy
    cases h : e i with
    | inl t =>
      rw [h] at hx hy
      rw [← signTransform_inner (extendEven t) x y]
      exact baseEvenCone_acute _ hx _ hy
    | inr j =>
      rw [h] at hx hy
      exact axisCone_acute j.1 j.2 x hx y hy
  · intro x
    obtain ⟨i, hi⟩ := cover_six_label x
    exact ⟨e.symm i, by rwa [e.apply_symm_apply]⟩

end BorsukFormal

end
