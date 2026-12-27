module

public import BorsukFormal.Orthants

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
