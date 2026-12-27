module

public import BorsukFormal.HalfAxis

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
