module

public import BorsukFormal.SevenCertificate
public import BorsukFormal.SevenCoordinates

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal.SevenCertificate

noncomputable def normal {m : ℕ} (F : Fin m → Vector × ℤ) (i : Fin m) : ZeroSum := intPoint (F i).1

noncomputable def bound {m : ℕ} (F : Fin m → Vector × ℤ) (i : Fin m) : ℝ := (F i).2

noncomputable abbrev Q : Set ZeroSum := normalPolyhedron (normal facetData) (bound facetData)

noncomputable abbrev Chamber : Set ZeroSum := normalPolyhedron (normal chamberData) (bound chamberData)

private noncomputable def permEquiv (p : Fin 48) : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (permutationData p) (permutationData_bijective p)

noncomputable def permute (p : Fin 48) (x : ZeroSum) : ZeroSum :=
  ⟨WithLp.toLp 2 (fun i => (x : Space 6) (permutationData p i)), (mem_zeroSum_iff _).2 (by
    have hz := (mem_zeroSum_iff _).1 x.2
    change ∑ i, (x : Space 6) (permutationData p i) = 0
    rw [show (∑ i, (x : Space 6) (permutationData p i)) = ∑ i, (x : Space 6) i from
      Fintype.sum_equiv (permEquiv p) _ _ (fun _ => rfl), hz])⟩

@[simp] theorem permute_apply (p : Fin 48) (x : ZeroSum) (i : Fin 6) :
    ((permute p x : ZeroSum) : Space 6) i = (x : Space 6) (permutationData p i) := rfl

theorem permute_add (p : Fin 48) (x y : ZeroSum) : permute p (x + y) = permute p x + permute p y := by
  apply Subtype.ext
  ext i
  rfl

theorem permute_smul (p : Fin 48) (a : ℝ) (x : ZeroSum) : permute p (a • x) = a • permute p x := by
  apply Subtype.ext
  ext i
  rfl

theorem permute_mem {x : ZeroSum} (p : Fin 48) (hx : x ∈ Q) : permute p x ∈ Q := by
  intro i
  have hp := permutationFacets_sound p i
  have h : ⟪normal facetData i, permute p x⟫ = ⟪normal facetData (permutationFacets p i), x⟫ := by
    simp only [normal, inner_intPoint_left, permute_apply]
    exact Fintype.sum_equiv (permEquiv p) _ _ (fun k => by
      change (_ : ℝ) * _ = ((facetData (permutationFacets p i)).1 (permutationData p k) : ℝ) * _
      rw [hp.2 k]
      rfl)
  rw [h]
  have hi := hx (permutationFacets p i)
  change _ ≤ ((facetData (permutationFacets p i)).2 : ℝ) at hi
  rw [hp.1] at hi
  exact hi

theorem permute_extreme {x : ZeroSum} (p : Fin 48) (hx : x ∈ Q.extremePoints ℝ) :
    permute p x ∈ Q.extremePoints ℝ := by
  obtain ⟨q, hq⟩ := permutationData_inverse p
  have hq' (i) : permutationData p (permutationData q i) = i :=
    (permutationData_bijective q).injective (by rw [hq])
  have h₁ (z : ZeroSum) : permute q (permute p z) = z := by
    apply Subtype.ext
    ext i
    simp only [permute_apply, hq']
  have h₂ (z : ZeroSum) : permute p (permute q z) = z := by
    apply Subtype.ext
    ext i
    simp only [permute_apply, hq]
  refine ⟨permute_mem p hx.1, ?_⟩
  intro a ha b hb hc
  have hs : x ∈ openSegment ℝ (permute q a) (permute q b) := by
    obtain ⟨s, t, hs, ht, hsum, hcomb⟩ := hc
    have h := congrArg (permute q) hcomb
    rw [permute_add, permute_smul, permute_smul, h₁] at h
    exact ⟨s, t, hs, ht, hsum, h⟩
  have he := congrArg (permute p) (hx.2 (permute_mem q ha) (permute_mem q hb) hs)
  simpa only [h₂] using he

private noncomputable def score (x : ZeroSum) : ℝ :=
  ∑ i : Fin 6, (6 - (i.val : ℝ)) * (x : Space 6) i

private theorem swap_score (x : ZeroSum) (p q : Fin 48) {i j : Fin 6} (hij : i.val < j.val)
    (h : ∀ k, permutationData q k = permutationData p (if k = i then j else if k = j then i else k)) :
    score (permute q x) - score (permute p x) =
      ((j.val : ℝ) - i.val) * ((permute p x : Space 6) j - (permute p x : Space 6) i) := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp only [score, permute_apply, h, Fin.sum_univ_succ]
  all_goals norm_num
  all_goals ring

theorem exists_ordered_permute (x : ZeroSum) : ∃ p : Fin 48,
    (permute p x : Space 6) 1 ≤ (permute p x : Space 6) 0 ∧
    (permute p x : Space 6) 3 ≤ (permute p x : Space 6) 2 ∧
    (permute p x : Space 6) 4 ≤ (permute p x : Space 6) 3 ∧
    (permute p x : Space 6) 5 ≤ (permute p x : Space 6) 4 := by
  obtain ⟨p, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun p => score (permute p x)) (Finset.univ_nonempty : (Finset.univ : Finset (Fin 48)).Nonempty)
  have hs (i j : Fin 6) (hij : i.val < j.val) (hg : sameGroup i j) :
      (permute p x : Space 6) j ≤ (permute p x : Space 6) i := by
    obtain ⟨q, hq⟩ := permutationData_swapped p i j hg
    have hd : 0 < (j.val : ℝ) - i.val := sub_pos.mpr (by exact_mod_cast hij)
    by_contra! h
    have hpos := mul_pos hd (sub_pos.mpr h)
    rw [← swap_score x p q hij hq] at hpos
    exact hpos.not_ge (sub_nonpos.mpr (hm q (Finset.mem_univ q)))
  exact ⟨p, hs 0 1 (by decide) (by decide), hs 2 3 (by decide) (by decide),
    hs 3 4 (by decide) (by decide), hs 4 5 (by decide) (by decide)⟩

theorem ordered_mem_chamber {x : ZeroSum} (hx : x ∈ Q)
    (h01 : (x : Space 6) 1 ≤ (x : Space 6) 0) (h23 : (x : Space 6) 3 ≤ (x : Space 6) 2)
    (h34 : (x : Space 6) 4 ≤ (x : Space 6) 3) (h45 : (x : Space 6) 5 ≤ (x : Space 6) 4) : x ∈ Chamber := by
  intro i
  fin_cases i
  · simp only [normal, bound, inner_intPoint_left, Fin.sum_univ_succ, chamberData]
    norm_num
    linarith only [h01]
  · simp only [normal, bound, inner_intPoint_left, Fin.sum_univ_succ, chamberData]
    norm_num
    linarith only [h23]
  · simp only [normal, bound, inner_intPoint_left, Fin.sum_univ_succ, chamberData]
    norm_num
    linarith only [h34]
  · simp only [normal, bound, inner_intPoint_left, Fin.sum_univ_succ, chamberData]
    norm_num
    linarith only [h45]
  · exact hx 0
  · exact hx 2
  · exact hx 7
  · exact hx 11
  · exact hx 12
  · exact hx 24

theorem chamber_subset_Q : Chamber ⊆ Q := by
  intro x hx i
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  have h₄ := hx 4
  have h₅ := hx 5
  have h₆ := hx 6
  have h₇ := hx 7
  have h₈ := hx 8
  have h₉ := hx 9
  fin_cases i <;>
    simp only [normal, bound, inner_intPoint_left, Fin.sum_univ_succ, chamberData, facetData] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ ⊢ <;>
    norm_num at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ ⊢ <;>
    linarith only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

theorem permute_intPoint (p : Fin 48) {v : Vector} (hv : ∑ i, v i = 0) :
    permute p (intPoint v) = intPoint (move p v) := by
  have hsum : ∑ i, move p v i = 0 := by
    rw [show (∑ i, move p v i) = ∑ i, v i from Fintype.sum_equiv (permEquiv p) _ _ (fun _ => rfl), hv]
  apply Subtype.ext
  ext i
  rw [permute_apply, intPoint_val hv, intPoint_val hsum]
  rfl

theorem permute_cancel (p q : Fin 48) (h : ∀ i, permutationData p (permutationData q i) = i)
    (x : ZeroSum) : permute q (permute p x) = x := by
  apply Subtype.ext
  ext i
  simp only [permute_apply, h]

end BorsukFormal.SevenCertificate
