module

public import BorsukFormal.Brouwer
public import BorsukFormal.UnequalChord
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace BorsukFormal

theorem space_inner_eq_sum {d : ℕ} (x y : Space d) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The closed coordinate orthants of a Euclidean space form an acute-cone cover. -/
theorem orthant_cover (k : ℕ) : Nonempty (AcuteConeCover (Space k) (2 ^ k)) := by
  classical
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) := Fintype.equivOfCardEq (by simp)
  let C (i : Fin (2 ^ k)) : Set (Space k) := {x | ∀ j, if e i j then 0 ≤ x j else x j ≤ 0}
  refine ⟨⟨C, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    change IsClosed {x : Space k | ∀ j, if e i j then 0 ≤ x j else x j ≤ 0}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    cases hj : e i j
    · exact (by simpa only [hj, Bool.false_eq_true, ite_false] using
        (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) j) continuous_const))
    · exact (by simpa only [hj, ite_true] using
        (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) j)))
  · intro i j
    cases e i j <;> simp
  · intro i t ht x hx j
    have hxj := hx j
    cases hj : e i j
    · simpa only [C, hj, Bool.false_eq_true, ite_false, PiLp.smul_apply, smul_eq_mul] using
        mul_nonpos_of_nonneg_of_nonpos ht (show x j ≤ 0 by simpa [hj] using hxj)
    · simpa only [C, hj, ite_true, PiLp.smul_apply, smul_eq_mul] using
        mul_nonneg ht (show 0 ≤ x j by simpa [hj] using hxj)
  · intro i x hx y hy
    rw [space_inner_eq_sum]
    apply Finset.sum_nonneg
    intro j _
    have hxj := hx j
    have hyj := hy j
    cases hj : e i j
    · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [hj] using hxj) (by simpa [hj] using hyj)
    · exact mul_nonneg (by simpa [hj] using hxj) (by simpa [hj] using hyj)
  · intro x
    let s : Fin k → Bool := fun j => decide (0 ≤ x j)
    refine ⟨e.symm s, ?_⟩
    intro j
    rw [e.apply_symm_apply]
    by_cases hj : 0 ≤ x j
    · simp [s, hj]
    · simpa [s, hj] using (le_of_lt (not_le.mp hj))

end BorsukFormal
