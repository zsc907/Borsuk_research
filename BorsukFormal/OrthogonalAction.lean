module

public import BorsukFormal.Brouwer
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Set Matrix
open scoped Matrix RealInnerProductSpace

namespace BorsukFormal

/-- The orthogonal group of the coordinate Euclidean space, with its matrix topology. -/
abbrev Ortho (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

private theorem ortho_isClosed (d : ℕ) : IsClosed (Matrix.orthogonalGroup (Fin d) ℝ :
    Set (Matrix (Fin d) (Fin d) ℝ)) := by
  have h : ((Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ))) =
      {A | A * Aᵀ = 1} := Set.ext fun _ => Matrix.mem_orthogonalGroup_iff (Fin d) ℝ
  rw [h]
  exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const

instance ortho_compactSpace (d : ℕ) : CompactSpace (Ortho d) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).matrix.of_isClosed_subset
    (ortho_isClosed d) ?_
  intro M hM i j
  have hrow := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i i)
    ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hM)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hrow
  have hterm := Finset.single_le_sum (s := Finset.univ) (f := fun l => M i l * M i l)
    (fun l _ => mul_self_nonneg (M i l)) (Finset.mem_univ j)
  rw [hrow] at hterm
  exact ⟨by nlinarith, by nlinarith⟩

instance ortho_topologicalGroup (d : ℕ) : IsTopologicalGroup (Ortho d) where
  continuous_mul := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _
  continuous_inv := by
    apply continuous_subtype_val.matrix_transpose.subtype_mk (fun M => ?_)
    exact (Matrix.transpose_mem_unitaryGroup_iff).2 M.2

private theorem ortho_toLinearMap_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ _ _

private theorem ortho_toLinearMap_one (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private theorem ortho_toLinearMap_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

private theorem ortho_norm {d : ℕ} (M : Ortho d) (x : Space d) :
    ‖M.1.toEuclideanLin x‖ = ‖x‖ := by
  let f := M.1.toEuclideanLin
  have hf : f.adjoint.comp f = LinearMap.id := by
    dsimp [f]
    rw [← ortho_toLinearMap_transpose, ← ortho_toLinearMap_mul,
      (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp M.2, ortho_toLinearMap_one]
  change ‖f x‖ = ‖x‖
  have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hf, LinearMap.id_apply]
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) hsq.le)
    (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) hsq.ge)

/-- Matrix multiplication acts on vectors by linear isometries. -/
noncomputable def orthoIsometry {d : ℕ} (M : Ortho d) : Space d ≃ₗᵢ[ℝ] Space d where
  toLinearEquiv :=
    { (M : Matrix _ _ ℝ).toEuclideanLin with
      invFun := (M⁻¹ : Ortho d).1.toEuclideanLin
      left_inv := fun x => by
        change (M⁻¹ : Ortho d).1.toEuclideanLin (M.1.toEuclideanLin x) = x
        rw [← LinearMap.comp_apply, ← ortho_toLinearMap_mul,
          ← show (M⁻¹ * M : Ortho d).1 = (M⁻¹ : Ortho d).1 * M.1 from rfl,
          inv_mul_cancel, show (1 : Ortho d).1 = 1 from rfl,
          ortho_toLinearMap_one, LinearMap.id_apply]
      right_inv := fun x => by
        change M.1.toEuclideanLin ((M⁻¹ : Ortho d).1.toEuclideanLin x) = x
        rw [← LinearMap.comp_apply, ← ortho_toLinearMap_mul,
          ← show (M * M⁻¹ : Ortho d).1 = M.1 * (M⁻¹ : Ortho d).1 from rfl,
          mul_inv_cancel, show (1 : Ortho d).1 = 1 from rfl,
          ortho_toLinearMap_one, LinearMap.id_apply] }
  norm_map' := by exact ortho_norm M

@[simp] theorem orthoIsometry_mul {d : ℕ} (A B : Ortho d) (x : Space d) :
    orthoIsometry (A * B) x = orthoIsometry A (orthoIsometry B x) := by
  change (A.1 * B.1).toEuclideanLin x = _
  rw [ortho_toLinearMap_mul]
  rfl

theorem continuous_orthoIsometry {d : ℕ} :
    Continuous (fun p : Ortho d × Space d => orthoIsometry p.1 p.2) := by
  change Continuous fun p : Ortho d × Space d => p.1.1.toEuclideanLin p.2
  simp only [Matrix.toLpLin_apply]
  exact (PiLp.continuous_toLp _ _).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp _ _).comp continuous_snd))

set_option maxHeartbeats 800000 in
theorem continuous_orthoIsometry_apply {d : ℕ} (x : Space d) :
    Continuous (fun g : Ortho d => orthoIsometry g x) := by
  have h : Continuous (fun g : Ortho d => (g, x)) := continuous_id.prodMk continuous_const
  exact (continuous_orthoIsometry (d := d)).comp h

/-- Every linear isometric automorphism is realized by an orthogonal matrix. -/
theorem orthoIsometry_surjective {d : ℕ} : Function.Surjective (@orthoIsometry d) := by
  intro f
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.toEuclideanLin.symm f.toLinearMap
  have hf : A.toEuclideanLin = f.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).2
    apply Matrix.toEuclideanLin.injective
    rw [ortho_toLinearMap_mul, ortho_toLinearMap_transpose, hf, ortho_toLinearMap_one]
    exact f.toLinearIsometry.adjoint_comp_self'
  refine ⟨⟨A, hA⟩, ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  exact LinearMap.congr_fun hf x

end BorsukFormal
