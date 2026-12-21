module

public import BorsukFormal.ActiveRows
public import BorsukFormal.Orthants
public import BorsukFormal.SevenCertificateData

@[expose] public section

open Set Metric Bornology
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal.SevenCertificate

noncomputable def ones : Space 6 := WithLp.toLp 2 (fun _ : Fin 6 => (1 : ℝ))

noncomputable abbrev ZeroSum : Submodule ℝ (Space 6) := (ℝ ∙ ones)ᗮ

theorem dim_zeroSum : Module.finrank ℝ ZeroSum = 5 := by
  have hone : ones ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : Space 6 => z (0 : Fin 6)) h
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  let : Fact (Module.finrank ℝ (Space 6) = 5 + 1) := ⟨by simp [Space, finrank_euclideanSpace]⟩
  exact Submodule.finrank_orthogonal_span_singleton hone

theorem mem_zeroSum_iff (x : Space 6) : x ∈ ZeroSum ↔ ∑ i, x i = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, space_inner_eq_sum]
  simp only [ones, PiLp.toLp_apply, one_mul]

noncomputable def intAmbient (v : Fin 6 → ℤ) : Space 6 := WithLp.toLp 2 (fun i => (v i : ℝ))

noncomputable def intPoint (v : Fin 6 → ℤ) : ZeroSum := ZeroSum.orthogonalProjectionOnto (intAmbient v)

theorem intAmbient_apply (v : Fin 6 → ℤ) (i : Fin 6) : intAmbient v i = (v i : ℝ) := rfl

theorem intPoint_val {v : Fin 6 → ℤ} (h : ∑ i, v i = 0) : (intPoint v : Space 6) = intAmbient v := by
  have hm : intAmbient v ∈ ZeroSum := (mem_zeroSum_iff _).2 (by
    simp only [intAmbient_apply, ← Int.cast_sum, h, Int.cast_zero])
  exact congrArg Subtype.val (ZeroSum.orthogonalProjectionOnto_mem_subspace_eq_self ⟨intAmbient v, hm⟩)

theorem intPoint_ne_zero {v : Fin 6 → ℤ} (h : ∑ i, v i = 0) (hn : v ≠ 0) : intPoint v ≠ 0 := by
  intro hv
  apply hn
  funext i
  have hv' := congrArg (fun w : ZeroSum => (w : Space 6) i) hv
  change ((intPoint v : Space 6) i) = 0 at hv'
  rw [intPoint_val h, intAmbient_apply] at hv'
  change v i = 0
  exact Int.cast_eq_zero.mp hv'

theorem intPoint_injective_on_zeroSum {u v : Fin 6 → ℤ} (hu : ∑ i, u i = 0)
    (hv : ∑ i, v i = 0) (h : intPoint u = intPoint v) : u = v := by
  funext i
  have he := congrArg (fun w : ZeroSum => (w : Space 6) i) h
  rw [intPoint_val hu, intPoint_val hv, intAmbient_apply, intAmbient_apply] at he
  exact Int.cast_inj.mp he

noncomputable def ratPoint (p : ℤ × (Fin 6 → ℤ)) : ZeroSum := ((p.1 : ℝ)⁻¹ : ℝ) • intPoint p.2

theorem ratPoint_denomOne (v : Fin 6 → ℤ) : ratPoint (1, v) = intPoint v := by simp [ratPoint]

theorem inner_intPoint_left (v : Fin 6 → ℤ) (x : ZeroSum) :
    ⟪intPoint v, x⟫ = ∑ i, (v i : ℝ) * (x : Space 6) i := by
  rw [intPoint, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, space_inner_eq_sum]
  rfl

theorem inner_intPoint_cast (u v : Fin 6 → ℤ) (hv : ∑ i, v i = 0) :
    ⟪intPoint u, intPoint v⟫ = ((∑ i, u i * v i : ℤ) : ℝ) := by
  rw [inner_intPoint_left, intPoint_val hv]
  simp only [Int.cast_sum, Int.cast_mul, intAmbient_apply]

theorem inner_ratPoint (u : Fin 6 → ℤ) (p : ℤ × (Fin 6 → ℤ)) (hp : ∑ i, p.2 i = 0) :
    ⟪intPoint u, ratPoint p⟫ = ((∑ i, u i * p.2 i : ℤ) : ℝ) / p.1 := by
  rw [ratPoint, real_inner_smul_right, inner_intPoint_cast u p.2 hp, div_eq_inv_mul]

theorem exists_zeroSum_equiv : Nonempty (ZeroSum ≃ₗᵢ[ℝ] Space 5) := by
  have hf (d : ℕ) (hd : Module.finrank ℝ ZeroSum = d) : Nonempty (ZeroSum ≃ₗᵢ[ℝ] Space d) := by
    subst d
    exact ⟨(stdOrthonormalBasis ℝ ZeroSum).repr⟩
  exact hf 5 dim_zeroSum

end BorsukFormal.SevenCertificate
