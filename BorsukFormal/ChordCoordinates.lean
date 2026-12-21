module

public import BorsukFormal.ChordEstimates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two orthonormal directions used for the active chord. -/
structure ChordAxes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  e : E
  n : E
  e_unit : ‖e‖ = 1
  n_unit : ‖n‖ = 1
  en : ⟪e, n⟫ = 0

namespace ChordAxes

variable (F : ChordAxes E)

def plane : Submodule ℝ E := Submodule.span ℝ {F.e, F.n}

noncomputable abbrev transverse : Submodule ℝ E := F.planeᗮ

theorem mem_transverse {x : E} : x ∈ F.transverse ↔ ⟪F.e, x⟫ = 0 ∧ ⟪F.n, x⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h F.e (Submodule.subset_span (Or.inl rfl)),
      h F.n (Submodule.subset_span (Or.inr rfl))⟩
  · rintro ⟨he, hn⟩ y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    simp [inner_add_left, real_inner_smul_left, he, hn]

private theorem ee : ⟪F.e, F.e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.e_unit]; norm_num

private theorem nn : ⟪F.n, F.n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.n_unit]; norm_num

private theorem ne_inner : ⟪F.n, F.e⟫ = 0 := by rw [real_inner_comm]; exact F.en

/-- The component in the perpendicular complement of the chord plane. -/
noncomputable def project (x : E) : F.transverse :=
  ⟨x - ⟪F.e, x⟫ • F.e - ⟪F.n, x⟫ • F.n, F.mem_transverse.mpr (by
    simp only [inner_sub_right, real_inner_smul_right, F.ee, F.nn, F.en, F.ne_inner,
      mul_one, mul_zero, sub_self, sub_zero, and_self])⟩

theorem continuous_project : Continuous F.project := by
  apply Continuous.subtype_mk
  exact (continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)).sub
    ((continuous_const.inner continuous_id).smul continuous_const)

theorem project_smul (a : ℝ) (x : E) : F.project (a • x) = a • F.project x := by
  apply Subtype.ext
  simp only [project, real_inner_smul_right, Submodule.coe_smul, smul_sub, smul_smul]

theorem project_add (x y : E) : F.project (x + y) = F.project x + F.project y := by
  apply Subtype.ext
  simp only [project, inner_add_right, Submodule.coe_add, add_smul]
  abel

theorem project_coe (w : F.transverse) : F.project w.1 = w := by
  obtain ⟨he, hn⟩ := F.mem_transverse.mp w.2
  apply Subtype.ext
  simp [project, he, hn]

theorem inner_project_left (x : E) (w : F.transverse) :
    ⟪F.project x, w⟫ = ⟪x, (w : E)⟫ := by
  obtain ⟨he, hn⟩ := F.mem_transverse.mp w.2
  change ⟪x - ⟪F.e, x⟫ • F.e - ⟪F.n, x⟫ • F.n, (w : E)⟫ = _
  simp only [inner_sub_left, real_inner_smul_left, he, hn, mul_zero, sub_zero]

noncomputable def coord (m x : E) : ChordPoint F.transverse :=
  ⟨-⟪F.e, x - m⟫, ⟪F.n, x - m⟫, F.project (x - m)⟩

noncomputable def assemble (x : ChordPoint F.transverse) : E :=
  (-x.xi) • F.e + x.z • F.n + x.w.1

theorem assemble_coord (m x : E) : F.assemble (F.coord m x) = x - m := by
  simp only [coord, assemble, project, neg_neg]
  abel

private theorem coord_assemble_zero (x : ChordPoint F.transverse) :
    F.coord 0 (F.assemble x) = x := by
  rcases F.mem_transverse.mp x.w.2 with ⟨he, hn⟩
  have h₁ : ⟪F.e, F.assemble x⟫ = -x.xi := by
    simp only [assemble, inner_add_right, real_inner_smul_right, F.ee, F.en, he,
      mul_one, mul_zero, add_zero]
  have h₂ : ⟪F.n, F.assemble x⟫ = x.z := by
    simp only [assemble, inner_add_right, real_inner_smul_right, F.nn, F.ne_inner, hn,
      mul_one, mul_zero, zero_add, add_zero]
  have hw : F.project (F.assemble x) = x.w := by
    apply Subtype.ext
    change F.assemble x - ⟪F.e, F.assemble x⟫ • F.e - ⟪F.n, F.assemble x⟫ • F.n = _
    rw [h₁, h₂]
    unfold assemble
    abel
  simp only [coord, sub_zero, h₁, h₂, neg_neg, hw]

theorem assemble_inner (x y : ChordPoint F.transverse) :
    ⟪F.assemble x, F.assemble y⟫ = x.xi * y.xi + x.z * y.z + ⟪x.w, y.w⟫ := by
  obtain ⟨hx₁, hx₂⟩ := F.mem_transverse.mp x.w.2
  obtain ⟨hy₁, hy₂⟩ := F.mem_transverse.mp y.w.2
  have hx₁' : ⟪(x.w : E), F.e⟫ = 0 := by rwa [real_inner_comm]
  have hx₂' : ⟪(x.w : E), F.n⟫ = 0 := by rwa [real_inner_comm]
  simp only [assemble, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, F.ee, F.nn, F.en, F.ne_inner, hx₁', hx₂', hy₁, hy₂,
    mul_one, mul_zero, zero_add, add_zero]
  change _ = x.xi * y.xi + x.z * y.z + ⟪(x.w : E), (y.w : E)⟫
  ring

theorem normSq_assemble (x : ChordPoint F.transverse) : ‖F.assemble x‖ ^ 2 = x.normSq := by
  rw [← real_inner_self_eq_norm_sq, F.assemble_inner, real_inner_self_eq_norm_sq,
    ChordPoint.normSq]
  ring

theorem normSq_coord (m x : E) : (F.coord m x).normSq = ‖x - m‖ ^ 2 := by
  rw [← F.normSq_assemble, F.assemble_coord]

theorem distSq_coord (m x y : E) : (F.coord m x).distSq (F.coord m y) = dist x y ^ 2 := by
  let a := F.coord m x
  let b := F.coord m y
  let c : ChordPoint F.transverse := ⟨a.xi - b.xi, a.z - b.z, a.w - b.w⟩
  have hc : F.assemble c = F.assemble a - F.assemble b := by
    simp only [c, assemble, neg_sub, sub_smul, Submodule.coe_sub]
    rw [neg_smul, neg_smul]
    abel
  change c.normSq = _
  rw [← F.normSq_assemble, hc, F.assemble_coord, F.assemble_coord, dist_eq_norm]
  rw [show (x - m) - (y - m) = x - y by abel]

theorem coord_midpoint_sub (m : E) : F.coord m (m - (1 / 2 : ℝ) • F.n) =
    (ChordPoint.leftEndpoint : ChordPoint F.transverse) := by
  have hc : (m - (1 / 2 : ℝ) • F.n) - m = F.assemble ChordPoint.leftEndpoint := by
    simp [assemble, ChordPoint.leftEndpoint, neg_smul]
  have he := F.coord_assemble_zero (ChordPoint.leftEndpoint : ChordPoint F.transverse)
  unfold coord at he ⊢
  simp only [sub_zero] at he
  rwa [hc]

theorem coord_midpoint_add (m : E) : F.coord m (m + (1 / 2 : ℝ) • F.n) =
    (ChordPoint.rightEndpoint : ChordPoint F.transverse) := by
  have hc : (m + (1 / 2 : ℝ) • F.n) - m = F.assemble ChordPoint.rightEndpoint := by
    simp [assemble, ChordPoint.rightEndpoint]
  have he := F.coord_assemble_zero (ChordPoint.rightEndpoint : ChordPoint F.transverse)
  unfold coord at he ⊢
  simp only [sub_zero] at he
  rwa [hc]

theorem continuous_xi (m : E) : Continuous (fun x => (F.coord m x).xi) :=
  (continuous_const.inner (continuous_id.sub continuous_const)).neg

theorem continuous_z (m : E) : Continuous (fun x => (F.coord m x).z) :=
  continuous_const.inner (continuous_id.sub continuous_const)

theorem continuous_w (m : E) : Continuous (fun x => (F.coord m x).w) :=
  F.continuous_project.comp (continuous_id.sub continuous_const)

theorem finrank_transverse [FiniteDimensional ℝ E] :
    Module.finrank ℝ F.transverse = Module.finrank ℝ E - 2 := by
  let v : Fin 2 → E := ![F.e, F.n]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, F.e_unit, F.n_unit, F.en, F.ne_inner]
  have hv_range : Set.range v = {F.e, F.n} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hp : Module.finrank ℝ F.plane = 2 := by
    unfold plane
    rw [← hv_range, finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
  have h := F.plane.finrank_add_finrank_orthogonal
  rw [hp] at h
  change 2 + Module.finrank ℝ F.transverse = Module.finrank ℝ E at h
  omega

end ChordAxes

end BorsukFormal
