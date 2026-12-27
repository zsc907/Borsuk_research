module

public import BorsukFormal.Cospherical.ClosedQuadrantsGeometry

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.ChordSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : Chord E} {K : Set E} (S : ChordSphere C K)

def secantGraph (C : Chord E) (K : Set E) : Set (E × E) :=
  (fun x => (x, unitDisplacement C.left x)) '' (K \ {C.left})

theorem mem_pureLimitDirections_iff {u : C.axes.transverse} :
    u ∈ C.pureLimitDirections K ↔ (C.left, u.1) ∈ closure (secantGraph C K) := by
  constructor
  · rintro ⟨x, hx, hxp, hxu⟩
    exact mem_closure_of_tendsto (hxp.prodMk_nhds hxu)
      (Eventually.of_forall fun n => ⟨x n, ⟨(hx n).1, (hx n).2⟩, rfl⟩)
  · intro h
    obtain ⟨seq, hs, hlim⟩ := mem_closure_iff_seq_limit.mp h
    choose x hx heq using hs
    have hX := ((continuous_fst.tendsto (C.left, u.1)).comp hlim).congr
      (fun n => congrArg Prod.fst (heq n).symm)
    have hV := ((continuous_snd.tendsto (C.left, u.1)).comp hlim).congr
      (fun n => congrArg Prod.snd (heq n).symm)
    exact ⟨x, fun n => ⟨(hx n).1, (hx n).2⟩, hX, hV⟩

theorem isClosed_pureLimitDirections : IsClosed (C.pureLimitDirections K) := by
  convert (isClosed_closure (s := secantGraph C K)).preimage
    (continuous_const.prodMk continuous_subtype_val :
      Continuous (fun u : C.axes.transverse => (C.left, u.1))) using 1
  ext u
  exact mem_pureLimitDirections_iff

theorem norm_pureLimitDirection {u : C.axes.transverse} (hu : u ∈ C.pureLimitDirections K) :
    ‖u‖ = 1 := by
  obtain ⟨x, hx, _, hv⟩ := hu
  exact tendsto_nhds_unique hv.norm (tendsto_const_nhds.congr
    (fun n => (norm_unitDisplacement (hx n).2).symm))

theorem isCompact_pureLimitDirections [ProperSpace E] : IsCompact (C.pureLimitDirections K) := by
  refine (isCompact_sphere (0 : C.axes.transverse) 1).of_isClosed_subset
    isClosed_pureLimitDirections ?_
  intro u hu
  simpa only [mem_sphere, dist_zero_right] using norm_pureLimitDirection hu

theorem isCompact_closed_projectedDirections [ProperSpace E] (D : Set E) :
    IsCompact (closure (C.projectedDirections D)) := by
  refine (isCompact_sphere (0 : C.axes.transverse) 1).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_sphere)
  intro u hu
  simpa only [mem_sphere, dist_zero_right] using C.norm_projectedDirection hu

include S

/-- The limiting secant along the sphere is orthogonal to the radius at the marked point. -/
theorem displacement_limit_tangent {v : E} {X : ℕ → E}
    (hx : ∀ n, X n ∈ K ∧ X n ≠ C.left) (hX : Tendsto X atTop (𝓝 C.left))
    (hv : Tendsto (fun n => unitDisplacement C.left (X n)) atTop (𝓝 v)) :
    ⟪C.left, v⟫ = 0 := by
  have hd : ∀ n, 2 * ⟪C.left, unitDisplacement C.left (X n)⟫ = -‖X n - C.left‖ := by
    intro n
    have he : ‖C.left + (X n - C.left)‖ ^ 2 = ‖C.left‖ ^ 2 := by
      rw [show C.left + (X n - C.left) = X n by abel, S.norm_sq _ (hx n).1,
        S.norm_sq _ S.left_mem]
    rw [norm_add_sq_real] at he
    have hn := (norm_pos_iff.mpr (sub_ne_zero.mpr (hx n).2)).ne'
    rw [unitDisplacement, real_inner_smul_right]
    field_simp
    nlinarith only [he]
  have h₁ : Tendsto (fun n => 2 * ⟪C.left, unitDisplacement C.left (X n)⟫)
      atTop (𝓝 (2 * ⟪C.left, v⟫)) := tendsto_const_nhds.mul (tendsto_const_nhds.inner hv)
  have h₂ : Tendsto (fun n => -‖X n - C.left‖) atTop (𝓝 (0 : ℝ)) := by
    have hc : Tendsto (fun _ : ℕ => C.left) atTop (𝓝 C.left) := tendsto_const_nhds
    simpa only [sub_self, norm_zero, neg_zero] using ((hX.sub hc).norm.neg)
  have h := tendsto_nhds_unique (h₁.congr fun n => hd n) h₂
  linarith only [h]

theorem tangent_components {v : E} (hv : ⟪C.left, v⟫ = 0) :
    ⟪C.axes.n, v⟫ = 2*C.β*⟪C.axes.e, v⟫ := by
  have hp : C.left = C.β • C.axes.e - (1/2 : ℝ) • C.axes.n := by
    simp [Chord.left, Chord.midpoint, S.midpoint_height]
  rw [hp, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hv
  linarith only [hv]

theorem transverse_of_tangent_right {v : E} (hv : ⟪C.left, v⟫ = 0)
    (hn : ⟪v, C.right - C.left⟫ = 0) : v ∈ C.axes.transverse := by
  rw [C.right_sub_left, real_inner_comm] at hn
  have hc := S.tangent_components hv
  rw [hn] at hc
  exact C.axes.mem_transverse.mpr ⟨(mul_eq_zero.mp hc.symm).resolve_left (mul_ne_zero (by norm_num) S.beta_pos.ne'), hn⟩

theorem transverse_of_tangent_axis {v z : E} (hz : z ∈ axisNeighbors C K)
    (hv : ⟪C.left, v⟫ = 0) (hn : ⟪v, z - C.left⟫ = 0) : v ∈ C.axes.transverse := by
  let a := (C.coord z).z + 1/2
  let h := (C.coord z).xi
  have hdelta : z - C.left = a • C.axes.n - h • C.axes.e := by
    rw [← neg_sub, C.left_sub_coord, show (C.coord z).w = 0 from hz.1.2,
      Submodule.coe_zero, sub_zero, neg_sub]
  rw [hdelta, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    show ⟪v, C.axes.n⟫ = ⟪C.axes.n, v⟫ from real_inner_comm _ _,
    show ⟪v, C.axes.e⟫ = ⟪C.axes.e, v⟫ from real_inner_comm _ _, S.tangent_components hv] at hn
  obtain ⟨hz', hh'⟩ := S.axis_neighbor_coords hz
  have hcoeff : a * (2*C.β) - h = -2*C.β := by
    dsimp [a, h]
    rw [hz']
    nlinarith only [hh']
  have hz₀ : (a * (2*C.β) - h) * ⟪C.axes.e, v⟫ = 0 := by
    nlinarith only [hn]
  rw [hcoeff] at hz₀
  have hv₀ := (mul_eq_zero.mp hz₀).resolve_left (by linarith only [S.beta_pos])
  exact C.axes.mem_transverse.mpr ⟨hv₀, by rw [S.tangent_components hv, hv₀, mul_zero]⟩

theorem transverse_of_equator_secants {v : E} {X : ℕ → E}
    (hx : ∀ n, X n ∈ equator C K ∧ X n ≠ C.left) (hX : Tendsto X atTop (𝓝 C.left))
    (hv : Tendsto (fun n => unitDisplacement C.left (X n)) atTop (𝓝 v)) :
    v ∈ C.axes.transverse := by
  have hh (n : ℕ) : ⟪C.axes.e, unitDisplacement C.left (X n)⟫ = 0 := by
    rw [unitDisplacement, real_inner_smul_right, C.inner_delta_e,
      show (C.coord (X n)).xi = 0 from (hx n).1.2, neg_zero, mul_zero]
  have he := tendsto_nhds_unique (tendsto_const_nhds.inner hv)
    (tendsto_const_nhds.congr fun n => (hh n).symm)
  have ht := S.displacement_limit_tangent (fun n => ⟨(hx n).1.1, (hx n).2⟩) hX hv
  exact C.axes.mem_transverse.mpr ⟨he, by rw [S.tangent_components ht, he, mul_zero]⟩

omit S in
theorem limit_mem_cone {N : ℕ} (D : AcuteConeCover C.axes.transverse N) (i : Fin N)
    {X : ℕ → E} {v : E} (hV : v ∈ C.axes.transverse)
    (hv : Tendsto (fun n => unitDisplacement C.left (X n)) atTop (𝓝 v))
    (hX : ∀ n, (C.coord (X n)).w ∈ D.cone i) : (⟨v, hV⟩ : C.axes.transverse) ∈ D.cone i := by
  have hproj := (C.axes.continuous_project.tendsto v).comp hv
  rw [show C.axes.project v = ⟨v, hV⟩ from C.axes.project_coe ⟨v, hV⟩] at hproj
  exact (D.closed i).mem_of_tendsto hproj (Eventually.of_forall fun n => by
    change C.axes.project (unitDisplacement C.left (X n)) ∈ D.cone i
    rw [C.project_unitDisplacement]
    exact D.smul_mem i (by positivity) (hX n))

end BorsukFormal.Cospherical.ChordSphere
