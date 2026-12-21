module

public import BorsukFormal.FrameEntropy
public import BorsukFormal.OrthogonalAction

@[expose] public section

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

namespace BorsukFormal

private noncomputable def rotateFrame {d : ℕ} (g : Ortho d) (p : Space d × Space d) : Space d × Space d :=
  (orthoIsometry g p.1, orthoIsometry g p.2)

private theorem rotateFrame_isometry {d : ℕ} (g : Ortho d) : Isometry (rotateFrame g) :=
  (orthoIsometry g).isometry.prodMap (orthoIsometry g).isometry

set_option maxHeartbeats 800000 in
private theorem continuous_rotateFrame {d : ℕ} (p : Space d × Space d) :
    Continuous (fun g : Ortho d => rotateFrame g p) := by
  unfold rotateFrame
  exact (continuous_orthoIsometry_apply p.1).prodMk (continuous_orthoIsometry_apply p.2)

private theorem basis_of_frame {d : ℕ} {a b : Fin d} (hab : a ≠ b) {p : Space d × Space d}
    (hp : IsFrame p) : ∃ B : OrthonormalBasis (Fin d) ℝ (Space d), B a = p.1 ∧ B b = p.2 := by
  let s : Set (Fin d) := {a, b}
  let v (i : Fin d) := if i = a then p.1 else p.2
  have hvₐ : v a = p.1 := ite_eq_left rfl
  have hvᵦ : v b = p.2 := ite_eq_right hab.symm
  have horth : Orthonormal ℝ (s.domRestrict v) := by
    constructor
    · rintro ⟨i, hi⟩
      change i = a ∨ i = b at hi
      rcases hi with rfl | rfl
      · simpa only [domRestrict_apply, hvₐ] using hp.1
      · simpa only [domRestrict_apply, hvᵦ] using hp.2.1
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change i = a ∨ i = b at hi
      change j = a ∨ j = b at hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · simpa only [domRestrict_apply, hvₐ, hvᵦ] using hp.2.2
      · simpa only [domRestrict_apply, hvₐ, hvᵦ, real_inner_comm] using hp.2.2
      · exact (hij rfl).elim
  obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space, finrank_euclideanSpace])
  exact ⟨B, (hB a (Or.inl rfl)).trans hvₐ, (hB b (Or.inr rfl)).trans hvᵦ⟩

private theorem frame_transitive {d : ℕ} (hd : 2 ≤ d) {p q : Space d × Space d}
    (hp : IsFrame p) (hq : IsFrame q) : ∃ g : Ortho d, rotateFrame g p = q := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have hh := congrArg Fin.val h; change 0 = 1 at hh; omega
  obtain ⟨P, hPa, hPb⟩ := basis_of_frame hab hp
  obtain ⟨Q, hQa, hQb⟩ := basis_of_frame hab hq
  obtain ⟨g, hg⟩ := orthoIsometry_surjective (P.repr.trans Q.repr.symm)
  refine ⟨g, Prod.ext ?_ ?_⟩
  · change orthoIsometry g p.1 = q.1
    rw [hg, ← hPa, ← hQa, LinearIsometryEquiv.trans_apply, P.repr_self, Q.repr_symm_single]
  · change orthoIsometry g p.2 = q.2
    rw [hg, ← hPb, ← hQb, LinearIsometryEquiv.trans_apply, P.repr_self, Q.repr_symm_single]

section Haar

variable {d : ℕ} [MeasurableSpace (Ortho d)] [BorelSpace (Ortho d)]
variable (μ : Measure (Ortho d)) [IsHaarMeasure μ]

private noncomputable def hit (p q : Space d × Space d) (r : ℝ) : Set (Ortho d) :=
  (fun g => rotateFrame g p) ⁻¹' closedBall q r

private theorem hit_masses_eq (hd : 2 ≤ d) (p : Space d × Space d) {q q' : Space d × Space d}
    (hq : IsFrame q) (hq' : IsFrame q') (r : ℝ) : μ.real (hit p q r) = μ.real (hit p q' r) := by
  obtain ⟨g, hg⟩ := frame_transitive hd hq hq'
  have he : (fun h : Ortho d => g * h) ⁻¹' hit p q' r = hit p q r := by
    ext h
    change dist (rotateFrame (g * h) p) q' ≤ r ↔ dist (rotateFrame h p) q ≤ r
    rw [← hg, show rotateFrame (g * h) p = rotateFrame g (rotateFrame h p) by
      simp only [rotateFrame, orthoIsometry_mul], (rotateFrame_isometry g).dist_eq]
  rw [← he, measureReal_def, measureReal_def, measure_preimage_mul]

private theorem hit_bound (hd : 2 ≤ d) (p : Space d × Space d) {q : Space d × Space d}
    (hq : IsFrame q) {r : ℝ} (hr : 0 < r) :
    μ.real (hit p q r) ≤ μ.real univ * (4 * r) ^ (d + (d - 1)) / (2 * r) ^ 2 := by
  let : MeasurableSpace (Space d) := borel _
  let : BorelSpace (Space d) := ⟨rfl⟩
  let ν : Measure (Space d) := addHaar
  obtain ⟨T, fT, hT, hsep, hsize⟩ := exists_separated_frames ν hd
    (by simp [Space, finrank_euclideanSpace]) (r := 2 * r) (by positivity)
  let := fT
  have hdis : Pairwise (fun (i j : T) => Disjoint (hit p i.1 r) (hit p j.1 r)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun g hgi hgj => ?_
    have hi : dist (rotateFrame g p) i.1 ≤ r := hgi
    have hj : dist (rotateFrame g p) j.1 ≤ r := hgj
    apply (not_le_of_gt (hsep hij))
    calc
      _ ≤ dist i.1 (rotateFrame g p) + dist (rotateFrame g p) j.1 := dist_triangle _ _ _
      _ ≤ r + r := add_le_add (by rwa [dist_comm]) hj
      _ = 2 * r := (two_mul r).symm
  have hmeas (i : T) : MeasurableSet (hit p i.1 r) :=
    measurableSet_closedBall.preimage (continuous_rotateFrame p).measurable
  have hsum := measureReal_mono (μ := μ) (subset_univ (⋃ i : T, hit p i.1 r))
  rw [measureReal_iUnion_fintype hdis hmeas] at hsum
  simp_rw [hit_masses_eq μ hd p (hT _ (Subtype.property _)) hq r, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ] at hsum
  have hb : (2 * r) ^ 2 * μ.real (hit p q r) ≤
      ((Fintype.card T : ℝ) * (2 * (2 * r)) ^ (d + (d - 1))) * μ.real (hit p q r) :=
    mul_le_mul_of_nonneg_right hsize measureReal_nonneg
  apply (le_div_iff₀ (by positivity : 0 < (2 * r) ^ 2)).2
  have hc := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (2 * (2 * r)) ^ (d + (d - 1)))
  rw [show 2 * (2 * r) = 4 * r by ring] at hb hc
  nlinarith only [hb, hc]

private noncomputable def badRotations (W W' : Set (Space d × Space d)) : Set (Ortho d) :=
  {g | ∃ p ∈ W, rotateFrame g p ∈ W'}

private theorem badRotations_null (hd : 2 ≤ d) {W W' : Set (Space d × Space d)}
    (hW : IsCompact W) (hW' : IsCompact W') (hf : ∀ p ∈ W, IsFrame p)
    (hf' : ∀ p ∈ W', IsFrame p) (hm : ∀ p ∈ W, ∀ q ∈ W, 0 ≤ ⟪p.1, q.2⟫)
    (hm' : ∀ p ∈ W', ∀ q ∈ W', 0 ≤ ⟪p.1, q.2⟫) : μ.real (badRotations W W') = 0 := by
  classical
  let C : ℝ := (10 ^ d) ^ 2 * 8 ^ (d + (d - 1)) / 16 * μ.real univ
  have hestimate (N : ℕ) (hN : 0 < N) : μ.real (badRotations W W') ≤ C / (N : ℝ) := by
    let : MeasurableSpace (Space d) := borel _
    let : BorelSpace (Space d) := ⟨rfl⟩
    let ν : Measure (Space d) := addHaar
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space, finrank_euclideanSpace]
    have hk : 2 ≤ Module.finrank ℝ (Space d) := by rwa [hdim]
    obtain ⟨T, fT, hsub, hcov, hcard⟩ := compatible_frame_net ν W hW hf hm hk hN
    obtain ⟨T', fT', hsub', hcov', hcard'⟩ := compatible_frame_net ν W' hW' hf' hm' hk hN
    let := fT
    let := fT'
    rw [hdim] at hcard hcard'
    let r : ℝ := 2 / (N : ℝ)
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have hr : 0 < r := by dsimp [r]; positivity
    let H (i : T × T') := hit i.1.1 i.2.1 r
    have hi : badRotations W W' ⊆ ⋃ i, H i := by
      rintro g ⟨p, hp, hgp⟩
      obtain ⟨i, hi⟩ := hcov p hp
      obtain ⟨i', hi'⟩ := hcov' (rotateFrame g p) hgp
      refine mem_iUnion.mpr ⟨(i, i'), ?_⟩
      have hdist := dist_triangle (rotateFrame g i.1) (rotateFrame g p) i'.1
      rw [(rotateFrame_isometry g).dist_eq, dist_comm i.1] at hdist
      change dist (rotateFrame g i.1) i'.1 ≤ r
      exact hdist.trans ((add_le_add hi hi').trans_eq (by dsimp only [r]; ring))
    have hvol := (measureReal_mono (μ := μ) hi).trans (measureReal_iUnion_fintype_le H)
    let B := μ.real univ * (4 * r) ^ (d + (d - 1)) / (2 * r) ^ 2
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hterm (i : T × T') : μ.real (H i) ≤ B := hit_bound μ hd _ (hf' _ (hsub' i.2.2)) hr
    have hsum := hvol.trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul] at hsum
    have hmax := mul_le_mul hcard hcard' (by positivity) (by positivity)
    refine hsum.trans ((mul_le_mul_of_nonneg_right hmax hB).trans_eq ?_)
    have hpower : d + (d - 1) = (d - 2) + (d - 2) + 2 + 1 := by omega
    dsimp [B, r, C]
    rw [show (4 : ℝ) * (2 / ↑N) = 8 / ↑N by ring,
      show (2 : ℝ) * (2 / ↑N) = 4 / ↑N by ring, div_pow, div_pow,
      hpower, pow_add (↑N : ℝ) ((d - 2) + (d - 2) + 2) 1, pow_one,
      pow_add (↑N : ℝ) ((d - 2) + (d - 2)) 2, pow_add (↑N : ℝ) (d - 2) (d - 2)]
    field_simp
    ring
  apply le_antisymm _ measureReal_nonneg
  by_contra! h
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C / μ.real (badRotations W W')))
  have hn : 0 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hh := (div_lt_iff₀ h).1 ((le_max_right _ _).trans_lt hN)
  exact ((div_lt_iff₀ hn).2 (by simpa only [mul_comm] using hh)).not_ge
    (hestimate N (by exact_mod_cast hn))

end Haar

/-- An orthogonal map can simultaneously avoid finitely many coincidences between compact
families of orthonormal pairs, provided each family has nonnegative mixed inner products. -/
theorem exists_avoiding_rotation {d : ℕ} (hd : 2 ≤ d) {ι : Type*} [Fintype ι]
    (W W' : ι → Set (Space d × Space d)) (hW : ∀ i, IsCompact (W i)) (hW' : ∀ i, IsCompact (W' i))
    (hf : ∀ i p, p ∈ W i → IsFrame p) (hf' : ∀ i p, p ∈ W' i → IsFrame p)
    (hm : ∀ i, ∀ p ∈ W i, ∀ q ∈ W i, 0 ≤ ⟪p.1, q.2⟫)
    (hm' : ∀ i, ∀ p ∈ W' i, ∀ q ∈ W' i, 0 ≤ ⟪p.1, q.2⟫)
    {O : Set (Ortho d)} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ g ∈ O, ∀ i p, p ∈ W i → (orthoIsometry g p.1, orthoIsometry g p.2) ∉ W' i := by
  let : MeasurableSpace (Ortho d) := borel _
  let : BorelSpace (Ortho d) := ⟨rfl⟩
  let μ : Measure (Ortho d) := haar
  have h := measureReal_iUnion_fintype_le (μ := μ) (fun i => badRotations (W i) (W' i))
  simp_rw [badRotations_null μ hd (hW _) (hW' _) (hf _) (hf' _) (hm _) (hm' _),
    Finset.sum_const_zero] at h
  have hO : 0 < μ.real O := ENNReal.toReal_pos (ho.measure_pos μ hne).ne' (measure_ne_top _ _)
  have hex : (O \ ⋃ i, badRotations (W i) (W' i)).Nonempty := by
    by_contra! he
    have hsub : O ⊆ ⋃ i, badRotations (W i) (W' i) := by
      intro g hg
      by_contra hb
      have hmem : g ∈ O \ ⋃ i, badRotations (W i) (W' i) := ⟨hg, hb⟩
      rw [he] at hmem
      exact hmem.elim
    exact hO.not_ge ((measureReal_mono (μ := μ) hsub).trans h)
  obtain ⟨g, hg, hbad⟩ := hex
  exact ⟨g, hg, fun i p hp hp' => hbad (mem_iUnion.mpr ⟨i, p, hp, hp'⟩)⟩

private def framePairs {d : ℕ} (U V : Set (Space d)) : Set (Space d × Space d) :=
  {p | IsFrame p} ∩ (closure U ×ˢ closure V)

private theorem isCompact_framePairs {d : ℕ} (U V : Set (Space d)) :
    IsCompact (framePairs U V) := isCompact_frames.inter_right
  (isClosed_closure.prod isClosed_closure)

private theorem mixed_nonneg_closure {d : ℕ} {U V : Set (Space d)}
    (h : ∀ u ∈ U, ∀ v ∈ V, 0 ≤ ⟪u, v⟫) : ∀ u ∈ closure U, ∀ v ∈ closure V, 0 ≤ ⟪u, v⟫ := by
  have hu₀ (v : Space d) (hv : v ∈ V) : ∀ u ∈ closure U, 0 ≤ ⟪u, v⟫ := by
    have hc : Continuous fun u : Space d => ⟪u, v⟫ := continuous_id.inner continuous_const
    exact closure_minimal (fun u hu => h u hu v hv) (isClosed_le continuous_const hc)
  intro u hu
  have hc : Continuous fun v : Space d => ⟪u, v⟫ := continuous_const.inner continuous_id
  exact closure_minimal (fun v hv => hu₀ v hv u hu) (isClosed_le continuous_const hc)

/-- Lemma 2 of the proof, in its form for finitely many direction families and direction blocks.
The orthogonal action can be chosen in any prescribed nonempty open set of matrices. -/
theorem exists_rotation_avoiding_orthogonal_pairs {d : ℕ} (hd : 2 ≤ d)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (U V : ι → Set (Space d)) (D : κ → Set (Space d))
    (hUV : ∀ i, ∀ u ∈ U i, ∀ v ∈ V i, 0 ≤ ⟪u, v⟫)
    (hD : ∀ j, ∀ u ∈ D j, ∀ v ∈ D j, 0 ≤ ⟪u, v⟫)
    {O : Set (Ortho d)} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ g ∈ O, ∀ i j u, u ∈ U i → ∀ v ∈ V i, IsFrame (u, v) →
      ¬(orthoIsometry g u ∈ D j ∧ orthoIsometry g v ∈ D j) := by
  obtain ⟨g, hg, h⟩ := exists_avoiding_rotation hd
    (fun ij : ι × κ => framePairs (U ij.1) (V ij.1))
    (fun ij : ι × κ => framePairs (D ij.2) (D ij.2))
    (fun _ => isCompact_framePairs _ _) (fun _ => isCompact_framePairs _ _)
    (fun _ _ hp => hp.1) (fun _ _ hp => hp.1)
    (fun ij p hp q hq => mixed_nonneg_closure (hUV ij.1) p.1 hp.2.1 q.2 hq.2.2)
    (fun ij p hp q hq => mixed_nonneg_closure (hD ij.2) p.1 hp.2.1 q.2 hq.2.2) ho hne
  refine ⟨g, hg, fun i j u hu v hv hf hh => h (i, j) (u, v) ?_ ?_⟩
  · exact ⟨hf, subset_closure hu, subset_closure hv⟩
  · refine ⟨?_, subset_closure hh.1, subset_closure hh.2⟩
    exact ⟨((orthoIsometry g).norm_map u).trans hf.1, ((orthoIsometry g).norm_map v).trans hf.2.1,
      ((orthoIsometry g).inner_map_map u v).trans hf.2.2⟩

end BorsukFormal
