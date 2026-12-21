module

public import BorsukFormal.CenterSelection
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section

open Set Metric Bornology MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal NNReal

namespace BorsukFormal

/-- A totally bounded set admits a finite separated net at every positive scale. -/
theorem exists_separated_net {X : Type*} [MetricSpace X] {A : Set X} (hA : TotallyBounded A)
    {r : ℝ} (hr : 0 < r) : ∃ (T : Set X) (_ : Fintype T), T ⊆ A ∧
      (∀ x ∈ A, ∃ i : T, dist x i.1 ≤ r) ∧
      Pairwise (fun (i j : T) => r < dist i.1 j.1) := by
  classical
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : ε ≠ 0 := by intro h; exact hr.ne' (congrArg NNReal.toReal h)
  obtain ⟨S, _, hS, hc⟩ := exists_finite_isCover_of_totallyBounded
    (s := A) (div_ne_zero hε (by norm_num : (2 : ℝ≥0) ≠ 0)) hA
  have hp := packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)] at hp
  have hp' : packingNumber ε A ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hS) (hp.trans hc.externalCoveringNumber_le_encard)
  let T := maximalSeparatedSet ε A
  have hT : T.Finite := Set.encard_ne_top_iff.mp (by rwa [encard_maximalSeparatedSet hp'])
  refine ⟨T, hT.fintype, maximalSeparatedSet_subset, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hp' hx
    change edist x y ≤ (ε : ℝ≥0∞) at hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hxy
    exact ⟨⟨y, hy⟩, (ENNReal.ofReal_le_ofReal_iff hr.le).1 hxy⟩
  · intro i j hij
    have hsep := isSeparated_maximalSeparatedSet i.2 j.2 (Subtype.coe_injective.ne hij)
    change (ε : ℝ≥0∞) < edist i.1 j.1 at hsep
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).1 hsep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem scaled_sub_sq (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖r • x - s • y‖ ^ 2 = (r - s) ^ 2 + r * s * ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, hx, hy, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs,
    real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real, hx, hy]
  ring

/-- Two independent positive weights replace the angle and radius parameters in the packing
estimate for the exceptional orthogonal pairs. -/
theorem weightedFrame_dist_sq_ge {u v u' v' : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1)
    (h : ⟪u, v⟫ = 0) (h' : ⟪u', v'⟫ = 0) (h₁ : 0 ≤ ⟪u, v'⟫) (h₂ : 0 ≤ ⟪u', v⟫)
    {r s r' s' : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 0 ≤ r') (hs' : 0 ≤ s') :
    (r - r') ^ 2 + (s - s') ^ 2 + r * r' * ‖u - u'‖ ^ 2 + s * s' * ‖v - v'‖ ^ 2 ≤
      ‖(r • u - s • v) - (r' • u' - s' • v')‖ ^ 2 := by
  let A := r • u - r' • u'
  let B := s • v - s' • v'
  have hab : ⟪A, B⟫ ≤ 0 := by
    dsimp [A, B]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h, h', mul_zero, sub_zero, zero_sub]
    have ha : 0 ≤ r * (s' * ⟪u, v'⟫) := by positivity
    have hb : 0 ≤ r' * (s * ⟪u', v⟫) := by positivity
    linarith
  rw [show (r • u - s • v) - (r' • u' - s' • v') = A - B by dsimp [A, B]; abel]
  conv_rhs => rw [norm_sub_sq_real]
  have ha : ‖A‖ ^ 2 = (r - r') ^ 2 + r * r' * ‖u - u'‖ ^ 2 :=
    scaled_sub_sq u u' hu hu' hr hr'
  have hb : ‖B‖ ^ 2 = (s - s') ^ 2 + s * s' * ‖v - v'‖ ^ 2 :=
    scaled_sub_sq v v' hv hv' hs hs'
  linarith

section Volume

variable [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

omit [ProperSpace E] in
private theorem real_ball_eq (x : E) {r : ℝ} (hr : 0 < r) :
    μ.real (ball x r) = r ^ Module.finrank ℝ E * μ.real (ball 0 1) := by
  rw [measureReal_def, addHaar_ball_of_pos μ x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem unit_ball_real_pos : 0 < μ.real (ball (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos μ ⟨0, mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne

include μ

/-- Ambient volume bounds the cardinality of a finite separated family in a ball. -/
theorem ambient_packing_bound {ι : Type*} [Fintype ι] (x : ι → E) {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hball : ∀ i, ‖x i‖ ≤ R)
    (hsep : Pairwise fun i j => 2 * r ≤ dist (x i) (x j)) :
    (Fintype.card ι : ℝ) * r ^ Module.finrank ℝ E ≤ (R + r) ^ Module.finrank ℝ E := by
  let B : ι → Set E := fun i => ball (x i) r
  have hdis : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun y hyi hyj => ?_
    have ha : dist (x i) y < r := by rw [dist_comm]; exact hyi
    have hb : dist y (x j) < r := hyj
    linarith [dist_triangle (x i) y (x j), hsep hij]
  have hinc : ⋃ i, B i ⊆ ball (0 : E) (R + r) := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hi' : dist y (x i) < r := hi
    have hd := dist_triangle y (x i) 0
    simp only [dist_zero_right] at hd
    rw [mem_ball, dist_zero_right]
    linarith [hball i]
  have hvol := measureReal_mono (μ := μ) hinc measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne)] at hvol
  simp_rw [B, real_ball_eq μ _ hr, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [real_ball_eq μ _ (by positivity : 0 < R + r)] at hvol
  exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hvol) (unit_ball_real_pos μ)

/-- A finite `r`-net on the unit sphere covers the adjacent radial shell with `2*r` balls. -/
theorem sphere_cover_lower_bound [Nontrivial E] {ι : Type*} [Fintype ι] (x : ι → E) {r : ℝ}
    (hr : 0 < r) (hcov : ∀ y : E, ‖y‖ = 1 → ∃ i, dist y (x i) ≤ r) :
    r ≤ (Fintype.card ι : ℝ) * (2 * r) ^ Module.finrank ℝ E := by
  let shell := ball (0 : E) (1 + r) \ ball (0 : E) 1
  have hinc : shell ⊆ ⋃ i, ball (x i) (2 * r) := by
    intro y hy
    have hyn : 1 ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
    have hylt : ‖y‖ < 1 + r := by simpa [mem_ball, dist_zero_right] using hy.1
    have hypos : 0 < ‖y‖ := zero_lt_one.trans_le hyn
    let u := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos), inv_mul_cancel₀ hypos.ne']
    obtain ⟨i, hi⟩ := hcov u hu
    have hyd : dist y u < r := by
      have hyu : ‖y‖ • u = y := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
      rw [dist_eq_norm, show y - u = (‖y‖ - 1) • u by rw [sub_smul, one_smul, hyu],
        norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hyn), hu, mul_one]
      linarith
    exact mem_iUnion.mpr ⟨i, (dist_triangle y u (x i)).trans_lt (by linarith)⟩
  have hfinite : μ (⋃ i, ball (x i) (2 * r)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_iUnion_le _)
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 (fun _ _ => measure_ball_lt_top.ne)
  have htotal := (measureReal_mono (μ := μ) hinc hfinite).trans
    (measureReal_iUnion_fintype_le (μ := μ) (fun i => ball (x i) (2 * r)))
  have hball : ball (0 : E) 1 ⊆ ball 0 (1 + r) := ball_subset_ball (by linarith)
  change μ.real (ball (0 : E) (1 + r) \ ball 0 1) ≤ _ at htotal
  rw [measureReal_sdiff hball measurableSet_ball measure_ball_lt_top.ne] at htotal
  rw [real_ball_eq μ _ (by positivity : 0 < 1 + r)] at htotal
  simp_rw [real_ball_eq μ _ (by positivity : 0 < 2 * r), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at htotal
  have hpow : 1 + r ≤ (1 + r) ^ Module.finrank ℝ E :=
    le_self_pow₀ (by linarith) (Module.finrank_pos (R := ℝ) (M := E)).ne'
  apply le_of_mul_le_mul_right _ (unit_ball_real_pos μ)
  nlinarith [mul_le_mul_of_nonneg_right hpow (unit_ball_real_pos μ).le]

end Volume

end BorsukFormal

end

@[expose] public section

open Set Metric Bornology MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An ordered orthonormal pair, in the product metric. -/
def IsFrame (p : E × E) : Prop := ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0

theorem isCompact_frames [ProperSpace E] : IsCompact {p : E × E | IsFrame p} := by
  apply (isCompact_closedBall (0 : E × E) 1).of_isClosed_subset
  · exact (isClosed_eq continuous_fst.norm continuous_const).inter
      ((isClosed_eq continuous_snd.norm continuous_const).inter
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))
  · intro p hp
    obtain ⟨hp₁, hp₂, _⟩ := hp
    simp [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, hp₁, hp₂]

section Entropy

variable [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

private theorem fin_grid_sep {N : ℕ} (hN : 0 < N) {a b : Fin N} (hab : a ≠ b) :
    (1 / (N : ℝ)) ^ 2 ≤ ((1 + (a.val : ℝ) / N) - (1 + (b.val : ℝ) / N)) ^ 2 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdiff : 1 ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
    have hv : a.val ≠ b.val := Fin.val_injective.ne hab
    rcases lt_or_gt_of_ne hv with h | h
    · have hb : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have ha : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hh := div_le_div_of_nonneg_right hdiff hNr.le
  rw [← abs_of_pos hNr, ← abs_div, sub_div] at hh
  have hh' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / |(N : ℝ)|) hh 2
  rw [sq_abs, abs_of_pos hNr] at hh'
  convert hh' using 2
  ring

include μ

/-- A separated orthonormal frame family with all mixed inner products nonnegative has at
most `10^k * N^(k-2)` members at separation `1/N`. -/
theorem compatible_frame_packing {ι : Type*} [Fintype ι] (p : ι → E × E)
    (hframe : ∀ i, IsFrame (p i)) (hmixed : ∀ i j, 0 ≤ ⟪(p i).1, (p j).2⟫)
    (hk : 2 ≤ Module.finrank ℝ E) {N : ℕ} (hN : 0 < N)
    (hsep : Pairwise (fun i j => 1 / (N : ℝ) ≤ dist (p i) (p j))) :
    (Fintype.card ι : ℝ) ≤ 10 ^ Module.finrank ℝ E * (N : ℝ) ^ (Module.finrank ℝ E - 2) := by
  let r (a : Fin N) : ℝ := 1 + (a.val : ℝ) / N
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr₁ (a : Fin N) : 1 ≤ r a := le_add_of_nonneg_right (by positivity)
  have hr₀ (a : Fin N) : 0 ≤ r a := zero_le_one.trans (hr₁ a)
  have hr₂ (a : Fin N) : r a ≤ 2 := by
    have h := (div_le_one hn).2 (by exact_mod_cast a.isLt.le : (a.val : ℝ) ≤ N)
    dsimp [r]
    linarith
  let x (i : ι × Fin N × Fin N) : E := r i.2.1 • (p i.1).1 - r i.2.2 • (p i.1).2
  have hball (i : ι × Fin N × Fin N) : ‖x i‖ ≤ 4 := by
    dsimp [x]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, (hframe i.1).1, (hframe i.1).2.1, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hr₀ _), abs_of_nonneg (hr₀ _)]
    linarith [hr₂ i.2.1, hr₂ i.2.2]
  have hdist : Pairwise (fun i j => 1 / (N : ℝ) ≤ dist (x i) (x j)) := by
    intro i j hij
    have h := weightedFrame_dist_sq_ge (hframe i.1).1 (hframe i.1).2.1
      (hframe j.1).1 (hframe j.1).2.1 (hframe i.1).2.2 (hframe j.1).2.2
      (hmixed i.1 j.1) (hmixed j.1 i.1) (hr₀ i.2.1) (hr₀ i.2.2) (hr₀ j.2.1) (hr₀ j.2.2)
    change _ ≤ ‖x i - x j‖ ^ 2 at h
    rw [dist_eq_norm]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    have hj₁ : 1 ≤ r i.2.1 * r j.2.1 := one_le_mul_of_one_le_of_one_le (hr₁ _) (hr₁ _)
    have hj₂ : 1 ≤ r i.2.2 * r j.2.2 := one_le_mul_of_one_le_of_one_le (hr₁ _) (hr₁ _)
    have hmono {b : ℝ} (hb : 1 ≤ b) (t : ℝ) : t ^ 2 ≤ b * t ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (sq_nonneg t)
    have hx₁ := hmono hj₁ ‖(p i.1).1 - (p j.1).1‖
    have hx₂ := hmono hj₂ ‖(p i.1).2 - (p j.1).2‖
    have hz₁ := sq_nonneg (r i.2.1 - r j.2.1)
    have hz₂ := sq_nonneg (r i.2.2 - r j.2.2)
    by_cases he : i.1 = j.1
    · by_cases he' : i.2.1 = j.2.1
      · have hne : i.2.2 ≠ j.2.2 := fun he'' => hij (Prod.ext he (Prod.ext he' he''))
        have hG := fin_grid_sep hN hne
        change (1 / (N : ℝ)) ^ 2 ≤ (r i.2.2 - r j.2.2) ^ 2 at hG
        linarith [sq_nonneg ‖(p i.1).1 - (p j.1).1‖, sq_nonneg ‖(p i.1).2 - (p j.1).2‖]
      · have hG := fin_grid_sep hN he'
        change (1 / (N : ℝ)) ^ 2 ≤ (r i.2.1 - r j.2.1) ^ 2 at hG
        linarith [sq_nonneg ‖(p i.1).1 - (p j.1).1‖, sq_nonneg ‖(p i.1).2 - (p j.1).2‖]
    · have hD := hsep he
      change 1 / (N : ℝ) ≤ dist (p i.1) (p j.1) at hD
      rw [Prod.dist_eq, le_max_iff] at hD
      rcases hD with hD | hD
      · rw [dist_eq_norm] at hD
        have := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (N : ℝ)) hD 2
        linarith [sq_nonneg ‖(p i.1).2 - (p j.1).2‖]
      · rw [dist_eq_norm] at hD
        have := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (N : ℝ)) hD 2
        linarith [sq_nonneg ‖(p i.1).1 - (p j.1).1‖]
  have hp := ambient_packing_bound μ x (r := 1 / (2 * (N : ℝ))) (R := 4)
    (by positivity) (by norm_num) hball (by
      intro i j hij
      convert hdist hij using 1
      ring)
  let k := Module.finrank ℝ E
  change _ * (1 / (2 * (N : ℝ))) ^ k ≤ (4 + 1 / (2 * (N : ℝ))) ^ k at hp
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hp
  have hR : 4 + 1 / (2 * (N : ℝ)) ≤ 5 := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hq := (div_le_one (by positivity : 0 < 2 * (N : ℝ))).2 (by linarith : 1 ≤ 2 * (N : ℝ))
    linarith
  have h := hp.trans (pow_le_pow_left₀ (by positivity) hR k)
  rw [div_pow, one_pow, one_div, ← div_eq_mul_inv] at h
  have h := (div_le_iff₀ (by positivity : 0 < (2 * (N : ℝ)) ^ k)).1 h
  have hkn : k - 2 + 2 = k := Nat.sub_add_cancel hk
  have hpow : (N : ℝ) ^ k = (N : ℝ) ^ (k - 2) * (N : ℝ) ^ 2 := by
    rw [← pow_add, hkn]
  have h' : (Fintype.card ι : ℝ) * (N : ℝ) ^ 2 ≤
      (10 ^ k * (N : ℝ) ^ (k - 2)) * (N : ℝ) ^ 2 := by
    calc
      _ = (Fintype.card ι : ℝ) * ((N : ℝ) * N) := by rw [pow_two]
      _ ≤ 5 ^ k * (2 * (N : ℝ)) ^ k := h
      _ = _ := by rw [mul_pow (2 : ℝ), hpow, ← mul_assoc, ← mul_pow, mul_assoc]; norm_num
  exact le_of_mul_le_mul_right h' (by positivity)

/-- The compatible frames have small finite nets at every inverse-integer scale. -/
theorem compatible_frame_net (W : Set (E × E)) (hW : IsCompact W)
    (hframe : ∀ p ∈ W, IsFrame p) (hmixed : ∀ p ∈ W, ∀ q ∈ W, 0 ≤ ⟪p.1, q.2⟫)
    (hk : 2 ≤ Module.finrank ℝ E) {N : ℕ} (hN : 0 < N) :
    ∃ (T : Set (E × E)) (_ : Fintype T), T ⊆ W ∧
      (∀ p ∈ W, ∃ i : T, dist p i.1 ≤ 1 / (N : ℝ)) ∧
      (Fintype.card T : ℝ) ≤ 10 ^ Module.finrank ℝ E * (N : ℝ) ^ (Module.finrank ℝ E - 2) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨T, fT, hsub, hcov, hsep⟩ := exists_separated_net hW.totallyBounded
    (r := 1 / (N : ℝ)) (by positivity)
  let := fT
  exact ⟨T, fT, hsub, hcov, compatible_frame_packing μ Subtype.val
    (fun i => hframe i (hsub i.2)) (fun i j => hmixed i (hsub i.2) j (hsub j.2)) hk hN
    (fun _ _ hij => (hsep hij).le)⟩

/-- A separated net on the sphere has enough members for the later Haar measure estimate. -/
theorem exists_separated_sphere [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    ∃ (T : Set E) (_ : Fintype T), (∀ t ∈ T, ‖t‖ = 1) ∧
      Pairwise (fun (i j : T) => r < dist i.1 j.1) ∧
      r ≤ (Fintype.card T : ℝ) * (2 * r) ^ Module.finrank ℝ E := by
  obtain ⟨T, fT, hsub, hcov, hsep⟩ := exists_separated_net
    (isCompact_sphere (0 : E) 1).totallyBounded hr
  let := fT
  exact ⟨T, fT, fun _ ht => by simpa [Metric.mem_sphere, dist_zero_right] using hsub ht,
    hsep, sphere_cover_lower_bound μ Subtype.val hr
      (fun y hy => hcov y (by simpa [Metric.mem_sphere, dist_zero_right]))⟩

end Entropy

/-- The whole frame space admits large separated families. Pack the first sphere and,
above each of its selected directions, a sphere in the orthogonal complement. -/
theorem exists_separated_frames [FiniteDimensional ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {k : ℕ} (hk : 2 ≤ k) (hd : Module.finrank ℝ E = k) {r : ℝ} (hr : 0 < r) :
    ∃ (T : Set (E × E)) (_ : Fintype T), (∀ t ∈ T, IsFrame t) ∧
      Pairwise (fun (i j : T) => r < dist i.1 j.1) ∧
      r ^ 2 ≤ (Fintype.card T : ℝ) * (2 * r) ^ (k + (k - 1)) := by
  classical
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨S, fS, hS, hsepS, hcardS⟩ := exists_separated_sphere μ hr
  let := fS
  let V (i : S) : Submodule ℝ E := (ℝ ∙ i.1)ᗮ
  have hV (i : S) : Module.finrank ℝ (V i) = k - 1 := by
    have hi : i.1 ≠ 0 := by intro h; have := hS i.1 i.2; simp [h] at this
    let : Fact (Module.finrank ℝ E = (k - 1) + 1) := ⟨by omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hi
  have hVnet (i : S) : ∃ (T : Set (V i)) (fT : Fintype T), (∀ t ∈ T, ‖t‖ = 1) ∧
      Pairwise (fun (a b : T) => r < dist a.1 b.1) ∧
      r ≤ (Fintype.card T : ℝ) * (2 * r) ^ (k - 1) := by
    let : Nontrivial (V i) := Module.nontrivial_of_finrank_pos (by rw [hV]; omega :
      0 < Module.finrank ℝ (V i))
    let : MeasurableSpace (V i) := borel _
    let : BorelSpace (V i) := ⟨rfl⟩
    simpa only [hV i] using exists_separated_sphere (addHaar : Measure (V i)) hr
  choose T fT ht hsepT hcardT using hVnet
  let (i : S) : Fintype (T i) := fT i
  let x : (Σ i : S, T i) → E × E := fun a => (a.1.1, a.2.1.1)
  have hx (a : Σ i : S, T i) : IsFrame (x a) :=
    ⟨hS a.1.1 a.1.2, ht a.1 a.2.1 a.2.2, Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.2.1.2⟩
  have hsep : Pairwise (fun a b => r < dist (x a) (x b)) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    rw [Prod.dist_eq, lt_max_iff]
    by_cases hij : i = j
    · subst j
      exact Or.inr (hsepT i (fun h => hab (congrArg (Sigma.mk i) h)))
    · exact Or.inl (hsepS hij)
  have hxin : Function.Injective x := by
    intro a b hab
    by_contra hn
    have hh := hsep hn
    change r < dist (x a) (x b) at hh
    rw [hab, dist_self] at hh
    exact hr.not_gt hh
  let U := range x
  let e : (Σ i : S, T i) ≃ U := Equiv.ofInjective x hxin
  let fU : Fintype U := Fintype.ofEquiv _ e
  refine ⟨U, fU, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hx a
  · intro a b hab
    have ha : x (e.symm a) = a.1 := congrArg Subtype.val (e.apply_symm_apply a)
    have hb : x (e.symm b) = b.1 := congrArg Subtype.val (e.apply_symm_apply b)
    have hh : r < dist (x (e.symm a)) (x (e.symm b)) := hsep (e.symm.injective.ne hab)
    rwa [ha, hb] at hh
  · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcardT i)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.sum_mul] at hsum
    rw [hd] at hcardS
    rw [← Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum, pow_add]
    have hpos : 0 ≤ (2 * r) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsum hpos
    have hmain := mul_le_mul_of_nonneg_right hcardS hr.le
    nlinarith only [hmul, hmain]

end BorsukFormal

end
