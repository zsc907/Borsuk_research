module

public import BorsukFormal.RotationPacking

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
