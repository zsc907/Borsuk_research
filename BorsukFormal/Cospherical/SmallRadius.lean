module

public import BorsukFormal.Cospherical.Core
public import BorsukFormal.Brouwer
import Mathlib.Tactic.FinCases

@[expose] public section

open Set Metric

namespace BorsukFormal.Cospherical

noncomputable section

private abbrev E := Space 4
private abbrev Z := Fin 5 → ℝ

-- The zero-sum coordinate inequality from the workspace GaleBall proof.

private def sq (x : Z) : ℝ := ∑ i, (x i)^2

private def helmert (a b c d : ℝ) : Z :=
  ![a + b + c + d, -a + b + c + d, -2 * b + c + d, -3 * c + d, -4 * d]

private def embed (x : E) : Z :=
  helmert (x 0 / Real.sqrt 2) (x 1 / Real.sqrt 6)
    (x 2 / Real.sqrt 12) (x 3 / Real.sqrt 20)

private theorem centered (x : E) : ∑ i, embed x i = 0 := by
  simp [embed, helmert, Fin.sum_univ_succ]
  ring

private theorem sq_helmert (a b c d : ℝ) :
    sq (helmert a b c d) = 2 * a^2 + 6 * b^2 + 12 * c^2 + 20 * d^2 := by
  simp [sq, helmert, Fin.sum_univ_succ]
  ring

private theorem embed_norm (x : E) : sq (embed x) = ‖x‖^2 := by
  rw [embed, sq_helmert, EuclideanSpace.real_norm_sq_eq]
  simp only [div_pow, Real.sq_sqrt (by norm_num : (2:ℝ) ≥ 0),
    Real.sq_sqrt (by norm_num : (6:ℝ) ≥ 0), Real.sq_sqrt (by norm_num : (12:ℝ) ≥ 0),
    Real.sq_sqrt (by norm_num : (20:ℝ) ≥ 0), Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty]
  norm_num
  ring

private theorem embed_sub (x y : E) : embed (x-y) = embed x - embed y := by
  funext i
  fin_cases i <;> simp [embed, helmert] <;> ring

private theorem bound_one (z : Z) (hz : ∑ j, z j = 0) (i : Fin 5) :
    5 * (z i)^2 ≤ 4 * sq z := by
  have h := Finset.single_le_sum
    (f := fun j : Fin 5 => (4 * z j + z i)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have r : (∑ j, (4 * z j + z i)^2) = 16 * sq z + 5 * (z i)^2 := by
    calc
      _ = ∑ j, (16 * (z j)^2 + 8 * z i * z j + (z i)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hz]
        simp [sq]
  rw [r] at h
  nlinarith

private theorem gaps (z : Z) (hz : ∑ j, z j = 0) (i : Fin 5) :
    (∑ j, (z i - z j)^2) = sq z + 5 * (z i)^2 := by
  calc
    _ = ∑ j, ((z j)^2 - (2 * z i) * z j + (z i)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
      simp [sq]

private theorem largest (x y : Z) (hx : ∑ j, x j = 0) (hy : ∑ j, y j = 0)
    (i : Fin 5) (h : ∀ j, x j ≤ x i) (k : ∀ j, y j ≤ y i) :
    6 * sq (x-y) ≤ 10 * (sq x + sq y) := by
  have hs : ∑ j, (x+y) j = 0 := by simp [Pi.add_apply, Finset.sum_add_distrib, hx, hy]
  have hd : ∑ j, (x-y) j = 0 := by simp [Pi.sub_apply, Finset.sum_sub_distrib, hx, hy]
  have c : ∑ j, ((x-y) i - (x-y) j)^2 ≤ ∑ j, ((x+y) i - (x+y) j)^2 := by
    apply Finset.sum_le_sum
    intro j _
    simp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [mul_nonneg (sub_nonneg.mpr (h j)) (sub_nonneg.mpr (k j))]
  rw [gaps _ hd, gaps _ hs] at c
  have p : sq (x+y) + sq (x-y) = 2 * (sq x + sq y) := by
    unfold sq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  linarith [bound_one (x+y) hs i, sq_nonneg ((x-y) i)]

private theorem continuous_embed_apply (i : Fin 5) : Continuous (fun x : E => embed x i) := by
  have h (j : Fin 4) (c : ℝ) : Continuous (fun x : E => x j / Real.sqrt c) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).div_const _
  have h₀ := h 0 2
  have h₁ := h 1 6
  have h₂ := h 2 12
  have h₃ := h 3 20
  fin_cases i <;> simp [embed, helmert] <;> fun_prop

/-- A compact subset of a four-ball of squared radius below 3/10 admits a strict unit cover. -/
theorem compactCover_of_small_ball {K : Set (Space 4)} {o : Space 4} {r : ℝ}
    (hK : IsCompact K) (hball : K ⊆ closedBall o r) (hr : r ^ 2 < 3 / 10) :
    CompactCover K 5 1 := by
  let C (i : Fin 5) := K ∩ {x | ∀ j, embed (x - o) j ≤ embed (x - o) i}
  have hcont (i : Fin 5) : Continuous (fun x : E => embed (x - o) i) :=
    (continuous_embed_apply i).comp (continuous_id.sub continuous_const)
  refine ⟨C, ?_, ?_⟩
  · intro i
    have hc : IsCompact (C i) := hK.inter_right (by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (hcont j) (hcont i))
    refine ⟨hc, ?_⟩
    rcases (C i).eq_empty_or_nonempty with he | hn
    · simp [he]
    obtain ⟨x, hx, y, hy, hdist⟩ := exists_dist_eq_diam_of_isCompact hc hn
    have hxy := largest (embed (x-o)) (embed (y-o)) (centered _) (centered _) i hx.2 hy.2
    rw [← embed_sub, embed_norm, embed_norm, embed_norm,
      show x - o - (y - o) = x - y by abel, ← dist_eq_norm] at hxy
    have hxR : ‖x - o‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hball hx.1
    have hyR : ‖y - o‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hball hy.1
    have hxSq := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    have hySq := pow_le_pow_left₀ (norm_nonneg _) hyR 2
    rw [← hdist]
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 2
    nlinarith
  · refine subset_antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (embed (x - o)) Finset.univ_nonempty
    exact mem_iUnion.mpr ⟨i, hx, fun j => hi j (Finset.mem_univ j)⟩

theorem compactCover_of_small_sphere {K : Set (Space 4)} {o : Space 4} {r : ℝ}
    (hK : IsCompact K) (hsphere : K ⊆ sphere o r) (hr : r ^ 2 < 3 / 10) :
    CompactCover K 5 1 :=
  compactCover_of_small_ball hK (hsphere.trans sphere_subset_closedBall) hr

end

end BorsukFormal.Cospherical
