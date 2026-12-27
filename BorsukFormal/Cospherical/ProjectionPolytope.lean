module

public import BorsukFormal.Cospherical.ProjectionCertificate
public import BorsukFormal.ActiveRows
public import BorsukFormal.Orthants
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace BorsukFormal.Cospherical.ProjectionCertificate

noncomputable section

def eval (p : Q3) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3

@[simp] theorem eval_rational (x : ℚ) : eval (rational x) = x := by simp [eval, rational]

@[simp] theorem eval_add (x y : Q3) : eval (add x y) = eval x + eval y := by
  simp [eval, add]; ring

@[simp] theorem eval_sub (x y : Q3) : eval (sub x y) = eval x - eval y := by
  simp [eval, sub]; ring

@[simp] theorem eval_scale (r : ℚ) (x : Q3) : eval (scale r x) = r * eval x := by
  simp [eval, scale]; ring

@[simp] theorem eval_square (x : Q3) : eval (square x) = eval x ^ 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [eval, square]
  linear_combination -((x.2 : ℝ)^2) * hs

theorem nonneg_iff (p : Q3) : nonneg p = true ↔ 0 ≤ eval p := by
  rcases p with ⟨a, b⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  unfold nonneg eval
  dsimp only
  by_cases ha : 0 ≤ a
  · have haR : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    rw [ite_eq_left ha]
    by_cases hb : 0 ≤ b
    · have hbR : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      simp [hb, add_nonneg haR (mul_nonneg hbR hs.le)]
    · have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hb))
      rw [ite_eq_right hb, decide_eq_true_eq]
      have hB : 0 ≤ -(b : ℝ)*Real.sqrt 3 := mul_nonneg (neg_nonneg.mpr hbR) hs.le
      have hiff := sq_le_sq₀ hB haR
      rw [mul_pow, neg_sq, hsq, mul_comm ((b : ℝ)^2)] at hiff
      constructor
      · intro h
        have hR : 3*(b : ℝ)^2 ≤ (a : ℝ)^2 := by exact_mod_cast h
        linarith only [hiff.mp hR]
      · intro h
        have hR := hiff.mpr (show -(b : ℝ)*Real.sqrt 3 ≤ a by linarith only [h])
        exact_mod_cast hR
  · have haR : (a : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha)
    rw [ite_eq_right ha]
    by_cases hb : 0 < b
    · have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      rw [ite_eq_left hb, decide_eq_true_eq]
      have hB : 0 ≤ (b : ℝ)*Real.sqrt 3 := (mul_pos hbR hs).le
      have hiff := sq_le_sq₀ (neg_nonneg.mpr haR.le) hB
      rw [neg_sq, mul_pow, hsq, mul_comm ((b : ℝ)^2)] at hiff
      constructor
      · intro h
        have hR : (a : ℝ)^2 ≤ 3*(b : ℝ)^2 := by exact_mod_cast h
        linarith only [hiff.mp hR]
      · intro h
        have hR := hiff.mpr (show -(a : ℝ) ≤ (b : ℝ)*Real.sqrt 3 by linarith only [h])
        exact_mod_cast hR
    · have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hb)
      simp [hb, (add_neg_of_neg_of_nonpos haR (mul_nonpos_of_nonpos_of_nonneg hbR hs.le)).not_ge]

theorem le_iff (x y : Q3) : le x y = true ↔ eval x ≤ eval y := by
  rw [le, nonneg_iff, eval_sub, sub_nonneg]

def realNormal (a : Normal) : Space 3 := WithLp.toLp 2 ![(a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ)]
def realPoint (p : Point) : Space 3 := WithLp.toLp 2 ![eval p.1, eval p.2.1, eval p.2.2]

theorem realNormal_ne_zero {a : Normal} (h : a ≠ (0, 0, 0)) : realNormal a ≠ 0 := by
  intro he
  have h₀ : (a.1 : ℝ) = 0 := congrArg (fun x : Space 3 => x 0) he
  have h₁ : (a.2.1 : ℝ) = 0 := congrArg (fun x : Space 3 => x 1) he
  have h₂ : (a.2.2 : ℝ) = 0 := congrArg (fun x : Space 3 => x 2) he
  exact h (Prod.ext (by exact_mod_cast h₀) (Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)))

theorem inner_realNormal (a b : Normal) : ⟪realNormal a, realNormal b⟫ = (dotQ a b : ℝ) := by
  rw [space_inner_eq_sum, Fin.sum_univ_three]
  simp [realNormal, dotQ]

theorem inner_realPoint (a : Normal) (p : Point) : ⟪realNormal a, realPoint p⟫ = eval (dot a p) := by
  rw [space_inner_eq_sum, Fin.sum_univ_three]
  simp [realNormal, realPoint, dot]
  ring

theorem real_distSq (x y : Point) : dist (realPoint x) (realPoint y) ^ 2 = eval (distSq x y) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [realPoint, distSq]
  ring

def poly (rows : List Row) : Set (Space 3) :=
  normalPolyhedron (fun i : Fin rows.length => realNormal (rows.get i).normal)
    (fun i => eval (rows.get i).bound)

theorem isClosed_poly (rows : List Row) : IsClosed (poly rows) := isClosed_normalPolyhedron _ _

theorem mem_poly_iff {rows : List Row} {x : Space 3} :
    x ∈ poly rows ↔ ∀ row ∈ rows, ⟪realNormal row.normal, x⟫ ≤ eval row.bound := by
  constructor
  · intro h row hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact h i
  · exact fun h i => h _ (List.get_mem _ i)

theorem feasible_iff {rows : List Row} {x : Point} :
    feasible rows x = true ↔ realPoint x ∈ poly rows := by
  rw [feasible, List.all_eq_true, mem_poly_iff]
  constructor <;> intro h row hr <;> simpa only [le_iff, inner_realPoint] using h row hr

theorem vertex_represented {rows : List Row} (hs : soundSystems rows = true)
    {x : Space 3} (hx : x ∈ (poly rows).extremePoints ℝ) :
    ∃ p ∈ vertices rows, realPoint p = x := by
  classical
  obtain ⟨I, hcard, hactive, hker⟩ :=
    exists_determining_active_rows
      (fun i : Fin rows.length => realNormal (rows.get i).normal)
      (fun i => eval (rows.get i).bound) hx
  have hi : I.card = 3 := by simpa [Space, finrank_euclideanSpace] using hcard
  let f := I.orderEmbOfFin hi
  have hI (j : Fin rows.length) (hj : j ∈ I) : ∃ k, f k = j := by
    have h : j ∈ range f := by rwa [Finset.range_orderEmbOfFin]
    exact h
  have hf : (f 0, f 1, f 2) ∈ triples rows.length :=
    mem_triples (f.strictMono (by decide)) (f.strictMono (by decide))
  have hs' := List.all_eq_true.mp hs _ hf
  let a := rows.get (f 0)
  let b := rows.get (f 1)
  let c := rows.get (f 2)
  change sound a b c = true at hs'
  cases hsolve : solve a b c with
  | none =>
      obtain ⟨v, hv, ha, hb, hc⟩ := sound_none hs' hsolve
      have h0 : realNormal v = 0 := by
        apply hker
        intro i hi'
        obtain ⟨j, rfl⟩ := hI i hi'
        fin_cases j
        · change ⟪realNormal a.normal, realNormal v⟫ = 0
          simp [inner_realNormal, ha]
        · change ⟪realNormal b.normal, realNormal v⟫ = 0
          simp [inner_realNormal, hb]
        · change ⟪realNormal c.normal, realNormal v⟫ = 0
          simp [inner_realNormal, hc]
      exact (realNormal_ne_zero hv h0).elim
  | some p =>
      obtain ⟨ha, hb, hc⟩ := sound_some hs' hsolve
      have h0 : realPoint p - x = 0 := by
        apply hker
        intro i hi'
        rw [inner_sub_right, hactive i hi', sub_eq_zero, inner_realPoint]
        obtain ⟨j, rfl⟩ := hI i hi'
        fin_cases j
        · change eval (dot a.normal p) = eval a.bound
          rw [ha]
        · change eval (dot b.normal p) = eval b.bound
          rw [hb]
        · change eval (dot c.normal p) = eval c.bound
          rw [hc]
      have he : realPoint p = x := sub_eq_zero.mp h0
      refine ⟨p, List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨?_, feasible_iff.mpr (he ▸ hx.1)⟩), he⟩
      exact List.mem_filterMap.mpr ⟨(f 0, f 1, f 2), hf, hsolve⟩

end

end BorsukFormal.Cospherical.ProjectionCertificate
