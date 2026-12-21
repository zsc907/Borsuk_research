module

public import BorsukFormal.FourCertificateData
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import BorsukFormal.ActiveRows
public import BorsukFormal.Orthants

@[expose] public section

open scoped BigOperators

namespace BorsukFormal.FourCertificate

abbrev Vector := Fin 4 → ℤ
abbrev Point := ℤ × Vector
abbrev System := List (Fin 15) × Bool × ℤ × Vector
abbrev Vertex := Point × Vector × Vector

def weights : Vector := ![1, 3, 1, 3]

def dot (a b : Vector) : ℤ := ∑ i, weights i * a i * b i

def feasible (x : Point) : Prop := 0 < x.1 ∧ ∀ i, dot (normalData i) x.2 ≤ x.1

instance (x : Point) : Decidable (feasible x) := by unfold feasible; infer_instance

def soundSystem : System → Prop
  | (I, true, d, v) => I.toFinset.card = 4 ∧ 0 < d ∧ ∀ i ∈ I, dot (normalData i) v = d
  | (I, false, _, v) => I.toFinset.card = 4 ∧ v ≠ 0 ∧ ∀ i ∈ I, dot (normalData i) v = 0

instance (r : System) : Decidable (soundSystem r) := by
  obtain ⟨I, s, d, v⟩ := r
  cases s <;> unfold soundSystem <;> infer_instance

def key (I : Finset (Fin 15)) : ℕ := ∑ i ∈ I, 2 ^ (14 - i.val)

def computedPoints : List Point := systems.filterMap
  (fun (_, solved, d, v) => if solved ∧ feasible (d, v) then some (d, v) else none)

def geRadical (a b : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∨ a < 0 ∧ 0 ≤ b ∧ a ^ 2 ≤ 3 * b ^ 2 ∨ 0 ≤ a ∧ b < 0 ∧ 3 * b ^ 2 ≤ a ^ 2

def gtRadical (a b : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∨
  a < 0 ∧ 0 ≤ b ∧ a ^ 2 < 3 * b ^ 2 ∨ 0 ≤ a ∧ b < 0 ∧ 3 * b ^ 2 < a ^ 2

instance (a b : ℤ) : Decidable (geRadical a b) := by unfold geRadical; infer_instance
instance (a b : ℤ) : Decidable (gtRadical a b) := by unfold gtRadical; infer_instance

def onFace (i : Fin 15) (p : Vertex) : Prop := dot (normalData i) p.1.2 = p.1.1

def activeVertices (i : Fin 15) : List Vertex :=
  vertices.filter fun p => decide (dot (normalData i) p.1.2 = p.1.1)

def facePositive (i : Fin 15) : Bool :=
  (activeVertices i).all fun p => decide (gtRadical (dot (normalData i) p.2.1) (dot (normalData i) p.2.2))

def faceAcute (i : Fin 15) : Bool := (activeVertices i).all (fun p => (activeVertices i).all (fun q =>
  decide (geRadical (dot p.2.1 q.2.1 + 3 * dot p.2.2 q.2.2) (dot p.2.1 q.2.2 + dot p.2.2 q.2.1))))

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem systems_count : systems.length = 1365 := by decide +kernel

theorem key_strict : (systems.map (fun r => key r.1.toFinset)).IsChain (· > ·) := by decide +kernel

theorem systems_valid : systems.all (fun r => decide (soundSystem r)) = true := by decide +kernel

theorem systems_exhaustive : (systems.map (fun p => p.1.toFinset)).toFinset =
    (Finset.univ : Finset (Fin 15)).powersetCard 4 := by
  let I := systems.map (fun p => p.1.toFinset)
  have hstrict : (I.map key).Pairwise (· > ·) := by
    rw [← List.isChain_iff_pairwise]
    change (List.map key (systems.map _)).IsChain _
    rw [List.map_map]
    exact key_strict
  have hnodup : I.Nodup := List.Nodup.of_map key (hstrict.imp (fun h => ne_of_gt h))
  apply Finset.eq_of_subset_of_card_le
  · intro J hJ
    obtain ⟨r, hr, hrJ⟩ := List.mem_map.mp (List.mem_toFinset.mp hJ)
    have hs := of_decide_eq_true (List.all_eq_true.mp systems_valid _ hr)
    have hc : r.1.toFinset.card = 4 := by
      obtain ⟨J', ok, d, u⟩ := r
      cases ok <;> exact hs.1
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hrJ ▸ hc⟩
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnodup,
      List.length_map, systems_count]
    decide

theorem points_exact : computedPoints.toFinset = (vertices.map Prod.fst).toFinset := by decide +kernel

theorem vertices_valid : vertices.all (fun p => decide (feasible p.1)) = true := by decide +kernel

theorem all_faces_positive : ∀ i, facePositive i = true := by decide +kernel

theorem all_faces_acute : ∀ i, faceAcute i = true := by decide +kernel

end BorsukFormal.FourCertificate

end

@[expose] public section

open Set Metric Bornology
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal.FourCertificate

noncomputable def scale : Fin 4 → ℝ := ![1, Real.sqrt 3, 1, Real.sqrt 3]

theorem scale_pos (i : Fin 4) : 0 < scale i := by
  fin_cases i <;> norm_num [scale, Real.sqrt_pos]

theorem scale_sq (i : Fin 4) : scale i ^ 2 = (weights i : ℝ) := by
  fin_cases i <;> norm_num [scale, weights, Real.sq_sqrt]

noncomputable def vector (u : Vector) : Space 4 := WithLp.toLp 2 (fun i => scale i * u i)

@[simp] theorem vector_apply (u : Vector) (i : Fin 4) : vector u i = scale i * (u i : ℝ) := rfl

theorem vector_ne_zero {u : Vector} (hu : u ≠ 0) : vector u ≠ 0 := by
  intro h
  apply hu
  funext i
  have he := congrArg (fun v : Space 4 => v i) h
  change scale i * (u i : ℝ) = 0 at he
  change u i = 0
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (scale_pos i).ne')

theorem inner_vector (u v : Vector) : ⟪vector u, vector v⟫ = (dot u v : ℝ) := by
  rw [space_inner_eq_sum, dot, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vector_apply, Int.cast_mul]
  rw [← scale_sq]
  ring

noncomputable def point (p : Point) : Space 4 := ((p.1 : ℝ)⁻¹ : ℝ) • vector p.2

noncomputable def replacement (p : Vertex) : Space 4 := vector p.2.1 + Real.sqrt 3 • vector p.2.2

theorem inner_point (u : Vector) (p : Point) : ⟪vector u, point p⟫ = (dot u p.2 : ℝ) / p.1 := by
  rw [point, real_inner_smul_right, inner_vector, div_eq_inv_mul]

noncomputable abbrev Q : Set (Space 4) := normalPolyhedron (fun i => vector (normalData i)) (fun _ => 1)

noncomputable def form (i : Fin 15) : Space 4 →L[ℝ] ℝ := innerSL ℝ (vector (normalData i))

theorem Q_eq : constraintSet form = Q := by rfl

theorem compact_Q : IsCompact Q := by
  apply (isCompact_closedBall (0 : Space 4) 2).of_isClosed_subset (isClosed_normalPolyhedron _ _)
  intro x hx
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  have h₄ := hx 4
  have h₅ := hx 5
  simp only [space_inner_eq_sum, vector_apply, normalData, Fin.sum_univ_succ, scale] at h₀ h₁ h₂ h₃ h₄ h₅
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  have hsqrt : 1 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hfirst : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith only [h₀], by linarith only [h₁, h₂]⟩
  have hthird : |x 2| ≤ 1 := abs_le.mpr ⟨by linarith only [h₃], by linarith only [h₄, h₅]⟩
  have hsecond : |x 1| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · by_contra! h
      have hp := mul_pos (show 0 < Real.sqrt 3 by positivity) (sub_pos.mpr h)
      nlinarith only [h₀, h₁, hp, hsqrt]
    · by_contra! h
      have hp := mul_pos (show 0 < Real.sqrt 3 by positivity) (sub_pos.mpr h)
      nlinarith only [h₀, h₂, hp, hsqrt]
  have hfourth : |x 3| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · by_contra! h
      have hp := mul_pos (show 0 < Real.sqrt 3 by positivity) (sub_pos.mpr h)
      nlinarith only [h₃, h₄, hp, hsqrt]
    · by_contra! h
      have hp := mul_pos (show 0 < Real.sqrt 3 by positivity) (sub_pos.mpr h)
      nlinarith only [h₃, h₅, hp, hsqrt]
  have habs (i : Fin 4) : |x i| ≤ 1 := by fin_cases i <;> assumption
  have hs : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, space_inner_eq_sum]
    have hh : ∑ i : Fin 4, x i * x i ≤ ∑ _ : Fin 4, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (abs_nonneg _) (habs i) 2
      rwa [sq_abs, pow_two, one_pow] at h
    norm_num at hh ⊢
    exact hh
  rw [mem_closedBall, dist_zero_right]
  exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hs

theorem point_feasible_iff (p : Point) (hp : 0 < p.1) : point p ∈ Q ↔ feasible p := by
  have hp' : 0 < (p.1 : ℝ) := by exact_mod_cast hp
  constructor
  · intro h
    refine ⟨hp, fun i => ?_⟩
    have h' := h i
    rw [inner_point, div_le_iff₀ hp', one_mul] at h'
    exact_mod_cast h'
  · intro h i
    rw [inner_point, div_le_iff₀ hp', one_mul]
    exact_mod_cast h.2 i

theorem point_active_iff (p : Point) (hp : 0 < p.1) (i : Fin 15) :
    form i (point p) = 1 ↔ dot (normalData i) p.2 = p.1 := by
  have hp' : 0 < (p.1 : ℝ) := by exact_mod_cast hp
  rw [form, innerSL_apply_apply, inner_point, div_eq_iff hp'.ne', one_mul, Int.cast_inj]

theorem vertex_in_table {x : Space 4} (hx : x ∈ Q.extremePoints ℝ) : ∃ p ∈ vertices, point p.1 = x := by
  obtain ⟨I, hIcard, hI, hker⟩ := exists_determining_active_rows (fun i => vector (normalData i)) (fun _ => 1) hx
  have hsize : I.card = 4 := by simpa [Space, finrank_euclideanSpace] using hIcard
  have hi : I ∈ (Finset.univ : Finset (Fin 15)).powersetCard 4 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsize⟩
  rw [← systems_exhaustive, List.mem_toFinset] at hi
  obtain ⟨⟨J, ok, d, u⟩, hj, hJI⟩ := List.mem_map.mp hi
  have h := of_decide_eq_true (List.all_eq_true.mp systems_valid _ hj)
  change J.toFinset = I at hJI
  cases ok
  · obtain ⟨_, hne, hc⟩ := h
    have hu : vector u = 0 := hker _ fun i hi => by
      rw [inner_vector, hc i (List.mem_toFinset.mp (hJI ▸ hi : i ∈ J.toFinset)), Int.cast_zero]
    exact (vector_ne_zero hne hu).elim
  · obtain ⟨_, hden, hc⟩ := h
    let p : Point := (d, u)
    have hr : point p - x = 0 := hker _ fun i hi => by
      rw [inner_sub_right, hI i hi, sub_eq_zero]
      exact (point_active_iff p hden i).mpr (hc i (List.mem_toFinset.mp (hJI ▸ hi : i ∈ J.toFinset)))
    have hp := sub_eq_zero.mp hr
    have hfeas := (point_feasible_iff p hden).mp (hp.symm ▸ hx.1)
    have hmem : p ∈ computedPoints := List.mem_filterMap.mpr ⟨(J, true, d, u), hj, by simp [p, hfeas]⟩
    have hv := List.mem_toFinset.mpr hmem
    rw [points_exact, List.mem_toFinset] at hv
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hv
    exact ⟨q, hq, he.symm ▸ hp⟩

theorem geRadical_sound {a b : ℤ} (h : geRadical a b) : 0 ≤ (a : ℝ) + (b : ℝ) * Real.sqrt 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    positivity
  · have ha' : 0 ≤ -(a : ℝ) := neg_nonneg.mpr (by exact_mod_cast ha.le)
    have hb' : 0 ≤ (b : ℝ) * Real.sqrt 3 := mul_nonneg (by exact_mod_cast hb) hp
    have hc' : (a : ℝ) ^ 2 ≤ 3 * (b : ℝ) ^ 2 := by exact_mod_cast hc
    have hpow : (-(a : ℝ)) ^ 2 ≤ ((b : ℝ) * Real.sqrt 3) ^ 2 := by rw [neg_sq, mul_pow, hs, mul_comm]; exact hc'
    linarith only [le_of_pow_le_pow_left₀ (by decide) hb' hpow]
  · have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ -(b : ℝ) * Real.sqrt 3 := mul_nonneg (neg_nonneg.mpr (by exact_mod_cast hb.le)) hp
    have hc' : 3 * (b : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by exact_mod_cast hc
    have hpow : (-(b : ℝ) * Real.sqrt 3) ^ 2 ≤ (a : ℝ) ^ 2 := by rw [mul_pow, neg_sq, hs, mul_comm]; exact hc'
    have hh := le_of_pow_le_pow_left₀ (by decide) ha' hpow
    linarith only [hh]

theorem gtRadical_sound {a b : ℤ} (h : gtRadical a b) : 0 < (a : ℝ) + (b : ℝ) * Real.sqrt 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := by positivity
  rcases h with ⟨ha, hb, hn⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    rcases hn with h | h
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne ha' (by exact_mod_cast h.symm)) (by positivity)
    · exact add_pos_of_nonneg_of_pos ha' (mul_pos (lt_of_le_of_ne hb' (by exact_mod_cast h.symm)) hp)
  · have ha' : 0 ≤ -(a : ℝ) := neg_nonneg.mpr (by exact_mod_cast ha.le)
    have hb' : 0 ≤ (b : ℝ) * Real.sqrt 3 := mul_nonneg (by exact_mod_cast hb) hp.le
    have hc' : (a : ℝ) ^ 2 < 3 * (b : ℝ) ^ 2 := by exact_mod_cast hc
    have hpow : (-(a : ℝ)) ^ 2 < ((b : ℝ) * Real.sqrt 3) ^ 2 := by rw [neg_sq, mul_pow, hs, mul_comm]; exact hc'
    linarith only [(pow_lt_pow_iff_left₀ ha' hb' (by decide : 2 ≠ 0)).mp hpow]
  · have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ -(b : ℝ) * Real.sqrt 3 := mul_nonneg (neg_nonneg.mpr (by exact_mod_cast hb.le)) hp.le
    have hc' : 3 * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 := by exact_mod_cast hc
    have hpow : (-(b : ℝ) * Real.sqrt 3) ^ 2 < (a : ℝ) ^ 2 := by rw [mul_pow, neg_sq, hs, mul_comm]; exact hc'
    have hh := (pow_lt_pow_iff_left₀ hb' ha' (by decide : 2 ≠ 0)).mp hpow
    linarith only [hh]

theorem doubleTriangle_cover : Nonempty (AcuteConeCover (Space 4) 15) := by
  let v (j : Fin vertices.length) := vertices.get j
  let x (j : Fin vertices.length) := point (v j).1
  let y (j : Fin vertices.length) := replacement (v j)
  have hf (j) : feasible (v j).1 := of_decide_eq_true
    (List.all_eq_true.mp vertices_valid _ (List.get_mem _ _))
  apply acuteConeCover_of_vertex_replacement form x y (Q_eq ▸ compact_Q)
  · exact fun j => Q_eq ▸ (point_feasible_iff (v j).1 (hf j).1).mpr (hf j)
  · rw [Q_eq]
    intro z hz
    obtain ⟨q, hq, he⟩ := vertex_in_table hz
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hq
    refine ⟨j, ?_⟩
    change point (vertices.get j).1 = z
    rwa [hj]
  · intro i j h
    have hj : v j ∈ activeVertices i := List.mem_filter.mpr
      ⟨List.get_mem _ _, decide_eq_true ((point_active_iff (v j).1 (hf j).1 i).mp h)⟩
    have hp := gtRadical_sound (of_decide_eq_true (List.all_eq_true.mp (all_faces_positive i) _ hj))
    simp only [form, innerSL_apply_apply, y, replacement, inner_add_right, real_inner_smul_right, inner_vector]
    rwa [mul_comm]
  · intro i j j' h h'
    have hj : v j ∈ activeVertices i := List.mem_filter.mpr
      ⟨List.get_mem _ _, decide_eq_true ((point_active_iff (v j).1 (hf j).1 i).mp h)⟩
    have hj' : v j' ∈ activeVertices i := List.mem_filter.mpr
      ⟨List.get_mem _ _, decide_eq_true ((point_active_iff (v j').1 (hf j').1 i).mp h')⟩
    have hp := geRadical_sound (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (all_faces_acute i) _ hj) _ hj'))
    simp only [y, replacement, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_vector]
    push_cast at hp
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← pow_two, Real.sq_sqrt (by norm_num)]
    have hd := congrArg (fun t => t * (dot (v j).2.2 (v j').2.2 : ℝ)) hs
    nlinarith only [hp, hd]

end BorsukFormal.FourCertificate

end
