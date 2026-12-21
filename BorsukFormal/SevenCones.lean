module

public import BorsukFormal.SevenVertices
public import BorsukFormal.ReservedCone

@[expose] public section

open Set Metric Bornology
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal.SevenCertificate

theorem facet_bound_pos (i : Fin 28) : 0 < (facetData i).2 := by
  revert i
  decide +kernel

private theorem coordinate_facet_data (i : Fin 6) :
    (facetData ⟨i.val, by omega⟩).1 = (fun j => if j = i then 1 else 0) ∧
    (facetData ⟨i.val, by omega⟩).2 = 18 ∧
    (facetData ⟨i.val + 6, by omega⟩).1 = (fun j => if j = i then -1 else 0) ∧
    (facetData ⟨i.val + 6, by omega⟩).2 = 18 := by
  revert i
  decide +kernel

theorem compact_Q : IsCompact Q := by
  apply (isCompact_closedBall (0 : ZeroSum) 54).of_isClosed_subset (isClosed_normalPolyhedron _ _)
  intro x hx
  have hcoord (i : Fin 6) : |(x : Space 6) i| ≤ 18 := by
    obtain ⟨hp, hp', hm, hm'⟩ := coordinate_facet_data i
    have a := hx ⟨i.val, by omega⟩
    have b := hx ⟨i.val + 6, by omega⟩
    simp only [normal, bound, inner_intPoint_left, hp, hp', hm, hm', Int.cast_ite,
      Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, ite_mul, one_mul, zero_mul,
      neg_one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at a b
    exact abs_le.mpr ⟨by linarith only [b], a⟩
  have hn : ‖x‖ ^ 2 ≤ (54 : ℝ) ^ 2 := by
    change ‖(x : Space 6)‖ ^ 2 ≤ _
    rw [← real_inner_self_eq_norm_sq, space_inner_eq_sum]
    have h : (∑ i : Fin 6, (x : Space 6) i * (x : Space 6) i) ≤ ∑ _ : Fin 6, (18 : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      rwa [sq_abs, pow_two ((x : Space 6) i)] at hp
    norm_num at h ⊢
    exact h.trans (by norm_num)
  rw [mem_closedBall, dist_zero_right]
  exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hn

noncomputable def form (i : Fin 28) : ZeroSum →L[ℝ] ℝ :=
  ((bound facetData i)⁻¹ : ℝ) • innerSL ℝ (normal facetData i)

theorem form_apply (i : Fin 28) (x : ZeroSum) : form i x = ⟪normal facetData i, x⟫ / bound facetData i := by
  rw [form, smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_inv_mul]

theorem bounds_real_pos (i : Fin 28) : 0 < bound facetData i := by
  change 0 < ((facetData i).2 : ℝ)
  exact_mod_cast facet_bound_pos i

theorem Q_eq : constraintSet form = Q := by
  ext x
  change (∀ i, form i x ≤ 1) ↔ ∀ i, ⟪normal facetData i, x⟫ ≤ bound facetData i
  simp only [form_apply, div_le_one (bounds_real_pos _)]

theorem form_vertex_active (i : Fin 28) (x : Vector) (hx : zeroSum x) :
    form i (intPoint x) = 1 ↔ dot (facetData i).1 x = (facetData i).2 := by
  rw [form_apply, normal, inner_intPoint_cast _ _ hx, div_eq_iff (bounds_real_pos i).ne', one_mul, bound, Int.cast_inj]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cone_cover : Nonempty (AcuteConeCover (Space 5) 28) := by
  let V := orbit.toFinset
  let x (j : V) := intPoint j.1.1
  let y (j : V) := intPoint j.1.2
  have hvalid : ∀ r ∈ orbit, decide (feasible facetData (pointDenomOne r.1) ∧ zeroSum r.2) = true :=
    List.all_eq_true.mp orbit_feasible
  have hdata (j : V) : feasible facetData (pointDenomOne j.1.1) ∧ zeroSum j.1.2 :=
    of_decide_eq_true (hvalid j.1 (List.mem_toFinset.mp j.2))
  have hV (j) : x j ∈ constraintSet form := by
    rw [Q_eq]
    change intPoint j.1.1 ∈ Q
    rw [← ratPoint_denomOne]
    have h := (hdata j).1
    exact (ratPoint_feasible_iff facetData (pointDenomOne j.1.1) h.1 h.2.1).mpr h
  have hVert : (constraintSet form).extremePoints ℝ ⊆ range x := by
    rw [Q_eq]
    intro z hz
    obtain ⟨p, hp, he⟩ := vertex_in_orbit hz
    exact ⟨⟨p, List.mem_toFinset.mpr hp⟩, he⟩
  have hface (i : Fin 28) (j : V) (hi : form i (x j) = 1) : j.1 ∈ faceOrbit i := List.mem_filter.mpr
    ⟨List.mem_toFinset.mp j.2, decide_eq_true ((form_vertex_active i j.1.1 (hdata j).1.2.1).mp hi)⟩
  have hpos (i : Fin 28) (j : V) (hi : form i (x j) = 1) : 0 < form i (y j) := by
    have hcheck : ∀ r ∈ faceOrbit i, decide (0 < dot (facetData i).1 r.2) = true :=
      List.all_eq_true.mp (all_faces_positive i)
    have hp := of_decide_eq_true (hcheck j.1 (hface i j hi))
    change 0 < form i (intPoint j.1.2)
    rw [form_apply, normal, inner_intPoint_cast _ _ (hdata j).2]
    exact div_pos (by exact_mod_cast hp) (bounds_real_pos i)
  have hacute (i : Fin 28) (j j' : V) (hi : form i (x j) = 1) (hi' : form i (x j') = 1) : 0 ≤ ⟪y j, y j'⟫ := by
    have hcheck : ∀ p ∈ faceOrbit i, (faceOrbit i).all (fun q => decide (0 ≤ dot p.2 q.2)) = true :=
      List.all_eq_true.mp (all_faces_acute i)
    have hp := of_decide_eq_true (List.all_eq_true.mp (hcheck j.1 (hface i j hi)) j'.1 (hface i j' hi'))
    change 0 ≤ ⟪intPoint j.1.2, intPoint j'.1.2⟫
    rw [inner_intPoint_cast _ _ (hdata j').2]
    exact_mod_cast hp
  obtain ⟨D⟩ := acuteConeCover_of_vertex_replacement form x y (Q_eq ▸ compact_Q) hV hVert hpos hacute
  obtain ⟨e⟩ := exists_zeroSum_equiv
  exact ⟨D.pullback e.symm⟩

end BorsukFormal.SevenCertificate
