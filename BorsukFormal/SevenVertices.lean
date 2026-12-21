module

public import BorsukFormal.SevenSymmetry

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal.SevenCertificate

theorem ratPoint_feasible_iff {m : ℕ} (F : Fin m → Vector × ℤ) (p : RationalPoint)
    (hd : 0 < p.1) (hz : zeroSum p.2) :
    ratPoint p ∈ normalPolyhedron (normal F) (bound F) ↔ feasible F p := by
  have hr : 0 < (p.1 : ℝ) := by exact_mod_cast hd
  constructor
  · intro h
    refine ⟨hd, hz, fun i => ?_⟩
    have h' := h i
    change ⟪intPoint (F i).1, ratPoint p⟫ ≤ ((F i).2 : ℝ) at h'
    rw [inner_ratPoint _ _ hz, div_le_iff₀ hr] at h'
    rw [mul_comm] at h'
    exact_mod_cast h'
  · intro h i
    change ⟪intPoint (F i).1, ratPoint p⟫ ≤ ((F i).2 : ℝ)
    rw [inner_ratPoint _ _ hz, div_le_iff₀ hr, mul_comm ((F i).2 : ℝ)]
    exact_mod_cast h.2.2 i

theorem ratPoint_active_iff {m : ℕ} (F : Fin m → Vector × ℤ) (p : RationalPoint)
    (hd : 0 < p.1) (hz : zeroSum p.2) (i : Fin m) :
    ⟪normal F i, ratPoint p⟫ = bound F i ↔ active F p i := by
  have hr : 0 < (p.1 : ℝ) := by exact_mod_cast hd
  simp only [normal, bound, inner_ratPoint _ _ hz, div_eq_iff hr.ne', mul_comm ((F i).2 : ℝ)]
  exact_mod_cast (Iff.rfl : active F p i ↔ active F p i)

theorem chamber_extreme_mem_points {x : ZeroSum} (hx : x ∈ Chamber.extremePoints ℝ) :
    ∃ p ∈ chamberPoints, ratPoint p = x := by
  obtain ⟨I, hcard, hI, hkernel⟩ := exists_determining_active_rows (normal chamberData) (bound chamberData) hx
  rw [dim_zeroSum] at hcard
  have hMI : I ∈ (Finset.univ : Finset (Fin 10)).powersetCard 5 := by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  rw [← chamberSystems_exhaustive, List.mem_toFinset] at hMI
  obtain ⟨⟨J, s, d, u⟩, hJ, hJI⟩ := List.mem_map.mp hMI
  have hJ' := of_decide_eq_true (List.all_eq_true.mp chamberSystems_valid _ hJ)
  change J.toFinset = I at hJI
  cases s
  · obtain ⟨hune, hsum, hker⟩ := hJ'
    have hu0 : intPoint u = 0 := hkernel (intPoint u) fun i hi => by
      have hj := List.mem_toFinset.mp (hJI ▸ hi : i ∈ J.toFinset)
      change ⟪intPoint (chamberData i).1, intPoint u⟫ = 0
      rw [inner_intPoint_cast _ _ hsum]
      exact_mod_cast (hker i hj)
    exact (intPoint_ne_zero hsum hune hu0).elim
  · obtain ⟨hd, hz, heq⟩ := hJ'
    let p : RationalPoint := (d, u)
    have hdiff : ratPoint p - x = 0 := hkernel _ fun i hi => by
      rw [inner_sub_right, hI i hi, sub_eq_zero]
      exact (ratPoint_active_iff chamberData p hd hz i).mpr
        (heq i (List.mem_toFinset.mp (hJI ▸ hi : i ∈ J.toFinset)))
    have hp := sub_eq_zero.mp hdiff
    have hfeas := (ratPoint_feasible_iff chamberData p hd hz).mp (hp.symm ▸ hx.1)
    have hmem : p ∈ computedChamberPoints := List.mem_filterMap.mpr
      ⟨(J, true, d, u), hJ, by simp [p, hfeas]⟩
    have hh := List.mem_toFinset.mpr hmem
    rw [chamberPoints_exact] at hh
    exact ⟨p, List.mem_toFinset.mp hh, hp⟩

set_option maxHeartbeats 1000000 in
private theorem excluded_not_extreme {p : RationalPoint} {u : Vector}
    (hr : (p, u) ∈ nonVertexDirections) (hp : ratPoint p ∈ Q) : ratPoint p ∉ Q.extremePoints ℝ := by
  have hcheck : ∀ a ∈ nonVertexDirections, decide (soundNonVertex a.1 a.2) = true :=
    List.all_eq_true.mp nonVertexDirections_valid
  have hs : soundNonVertex p u := of_decide_eq_true (hcheck (p, u) hr)
  have hch : p ∈ chamberPoints := hs.1
  obtain ⟨r, hr', hpr⟩ := List.mem_map.mp hch
  have hR : soundRank chamberData r := of_decide_eq_true (List.all_eq_true.mp chamberRanks_valid _ hr')
  obtain ⟨v, I, d, A⟩ := r
  change v = p at hpr
  subst v
  have hf : feasible chamberData p := hR.1
  refine not_extreme_of_active_kernel (normal facetData) (bound facetData) hp
    (intPoint_ne_zero hs.2.2.1 hs.2.1) ?_
  intro i hi
  rw [normal, inner_intPoint_cast _ _ hs.2.2.1]
  have hi' := (ratPoint_active_iff facetData p hf.1 hf.2.1 i).mp hi
  exact_mod_cast (hs.2.2.2 i hi')

set_option maxHeartbeats 1000000 in
theorem vertex_in_orbit {x : ZeroSum} (hx : x ∈ Q.extremePoints ℝ) :
    ∃ r ∈ orbit, intPoint r.1 = x := by
  obtain ⟨p, h01, h23, h34, h45⟩ := exists_ordered_permute x
  let z := permute p x
  have hz : z ∈ Q.extremePoints ℝ := permute_extreme p hx
  have hzC : z ∈ Chamber := ordered_mem_chamber hz.1 h01 h23 h34 h45
  have hzCe : z ∈ Chamber.extremePoints ℝ := by
    refine ⟨hzC, ?_⟩
    intro a ha b hb hc
    exact hz.2 (chamber_subset_Q ha) (chamber_subset_Q hb) hc
  obtain ⟨w, hw, hwz⟩ := chamber_extreme_mem_points hzCe
  have hdec := List.mem_toFinset.mpr hw
  rw [← chamberDecisions_exact, List.mem_toFinset, chamberDecisions, List.mem_append] at hdec
  rcases hdec with hre | hne
  · obtain ⟨⟨v, y⟩, hv, he⟩ := List.mem_map.mp hre
    have hφ : intPoint v = z := by simpa only [he.symm, pointDenomOne, ratPoint_denomOne] using hwz
    have hVr : pointDenomOne v ∈ (representativeRanks.map Prod.fst).toFinset := by
      rw [representativeRanks_exact, List.mem_toFinset]
      exact List.mem_map.mpr ⟨(v, y), hv, rfl⟩
    obtain ⟨⟨s, I, d, M⟩, hs, hpv⟩ := List.mem_map.mp (List.mem_toFinset.mp hVr)
    have hR : soundRank facetData (s, I, d, M) := of_decide_eq_true
      (List.all_eq_true.mp representativeRanks_valid _ hs)
    have hzS : zeroSum v := by
      change s = pointDenomOne v at hpv
      rw [hpv] at hR
      exact hR.1.2.1
    obtain ⟨q, hq⟩ := permutationData_inverse p
    have hq' (i) : permutationData p (permutationData q i) = i :=
      (permutationData_bijective q).injective (by rw [hq])
    refine ⟨(move q v, move q y), ?_, ?_⟩
    · apply List.mem_eraseDups.mpr
      exact List.mem_flatMap.mpr ⟨(v, y), hv, List.mem_ofFn.mpr ⟨q, rfl⟩⟩
    · rw [← permute_intPoint q hzS, hφ, permute_cancel p q hq']
  · obtain ⟨⟨r, u⟩, hr, he⟩ := List.mem_map.mp hne
    change r = w at he
    subst r
    exact (excluded_not_extreme hr (hwz.symm ▸ hz.1) (hwz.symm ▸ hz)).elim

theorem extreme_of_rankWitness {m : ℕ} (F : Fin m → Vector × ℤ) (r : RankWitness m)
    (hr : soundRank F r) : ratPoint r.1 ∈ (normalPolyhedron (normal F) (bound F)).extremePoints ℝ := by
  obtain ⟨p, I, d, M⟩ := r
  obtain ⟨hfeas, _, hactive, hd, hmat⟩ := hr
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine extreme_of_determining_rows (normal F) (bound F)
    ((ratPoint_feasible_iff F p hfeas.1 hfeas.2.1).mpr hfeas) ?_
  intro u hu
  have hrows (k : Fin 6) : ∑ j, (rowMatrix F I k j : ℝ) * (u : Space 6) j = 0 := by
    by_cases hk : k.val = 0
    · simp only [rowMatrix, hk, ite_true, Int.cast_one, one_mul]
      exact (mem_zeroSum_iff _).mp u.2
    · rw [rowMatrix, ite_eq_right hk]
      cases h : I[k.val - 1]? with
      | none => simp
      | some i =>
        have hi : i ∈ I := List.mem_of_getElem? h
        have hrow := hu i ((ratPoint_active_iff F p hfeas.1 hfeas.2.1 i).mpr (hactive i hi))
        simpa only [Option.elim, normal, inner_intPoint_left] using hrow
  have hmat' (i j : Fin 6) : (∑ k : Fin 6, (M i k : ℝ) * (rowMatrix F I k j : ℝ)) =
      if i = j then (d : ℝ) else 0 := by exact_mod_cast hmat i j
  apply Subtype.ext
  ext i
  change (u : Space 6) i = 0
  apply (mul_eq_zero.mp ?_).resolve_left hdR
  calc
    (d : ℝ) * (u : Space 6) i = ∑ j : Fin 6, (if i = j then (d : ℝ) else 0) * (u : Space 6) j := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ j : Fin 6, (∑ k : Fin 6, (M i k : ℝ) * (rowMatrix F I k j : ℝ)) * (u : Space 6) j := by
      simp_rw [hmat']
    _ = ∑ k : Fin 6, (M i k : ℝ) * ∑ j : Fin 6, (rowMatrix F I k j : ℝ) * (u : Space 6) j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [hrows]

set_option maxHeartbeats 1000000 in
theorem chamber_vertices_exact : Chamber.extremePoints ℝ = ratPoint '' {p | p ∈ chamberPoints} := by
  ext x
  constructor
  · exact chamber_extreme_mem_points
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨r, hr, hpr⟩ := List.mem_map.mp (show p ∈ chamberPoints from hp)
    rw [← hpr]
    exact extreme_of_rankWitness chamberData r (of_decide_eq_true
      (List.all_eq_true.mp chamberRanks_valid _ hr))

private theorem representative_vertex {v y : Vector} (hv : (v, y) ∈ representatives) :
    intPoint v ∈ Q.extremePoints ℝ ∧ zeroSum v := by
  have hV : pointDenomOne v ∈ (representativeRanks.map Prod.fst).toFinset := by
    rw [representativeRanks_exact, List.mem_toFinset]
    exact List.mem_map.mpr ⟨(v, y), hv, rfl⟩
  obtain ⟨r, hr, h⟩ := List.mem_map.mp (List.mem_toFinset.mp hV)
  have hs : soundRank facetData r := of_decide_eq_true (List.all_eq_true.mp representativeRanks_valid _ hr)
  have hr' := extreme_of_rankWitness facetData r hs
  have hz : zeroSum r.1.2 := by obtain ⟨_, _, _, _⟩ := r; exact hs.1.2.1
  rw [h] at hr' hz
  exact ⟨ratPoint_denomOne v ▸ hr', hz⟩

set_option maxHeartbeats 1000000 in
theorem original_vertices_exact : Q.extremePoints ℝ = (fun p : Vector × Vector => intPoint p.1) ''
    {p | p ∈ orbit} := by
  ext x
  constructor
  · exact vertex_in_orbit
  · rintro ⟨r, hr, rfl⟩
    change r ∈ orbit at hr
    obtain ⟨⟨v, y⟩, hv, hr'⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hr)
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hr'
    have h := representative_vertex hv
    change intPoint (move q v) ∈ Q.extremePoints ℝ
    rw [← permute_intPoint q h.2]
    exact permute_extreme q h.1

end BorsukFormal.SevenCertificate
