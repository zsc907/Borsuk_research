module

public import BorsukFormal.SevenVertices

@[expose] public section

namespace BorsukFormal.SevenCertificate

/-- Face size, minimum incidence, and minimum inner product over distinct vertices. -/
def faceStatistics (i : Fin 28) : ℕ × ℤ × ℤ :=
  let F := faceOrbit i
  let incidence := F.foldl (fun m p => min m (dot (facetData i).1 p.2)) 1000000
  let pair := F.foldl (fun m p => F.foldl
    (fun n q => if p.1 = q.1 then n else min n (dot p.2 q.2)) m) 1000000
  (F.length, incidence, pair)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
/-- The six rows of summary statistics printed in Appendix A. -/
theorem appendix_face_statistics :
    faceStatistics 0 = (44, 1, 0) ∧ faceStatistics 2 = (49, 1, 0) ∧
    faceStatistics 6 = (45, 3, 1) ∧ faceStatistics 8 = (43, 1, 0) ∧
    faceStatistics 12 = (38, 4, 0) ∧ faceStatistics 24 = (48, 4, 0) := by decide +kernel

open Set

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem chamber_coordinates_unique :
    chamberPoints.all (fun p => chamberPoints.all (fun q => decide
      ((∀ i : Fin 6, p.2 i * q.1 = q.2 i * p.1) → p = q))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem chamber_vertex_count : (Chamber.extremePoints ℝ).ncard = 32 := by
  let S : Set RationalPoint := {p | p ∈ chamberPoints}
  have hfeas (p : RationalPoint) (hp : p ∈ S) : feasible chamberData p := by
    obtain ⟨r, hr, he⟩ := List.mem_map.mp (show p ∈ chamberPoints from hp)
    have h : soundRank chamberData r := of_decide_eq_true (List.all_eq_true.mp chamberRanks_valid r hr)
    obtain ⟨q, I, d, M⟩ := r
    exact he ▸ h.1
  have hinj : InjOn ratPoint S := by
    intro p hp q hq h
    have h_unique : (∀ i : Fin 6, p.2 i * q.1 = q.2 i * p.1) → p = q :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp chamber_coordinates_unique p hp) q hq)
    apply h_unique
    intro i
    have hp0 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (hfeas p hp).1.ne'
    have hq0 : (q.1 : ℝ) ≠ 0 := by exact_mod_cast (hfeas q hq).1.ne'
    have he := congrArg (fun x : ZeroSum => (x : Space 6) i) h
    change (p.1 : ℝ)⁻¹ * ((intPoint p.2 : Space 6) i) =
      (q.1 : ℝ)⁻¹ * ((intPoint q.2 : Space 6) i) at he
    rw [intPoint_val (hfeas p hp).2.1, intPoint_val (hfeas q hq).2.1,
      intAmbient_apply, intAmbient_apply, ← div_eq_inv_mul, ← div_eq_inv_mul] at he
    exact_mod_cast (div_eq_div_iff hp0 hq0).mp he
  rw [chamber_vertices_exact, hinj.ncard_image]
  change S.ncard = 32
  have heS : S = (chamberPoints.toFinset : Set RationalPoint) := by ext p; simp [S]
  rw [heS, Set.ncard_coe_finset, chamberPoints_count]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem original_vertex_count : (Q.extremePoints ℝ).ncard = 238 := by
  let O : Set (Vector × Vector) := {r | r ∈ orbit}
  have hdata (r : Vector × Vector) (hr : r ∈ orbit) : feasible facetData (pointDenomOne r.1) :=
    (of_decide_eq_true (List.all_eq_true.mp orbit_feasible r hr)).1
  have hinj : InjOn (fun r : Vector × Vector => intPoint r.1) O := by
    intro r hr r' hr' he
    have hkey := intPoint_injective_on_zeroSum (hdata r hr).2.1 (hdata r' hr').2.1 he
    exact List.inj_on_of_nodup_map (f := Prod.fst) (l := orbit) orbit_unique hr hr' hkey
  have hn : orbit.Nodup := List.Nodup.of_map Prod.fst orbit_unique
  rw [original_vertices_exact, hinj.ncard_image]
  change O.ncard = 238
  have heO : O = (orbit.toFinset : Set (Vector × Vector)) := by ext r; simp [O]
  rw [heO, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn, orbit_count]

end BorsukFormal.SevenCertificate
