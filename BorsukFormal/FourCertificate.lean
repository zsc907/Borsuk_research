module

public import BorsukFormal.FourCertificateData
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Ring.Finset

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
