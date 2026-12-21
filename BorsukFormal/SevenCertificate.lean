module

public import BorsukFormal.SevenCertificateData
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators

namespace BorsukFormal.SevenCertificate

abbrev Vector := Fin 6 → ℤ
abbrev RationalPoint := ℤ × Vector
abbrev System := List (Fin 10) × Bool × ℤ × Vector
abbrev RankWitness (m : ℕ) := RationalPoint × List (Fin m) × ℤ × (Fin 6 → Vector)

def dot (a b : Vector) : ℤ := ∑ i, a i * b i
def zeroSum (a : Vector) : Prop := ∑ i, a i = 0

instance (a : Vector) : Decidable (zeroSum a) := by unfold zeroSum; infer_instance

def feasible {m : ℕ} (F : Fin m → Vector × ℤ) (p : RationalPoint) : Prop :=
  0 < p.1 ∧ zeroSum p.2 ∧ ∀ i, dot (F i).1 p.2 ≤ p.1 * (F i).2

def active {m : ℕ} (F : Fin m → Vector × ℤ) (p : RationalPoint) (i : Fin m) : Prop :=
  dot (F i).1 p.2 = p.1 * (F i).2

def soundSystem : System → Prop
  | (I, true, d, u) => 0 < d ∧ zeroSum u ∧ ∀ i ∈ I, active chamberData (d, u) i
  | (I, false, _, u) => u ≠ 0 ∧ zeroSum u ∧ ∀ i ∈ I, dot (chamberData i).1 u = 0

instance (r : System) : Decidable (soundSystem r) := by
  obtain ⟨I, s, d, u⟩ := r
  cases s <;> unfold soundSystem active zeroSum <;> infer_instance

def rowMatrix {m : ℕ} (F : Fin m → Vector × ℤ) (I : List (Fin m)) (i : Fin 6) : Vector :=
  if i.val = 0 then fun _ => 1 else
    (I[i.val - 1]?).elim 0 (fun j => (F j).1)

def soundRank {m : ℕ} (F : Fin m → Vector × ℤ) : RankWitness m → Prop
  | (p, I, d, inverse) => feasible F p ∧ I.length = 5 ∧ (∀ i ∈ I, active F p i) ∧
      0 < d ∧ ∀ i j : Fin 6, (∑ k : Fin 6, inverse i k * rowMatrix F I k j) = if i = j then d else 0

instance {m : ℕ} (F : Fin m → Vector × ℤ) (r : RankWitness m) : Decidable (soundRank F r) := by
  obtain ⟨p, I, d, inverse⟩ := r
  unfold soundRank feasible active zeroSum
  infer_instance

instance {m : ℕ} (F : Fin m → Vector × ℤ) (p : RationalPoint) : Decidable (feasible F p) := by
  unfold feasible zeroSum
  infer_instance

def chamberPoints : List RationalPoint := chamberRanks.map Prod.fst

def computedChamberPoints : List RationalPoint := chamberSystems.filterMap
  (fun (_, ok, d, u) => if ok ∧ feasible chamberData (d, u) then some (d, u) else none)

def soundNonVertex (p : RationalPoint) (u : Vector) : Prop :=
  p ∈ chamberPoints ∧ u ≠ 0 ∧ zeroSum u ∧ ∀ i, active facetData p i → dot (facetData i).1 u = 0

instance (p : RationalPoint) (u : Vector) : Decidable (soundNonVertex p u) := by
  unfold soundNonVertex active zeroSum
  infer_instance

def pointDenomOne (p : Vector) : RationalPoint := (1, p)

def chamberDecisions : List RationalPoint :=
  representatives.map (fun p => pointDenomOne p.1) ++ nonVertexDirections.map Prod.fst

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem chamberSystems_count : chamberSystems.length = 252 := by decide +kernel

theorem chamberSystems_exhaustive : (chamberSystems.map (fun r => r.1.toFinset)).toFinset =
    (Finset.univ : Finset (Fin 10)).powersetCard 5 := by decide +kernel

theorem chamberSystems_valid : chamberSystems.all (fun r => decide (soundSystem r)) = true := by
  decide +kernel

theorem chamberPoints_exact : computedChamberPoints.toFinset = chamberPoints.toFinset := by
  decide +kernel

theorem chamberPoints_count : chamberPoints.toFinset.card = 32 := by decide +kernel

theorem chamberRanks_valid : chamberRanks.all (fun r => decide (soundRank chamberData r)) = true := by
  decide +kernel

theorem representativeRanks_valid : representativeRanks.all (fun r => decide (soundRank facetData r)) = true := by
  decide +kernel

theorem representativeRanks_exact : (representativeRanks.map Prod.fst).toFinset =
    (representatives.map (fun p => pointDenomOne p.1)).toFinset := by decide +kernel

theorem representatives_count : (representatives.map Prod.fst).toFinset.card = 18 := by decide +kernel

theorem nonVertexDirections_valid : nonVertexDirections.all (fun p => decide (soundNonVertex p.1 p.2)) = true := by
  decide +kernel

theorem chamberDecisions_exact : chamberDecisions.toFinset = chamberPoints.toFinset := by decide +kernel

def move (p : Fin 48) (v : Vector) : Vector := v ∘ permutationData p

def orbit : List (Vector × Vector) :=
  (representatives.flatMap (fun (x, y) => List.ofFn (fun p : Fin 48 => (move p x, move p y)))).eraseDups

def faceOrbit (i : Fin 28) : List (Vector × Vector) :=
  orbit.filter (fun p => decide (dot (facetData i).1 p.1 = (facetData i).2))

theorem orbit_count : orbit.length = 238 := by decide +kernel

theorem orbit_unique : (orbit.map Prod.fst).Nodup := by decide +kernel

theorem orbit_feasible : orbit.all (fun p => decide (feasible facetData (pointDenomOne p.1) ∧ zeroSum p.2)) = true := by
  decide +kernel

def facePositive (i : Fin 28) : Bool :=
  (faceOrbit i).all (fun p => decide (0 < dot (facetData i).1 p.2))

def faceAcute (i : Fin 28) : Bool :=
  (faceOrbit i).all (fun p => (faceOrbit i).all (fun q => decide (0 ≤ dot p.2 q.2)))

theorem all_faces_positive : ∀ i, facePositive i = true := by decide +kernel

theorem all_faces_acute : ∀ i, faceAcute i = true := by decide +kernel

theorem permutationData_bijective : ∀ p, Function.Bijective (permutationData p) := by decide +kernel

def sameGroup (i j : Fin 6) : Prop := (i.val < 2 ↔ j.val < 2)

instance (i j : Fin 6) : Decidable (sameGroup i j) := by unfold sameGroup; infer_instance

theorem permutationData_sameGroup : ∀ p i, sameGroup (permutationData p i) i := by decide +kernel

theorem permutationData_identity : ∀ i, permutationData 0 i = i := by decide +kernel

theorem permutationData_inverse : ∀ p, ∃ q, ∀ i, permutationData q (permutationData p i) = i := by
  decide +kernel

theorem permutationData_swapped : ∀ p i j, sameGroup i j → ∃ q,
    ∀ k, permutationData q k = permutationData p (if k = i then j else if k = j then i else k) := by
  decide +kernel

theorem permutationFacets_sound : ∀ p i,
    (facetData (permutationFacets p i)).2 = (facetData i).2 ∧
    ∀ k, (facetData (permutationFacets p i)).1 (permutationData p k) = (facetData i).1 k := by
  decide +kernel

end BorsukFormal.SevenCertificate
