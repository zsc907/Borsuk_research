module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace BorsukFormal.Cospherical.ProjectionCertificate

/-- The pair `(a,b)` represents the real number `a + b * √3`. -/
abbrev Q3 := ℚ × ℚ
abbrev Normal := ℚ × ℚ × ℚ
abbrev Point := Q3 × Q3 × Q3

def rational (a : ℚ) : Q3 := (a, 0)
def add (x y : Q3) : Q3 := (x.1 + y.1, x.2 + y.2)
def sub (x y : Q3) : Q3 := (x.1 - y.1, x.2 - y.2)
def scale (a : ℚ) (x : Q3) : Q3 := (a * x.1, a * x.2)
def square (x : Q3) : Q3 := (x.1^2 + 3*x.2^2, 2*x.1*x.2)

def nonneg (x : Q3) : Bool :=
  if 0 ≤ x.1 then
    if 0 ≤ x.2 then true else decide (3*x.2^2 ≤ x.1^2)
  else
    if 0 < x.2 then decide (x.1^2 ≤ 3*x.2^2) else false

def le (x y : Q3) : Bool := nonneg (sub y x)

def dotQ (x y : Normal) : ℚ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def dot (x : Normal) (p : Point) : Q3 :=
  add (scale x.1 p.1) (add (scale x.2.1 p.2.1) (scale x.2.2 p.2.2))

def cross (x y : Normal) : Normal :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

def det (x y z : Normal) : ℚ := dotQ x (cross y z)

structure Row where
  normal : Normal
  bound : Q3

def triples (n : ℕ) : List (Fin n × Fin n × Fin n) :=
  let ix := List.finRange n
  ix.flatMap fun i =>
    (ix.filter (fun j => decide (i < j))).flatMap fun j =>
      (ix.filter (fun k => decide (j < k))).map fun k => (i, j, k)

theorem mem_triples {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    (i, j, k) ∈ triples n := by
  simp only [triples, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange,
    true_and, decide_eq_true_eq]
  exact ⟨i, j, hij, k, hjk, rfl⟩

def solve (a b c : Row) : Option Point :=
  let x := (a.normal.1, b.normal.1, c.normal.1)
  let y := (a.normal.2.1, b.normal.2.1, c.normal.2.1)
  let z := (a.normal.2.2, b.normal.2.2, c.normal.2.2)
  let p := (a.bound.1, b.bound.1, c.bound.1)
  let q := (a.bound.2, b.bound.2, c.bound.2)
  let w := det x y z
  if w = 0 then none else some
    ((det p y z / w, det q y z / w),
     (det x p z / w, det x q z / w),
     (det x y p / w, det x y q / w))

def kernelCandidates (a b c : Normal) : List Normal :=
  let basis : List Normal := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  [cross a b, cross a c, cross b c] ++ basis ++ basis.map (cross a) ++
    basis.map (cross b) ++ basis.map (cross c)

def sound (a b c : Row) : Bool :=
  match solve a b c with
  | some p => decide (dot a.normal p = a.bound ∧ dot b.normal p = b.bound ∧
      dot c.normal p = c.bound)
  | none => (kernelCandidates a.normal b.normal c.normal).any fun v =>
      decide (v ≠ (0, 0, 0) ∧ dotQ a.normal v = 0 ∧ dotQ b.normal v = 0 ∧ dotQ c.normal v = 0)

theorem sound_some {a b c : Row} {p : Point} (hs : sound a b c = true)
    (hp : solve a b c = some p) :
    dot a.normal p = a.bound ∧ dot b.normal p = b.bound ∧ dot c.normal p = c.bound := by
  simpa only [sound, hp, decide_eq_true_eq] using hs

theorem sound_none {a b c : Row} (hs : sound a b c = true) (hp : solve a b c = none) :
    ∃ v : Normal, v ≠ (0, 0, 0) ∧
      dotQ a.normal v = 0 ∧ dotQ b.normal v = 0 ∧ dotQ c.normal v = 0 := by
  rw [sound, hp, List.any_eq_true] at hs
  obtain ⟨v, _, hv⟩ := hs
  exact ⟨v, of_decide_eq_true hv⟩

def feasible (rows : List Row) (p : Point) : Bool :=
  rows.all fun row => le (dot row.normal p) row.bound

def vertices (rows : List Row) : List Point :=
  (((triples rows.length).filterMap (fun (i, j, k) =>
      solve (rows.get i) (rows.get j) (rows.get k))).filter (feasible rows)).eraseDups

def soundSystems (rows : List Row) : Bool :=
  (triples rows.length).all fun (i, j, k) => sound (rows.get i) (rows.get j) (rows.get k)

def distSq (x y : Point) : Q3 :=
  add (square (sub x.1 y.1)) (add (square (sub x.2.1 y.2.1)) (square (sub x.2.2 y.2.2)))

def octahedron : List Row :=
  (([-1, 1] : List ℚ).flatMap fun x =>
    ([-1, 1] : List ℚ).flatMap fun y =>
      ([-1, 1] : List ℚ).map fun z => ⟨(x, y, z), (0, 1/2)⟩)

def lowerFaces : List Row :=
  [⟨(-1, 0, 0), rational (1/2)⟩, ⟨(0, -1, 0), rational (1/2)⟩, ⟨(0, 0, -1), rational (1/2)⟩]

def middle : List Row := octahedron ++ lowerFaces ++
  [⟨(1, 0, 0), rational (1/10)⟩, ⟨(0, 1, 0), rational (1/10)⟩, ⟨(0, 0, 1), rational (1/10)⟩]

def wingBase : List Row :=
  [⟨(-1, 0, 0), rational (-1/10)⟩, ⟨(-1, 1, 0), rational 0⟩, ⟨(-1, 0, 1), rational 0⟩]

def wing : List Row := octahedron ++ lowerFaces ++ wingBase ++ [⟨(0, 1, 1), rational (1/4)⟩]
def cap : List Row := octahedron ++ wingBase ++ [⟨(0, -1, -1), rational (-1/4)⟩]
def centre : Point := (rational (1/4), rational (1/4), rational (1/4))

def middleBound : Q3 := (43/25, -1/2)
def wingBound : Q3 := (1/2, 1/4)
def capBound : Q3 := (17/16, -1/2)

def checkPairBound (rows : List Row) (b : Q3) : Bool :=
  let points := vertices rows
  points.all fun x => points.all fun y => le (distSq x y) b

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem middle_systems : soundSystems middle = true := by decide +kernel
theorem wing_systems : soundSystems wing = true := by decide +kernel
theorem cap_systems : soundSystems cap = true := by decide +kernel

theorem middle_bound : checkPairBound middle middleBound = true := by decide +kernel
theorem wing_bound : checkPairBound wing wingBound = true := by decide +kernel
theorem cap_bound : (vertices cap).all (fun p => le (distSq p centre) capBound) = true := by
  decide +kernel

end BorsukFormal.Cospherical.ProjectionCertificate
