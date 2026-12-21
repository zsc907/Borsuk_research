module

public import FixedPointTheorems.brouwer
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section

namespace BorsukFormal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev ClosedUnitBall (d : ℕ) := Metric.closedBall (0 : Space d) (1 : ℝ)

/-- The exact form of Brouwer used by the polytope covering argument. -/
theorem closedUnitBall_fixedPoint (d : ℕ) (f : C(ClosedUnitBall d, ClosedUnitBall d)) :
    ∃ x, f x = x := by
  exact brouwer_fixed_point _ (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ f

end BorsukFormal
