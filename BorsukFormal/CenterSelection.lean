module

public import BorsukFormal.EnclosingBall
public import BorsukFormal.NormalCenters

@[expose] public section

open Set Metric Bornology MeasureTheory MeasureTheory.Measure

namespace BorsukFormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

structure GoodCenter (K : Set E) (O : E) : Prop where
  inside : K ⊆ ball O (Real.sqrt (1 / 2))
  neighbor_rank : ∀ p ∈ K, BalancedAt K O p → Submodule.span ℝ (NeighborDirections K p) ≠ ⊤
  not_normal : ∀ p ∈ K, BalancedAt K O p → ¬ OuterNormal K p (p - O)

/-- The ball center with both general-position conditions (Lemma 1). -/
theorem exists_goodCenter {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (hd : diam K ≤ 1)
    (μ : Measure E) [IsAddHaarMeasure μ] : ∃ O, GoodCenter K O := by
  obtain ⟨c, hcb⟩ := exists_enclosing_open_ball hK hne hd
  obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  let b := Real.sqrt (1 / 2) - dist p₀ c
  have hb : 0 < b := sub_pos.mpr (hcb hp₀)
  have hinside {O : E} (hO : O ∈ ball c b) : K ⊆ ball O (Real.sqrt (1 / 2)) := by
    intro p hp
    have hpc : dist p c ≤ dist p₀ c := hmax hp
    calc
      dist p O ≤ dist p c + dist c O := dist_triangle _ _ _
      _ < Real.sqrt (1 / 2) := by
        rw [dist_comm c O]
        have hO' : dist O c < b := hO
        dsimp [b] at hO'
        linarith
  let rankBad := {O | ∃ p ∈ K, Submodule.span ℝ (NeighborDirections K p) = ⊤ ∧ BalancedAt K O p}
  let normalBad := {O | ∃ p ∈ K, BalancedAt K O p ∧ OuterNormal K p (p - O) ∧ ‖p - O‖ < 1}
  have hnull : μ (rankBad ∪ normalBad) = 0 :=
    measure_union_null (balanced_fullRank_null hK.isBounded hd μ) (balanced_normal_null hK hne μ)
  have hpositive := isOpen_ball.measure_pos (μ := μ) ⟨c, mem_ball_self hb⟩
  have hne' : ¬ ball c b ⊆ rankBad ∪ normalBad := fun h =>
    hpositive.ne' (measure_mono_null h hnull)
  obtain ⟨O, hO, hObad⟩ := not_subset.mp hne'
  refine ⟨O, hinside hO, ?_, ?_⟩
  · intro p hp hbal hsp
    exact hObad (Or.inl ⟨p, hp, hsp, hbal⟩)
  · intro p hp hbal hn
    apply hObad
    refine Or.inr ⟨p, hp, hbal, hn, ?_⟩
    have hlt : dist p O < Real.sqrt (1 / 2) := hinside hO hp
    rw [dist_eq_norm] at hlt
    exact hlt.trans (Real.sqrt_lt' zero_lt_one |>.mpr (by norm_num))

end BorsukFormal
