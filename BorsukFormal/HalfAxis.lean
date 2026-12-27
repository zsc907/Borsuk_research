module

public import BorsukFormal.EvenSigns
public import BorsukFormal.PolytopeCones

@[expose] public section

open Set
open scoped RealInnerProductSpace BigOperators

namespace BorsukFormal

abbrev AxisIndex := Unit ⊕ ((Fin 6 × Bool) ⊕ SignPattern)

def axisOnly : AxisIndex := Sum.inl ()
def axisPair (k : Fin 6) (b : Bool) : AxisIndex := Sum.inr (Sum.inl (k, b))
def axisFull (s : SignPattern) : AxisIndex := Sum.inr (Sum.inr s)

def axisActive (j : Fin 6) (b : Bool) : AxisIndex → Prop
  | .inl _ => True
  | .inr (.inl (k, _)) => k ≠ j
  | .inr (.inr s) => parityProduct s = -1 ∧ s j = b

instance (j : Fin 6) (b : Bool) (a : AxisIndex) : Decidable (axisActive j b a) := by
  rcases a with _ | (⟨_, _⟩ | _) <;> unfold axisActive <;> infer_instance

def axisInt (j : Fin 6) (b : Bool) : AxisIndex → Fin 6 → ℤ
  | .inl _, i => if i = j then intSign b else 0
  | .inr (.inl (k, c)), i => if i = j then intSign b else if i = k then intSign c else 0
  | .inr (.inr s), i => if i = j then 2 * intSign b else intSign (s i)

noncomputable def axisVector (j : Fin 6) (b : Bool) (a : AxisIndex) : Space 6 :=
  WithLp.toLp 2 (fun i => (axisInt j b a i : ℝ))

theorem axisVector_apply (j : Fin 6) (b : Bool) (a : AxisIndex) (i : Fin 6) :
    axisVector j b a i = (axisInt j b a i : ℝ) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem axis_int_acute : ∀ (j : Fin 6) (b : Bool) (a c : AxisIndex),
    axisActive j b a → axisActive j b c → 0 ≤ ∑ i, axisInt j b a i * axisInt j b c i := by
  decide +kernel

private theorem axis_int_outward : ∀ j b a, axisActive j b a →
    0 < intSign b * axisInt j b a j := by decide +kernel

noncomputable def axisCone (j : Fin 6) (b : Bool) : Set (Space 6) :=
  finiteCone (axisVector j b) (axisActive j b)

theorem axisCone_closed (j : Fin 6) (b : Bool) : IsClosed (axisCone j b) := by
  let L : Space 6 →L[ℝ] ℝ := realSign b • PiLp.proj 2 (fun _ : Fin 6 => ℝ) j
  apply isClosed_finiteCone L
  intro a ha
  change 0 < (intSign b : ℝ) * (axisInt j b a j : ℝ)
  exact_mod_cast (axis_int_outward j b a ha)

theorem axisCone_acute (j : Fin 6) (b : Bool) : ∀ x ∈ axisCone j b, ∀ y ∈ axisCone j b, 0 ≤ ⟪x, y⟫ := by
  apply finiteCone_acute
  intro a c ha hc
  simp only [space_inner_eq_sum, axisVector_apply, ← Int.cast_mul, ← Int.cast_sum]
  exact_mod_cast (axis_int_acute j b a c ha hc)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem mem_axisCone_of_dominant (x : Space 6) (j : Fin 6) {m : ℝ}
    (hm : 0 ≤ m) (hmin : ∀ i, i ≠ j → m ≤ |x i|)
    (ha : 2 * m + (∑ i ∈ Finset.univ.erase j, (|x i| - m)) ≤ |x j|)
    (hodd : m = 0 ∨ parityProduct (signsOf x) = -1) :
    x ∈ axisCone j (signsOf x j) := by
  classical
  let s := signsOf x
  let A := Finset.univ.erase j
  let R := |x j| - (2 * m + ∑ i ∈ A, (|x i| - m))
  let y := axisVector j (s j)
  let c : AxisIndex → ℝ
    | .inl _ => R
    | .inr (.inl (i, b)) => if i ≠ j ∧ b = s i then |x i| - m else 0
    | .inr (.inr t) => if t = s then m else 0
  have hc (a) : 0 ≤ c a := by
    rcases a with _ | (⟨i, b⟩ | t)
    · exact sub_nonneg.mpr ha
    · by_cases h : i ≠ j ∧ b = s i
      · simpa only [c, ite_eq_left h] using sub_nonneg.mpr (hmin i h.1)
      · simp only [c, ite_eq_right h, le_rfl]
    · by_cases h : t = s
      · simpa only [c, ite_eq_left h] using hm
      · simp only [c, ite_eq_right h, le_rfl]
  have hc₀ (a) (hna : ¬ axisActive j (s j) a) : c a = 0 := by
    rcases a with _ | (⟨i, b⟩ | t)
    · exact False.elim (hna trivial)
    · exact ite_eq_right (fun h => hna h.1)
    · by_cases h : t = s
      · subst t
        rcases hodd with he | he
        · simp only [c, ite_true, he]
        · exact False.elim (hna ⟨he, rfl⟩)
      · exact ite_eq_right h
  refine ⟨c, hc, hc₀, ?_⟩
  have hpair (i : Fin 6) : (∑ b : Bool, c (axisPair i b) • y (axisPair i b)) =
      if i = j then 0 else (|x i| - m) • y (axisPair i (s i)) := by
    by_cases hi : i = j
    · subst i
      simp [c, axisPair]
    · rw [ite_eq_right hi, Finset.sum_eq_single (s i)]
      · simp [c, axisPair, hi]
      · intro b _ hb
        simp [c, axisPair, hi, hb]
      · simp
  have hfull : (∑ t : SignPattern, c (axisFull t) • y (axisFull t)) = m • y (axisFull s) := by
    rw [Finset.sum_eq_single s]
    · simp [c, axisFull]
    · intro t _ ht
      simp [c, axisFull, ht]
    · simp
  have hpairs : (∑ i : Fin 6, ∑ b : Bool, c (axisPair i b) • y (axisPair i b)) =
      ∑ i ∈ A, (|x i| - m) • y (axisPair i (s i)) := by
    simp_rw [hpair]
    exact (Finset.sum_erase_add Finset.univ (fun i => if i = j then 0 else
      (|x i| - m) • y (axisPair i (s i))) (Finset.mem_univ j)).symm.trans (by
        simp only [ite_true, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_right (Finset.mem_erase.mp hi).1)
  let F (a : AxisIndex) := c a • y a
  change (∑ a, F a) = x
  rw [Fintype.sum_sum_type]
  have hU : (∑ a : Unit, F (Sum.inl a)) = F axisOnly := Fintype.sum_unique _
  rw [hU]
  rw [Fintype.sum_sum_type]
  have hP : (∑ a : Fin 6 × Bool, F (Sum.inr (Sum.inl a))) = ∑ i : Fin 6, ∑ b : Bool, F (axisPair i b) :=
    Fintype.sum_prod_type _
  rw [hP]
  change R • y axisOnly + ((∑ i : Fin 6, ∑ b : Bool, c (axisPair i b) • y (axisPair i b)) +
    ∑ t : SignPattern, c (axisFull t) • y (axisFull t)) = x
  rw [hpairs, hfull]
  ext i
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hi : i = j
  · subst i
    simp only [y, axisVector_apply, axisOnly, axisPair, axisFull, axisInt, ite_true, Int.cast_mul, Int.cast_ofNat]
    rw [← Finset.sum_mul]
    have hs := sign_times_abs x j
    change (intSign (s j) : ℝ) * |x j| = x j at hs
    dsimp only [R]
    nlinarith only [hs]
  · simp only [y, axisVector_apply, axisOnly, axisPair, axisFull, axisInt, ite_eq_right hi,
      Int.cast_zero, mul_zero, zero_add]
    have hiA : i ∈ A := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem i hiA]
    · simp only [ite_true]
      have hs := sign_times_abs x i
      change (intSign (s i) : ℝ) * |x i| = x i at hs
      nlinarith only [hs]
    · intro k _ hk
      simp [ite_eq_right (Ne.symm hk)]

end BorsukFormal
