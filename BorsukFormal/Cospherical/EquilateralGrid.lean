module

public import BorsukFormal.Cospherical.Recolor

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral

private theorem exists_adjacent_change (f : ℕ → Bool) {i j : ℕ} (h : f i ≠ f j) :
    ∃ k, f k ≠ f (k+1) := by
  by_contra! hn
  have hzero (k : ℕ) : f 0 = f k := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (hn k)
  exact h ((hzero i).symm.trans (hzero j))

private theorem constant_along_columns (s : ℕ → ℕ → Bool)
    (h : ∀ i j, s i j ≠ s i (j+1) →
      s i j = s (i+1) j ∧ s i (j+1) = s (i+1) (j+1))
    (h' : ∀ i j, s (i+1) j ≠ s (i+1) (j+1) →
      s i j = s (i+1) j ∧ s i (j+1) = s (i+1) (j+1))
    {i j : ℕ} (hf : s i j ≠ s i (j+1)) :
    ∀ k, s k j ≠ s k (j+1) := by
  have forward (k : ℕ) (hk : s k j ≠ s k (j+1)) : s (k+1) j ≠ s (k+1) (j+1) := by
    obtain ⟨l, r⟩ := h k j hk
    rwa [← l, ← r]
  have backward (k : ℕ) (hk : s (k+1) j ≠ s (k+1) (j+1)) : s k j ≠ s k (j+1) := by
    obtain ⟨l, r⟩ := h' k j hk
    rwa [l, r]
  have zero (i : ℕ) (hi : s i j ≠ s i (j+1)) : s 0 j ≠ s 0 (j+1) := by
    induction i with
    | zero => exact hi
    | succ i ih => exact ih (backward i hi)
  intro k
  induction k with
  | zero => exact zero i hf
  | succ k ih => exact forward k ih

/-- In a Boolean comparison grid, changes along adjacent rows and columns must meet
in a single square. The statement uses constant extensions of finite rows and columns. -/
theorem exists_square_with_two_changes (s : ℕ → ℕ → Bool)
    (hrow : ∃ i j₀ j₁, s i j₀ ≠ s i j₁)
    (hcol : ∃ j i₀ i₁, s i₀ j ≠ s i₁ j) :
    ∃ i j, (s i j ≠ s i (j+1) ∨ s (i+1) j ≠ s (i+1) (j+1)) ∧
      (s i j ≠ s (i+1) j ∨ s i (j+1) ≠ s (i+1) (j+1)) := by
  by_contra! hn
  have top (i j : ℕ) (hf : s i j ≠ s i (j+1)) :
      s i j = s (i+1) j ∧ s i (j+1) = s (i+1) (j+1) := by
    simpa only [not_or, not_not] using hn i j (Or.inl hf)
  have bottom (i j : ℕ) (hf : s (i+1) j ≠ s (i+1) (j+1)) :
      s i j = s (i+1) j ∧ s i (j+1) = s (i+1) (j+1) := by
    simpa only [not_or, not_not] using hn i j (Or.inr hf)
  have left (j i : ℕ) (hf : s i j ≠ s (i+1) j) :
      s i j = s i (j+1) ∧ s (i+1) j = s (i+1) (j+1) := by
    constructor
    · by_contra he
      exact hf (top i j he).1
    · by_contra he
      exact hf (bottom i j he).1
  have right (j i : ℕ) (hf : s i (j+1) ≠ s (i+1) (j+1)) :
      s i j = s i (j+1) ∧ s (i+1) j = s (i+1) (j+1) := by
    constructor
    · by_contra he
      exact hf (top i j he).2
    · by_contra he
      exact hf (bottom i j he).2
  obtain ⟨i, j₀, j₁, hr⟩ := hrow
  obtain ⟨j, i₀, i₁, hc⟩ := hcol
  obtain ⟨j', hj'⟩ := exists_adjacent_change (s i) hr
  obtain ⟨i', hi'⟩ := exists_adjacent_change (fun k => s k j) hc
  have hs := constant_along_columns s top bottom hj' i'
  have ht := constant_along_columns (fun j i => s i j) left right hi' j'
  exact ht (top i' j' hs).1

end BorsukFormal.Cospherical.Equilateral
