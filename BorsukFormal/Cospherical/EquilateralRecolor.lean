module

public import BorsukFormal.Cospherical.EquilateralGrid
import Mathlib.Tactic

@[expose] public section

namespace BorsukFormal.Cospherical.Equilateral

open Set Relation

/-- Reachability can be represented by a sequence eventually constant at its last member. -/
theorem ReflTransGen.exists_sequence {α : Type*} {r : α → α → Prop}
    {x y : α} (h : ReflTransGen r x y) :
    ∃ f : ℕ → α, ∃ n : ℕ, f 0 = x ∧ f n = y ∧ ∀ i, r (f i) (f (i+1)) ∨ f i = f (i+1) := by
  induction h with
  | refl => exact ⟨fun _ => x, 0, rfl, rfl, fun _ => Or.inr rfl⟩
  | @tail y z h hy ih =>
    obtain ⟨f, n, h₀, hn, hs⟩ := ih
    let g i := if i ≤ n then f i else z
    have hg₀ : g 0 = x := by simp [g, h₀]
    have hgz : g (n+1) = z := by simp [g]
    refine ⟨g, n+1, hg₀, hgz, ?_⟩
    intro i
    rcases lt_trichotomy i n with hl | he | hh
    · simpa only [g, if_pos hl.le, if_pos (by omega : i+1 ≤ n)] using hs i
    · subst i
      exact Or.inl (by simpa [g, hn] using hy)
    · exact Or.inr (by simp [g, not_le.mpr hh, show ¬ i+1 ≤ n by omega])

section Coloring

variable {α : Type*} (E : α → α → Prop) (color : α → Fin 4)
  (F G L R start inside : Set α)

/-- Active vertices sit on opposite sides, each with the initial color of the
other side's prescribed vertices. -/
def recolorLeft : Set α := {x | x ∈ L ∧ x ∉ F ∧ x ∉ G ∧ color x = 0}
def recolorRight : Set α := {x | x ∈ R ∧ x ∉ F ∧ x ∉ G ∧ color x = 1}

variable {E color F G L R start inside}

theorem exists_recolor_path
    (hSymm : Symmetric E)
    (hSep : Disjoint L R) (hFL : F ⊆ L) (hGR : G ⊆ R)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ¬ E x y) (hG : ∀ x ∈ G, ∀ y ∈ G, ¬ E x y)
    (hBase : ∀ x y, x ∉ F → x ∉ G → y ∉ F → y ∉ G → E x y → color x ≠ color y)
    (hStart : start ⊆ recolorLeft color F G L ∪ recolorRight color F G R)
    (hStartIn : start ⊆ inside)
    (hFBlock : ∀ x ∈ F, ∀ y, y ∉ F → y ∉ G → E x y → color y = 1 → y ∈ start)
    (hGBlock : ∀ x ∈ G, ∀ y, y ∉ F → y ∉ G → E x y → color y = 0 → y ∈ start)
    (hLNear : ∀ x ∈ L ∩ inside, ∀ y, E x y → y ∈ R)
    (hRNear : ∀ x ∈ R ∩ inside, ∀ y, E x y → y ∈ L)
    (hBad : ¬ ∃ c : α → Fin 4, ∀ x y, E x y → c x ≠ c y) :
    let A := recolorLeft color F G L
    let B := recolorRight color F G R
    ∃ x ∈ start, ∃ y ∉ inside,
      ReflTransGen (fun a b => E a b ∧ a ∈ inside ∧
        ((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A))) x y := by
  classical
  let A := recolorLeft color F G L
  let B := recolorRight color F G R
  let step a b := E a b ∧ a ∈ inside ∧ ((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A))
  let reachable y := ∃ x ∈ start, ReflTransGen step x y
  change ∃ x ∈ start, ∃ y ∉ inside, ReflTransGen step x y
  by_contra! hn
  have reachIn {x : α} (hx : reachable x) : x ∈ inside := by
    obtain ⟨s, hs, h⟩ := hx
    by_contra hb
    exact hn s hs x hb h
  have reachActive {x : α} (hx : reachable x) : x ∈ A ∪ B := by
    obtain ⟨s, hs, h⟩ := hx
    cases h with
    | refl => exact hStart hs
    | tail h ha => exact ha.2.2.elim (fun hh => Or.inr hh.2) (fun hh => Or.inl hh.2)
  have reachStart {x : α} (hx : x ∈ start) : reachable x := ⟨x, hx, .refl⟩
  have reachStep {x y : α} (hx : reachable x) (he : step x y) : reachable y := by
    rcases hx with ⟨s, hs, h⟩
    exact ⟨s, hs, h.tail he⟩
  have hDisj {x : α} (hl : x ∈ L) (hr : x ∈ R) : False := Set.disjoint_left.mp hSep hl hr
  let paint x :=
    if x ∈ F then 1 else if x ∈ G then 0
    else if reachable x then Equiv.swap 0 1 (color x) else color x
  have hpaintF {x} (hx : x ∈ F) : paint x = 1 := by simp [paint, hx]
  have hpaintG {x} (hx : x ∈ G) : paint x = 0 := by
    simp [paint, hx, show x ∉ F from fun h => hDisj (hFL h) (hGR hx)]
  have hpaintA {x} (hx : x ∈ A) (hr : reachable x) : paint x = 1 := by
    rcases hx with ⟨_, h1, h2, h3⟩
    simp [paint, h1, h2, hr, h3]
  have hpaintB {x} (hx : x ∈ B) (hr : reachable x) : paint x = 0 := by
    rcases hx with ⟨_, h1, h2, h3⟩
    simp [paint, h1, h2, hr, h3]
  have hpaintElse {x} (hx : x ∉ F) (hy : x ∉ G) (hr : ¬ reachable x) : paint x = color x := by
    simp [paint, hx, hy, hr]
  have noF {x y} (hx : x ∈ F) (he : E x y) (h : paint x = paint y) : False := by
    by_cases hyF : y ∈ F
    · exact hF x hx y hyF he
    by_cases hyG : y ∈ G
    · rw [hpaintF hx, hpaintG hyG] at h
      exact (by decide : (1 : Fin 4) ≠ 0) h
    by_cases hr : reachable y
    · rcases reachActive hr with hA | hB
      · exact hDisj (hFL hx) (hLNear y ⟨hA.1, reachIn hr⟩ x (hSymm he))
      · rw [hpaintF hx, hpaintB hB hr] at h
        exact (by decide : (1 : Fin 4) ≠ 0) h
    · rw [hpaintF hx, hpaintElse hyF hyG hr] at h
      exact hr (reachStart (hFBlock x hx y hyF hyG he h.symm))
  have noG {x y} (hx : x ∈ G) (he : E x y) (h : paint x = paint y) : False := by
    by_cases hyF : y ∈ F
    · exact noF hyF (hSymm he) h.symm
    by_cases hyG : y ∈ G
    · exact hG x hx y hyG he
    by_cases hr : reachable y
    · rcases reachActive hr with hA | hB
      · rw [hpaintG hx, hpaintA hA hr] at h
        exact (by decide : (0 : Fin 4) ≠ 1) h
      · exact hDisj (hRNear y ⟨hB.1, reachIn hr⟩ x (hSymm he)) (hGR hx)
    · rw [hpaintG hx, hpaintElse hyF hyG hr] at h
      exact hr (reachStart (hGBlock x hx y hyF hyG he h.symm))
  have noReachElse {x y} (hx : reachable x) (hyF : y ∉ F) (hyG : y ∉ G)
      (hy : ¬ reachable y) (he : E x y) (h : paint x = paint y) : False := by
    rw [hpaintElse hyF hyG hy] at h
    rcases reachActive hx with hA | hB
    · rw [hpaintA hA hx] at h
      exact hy (reachStep hx ⟨he, reachIn hx, Or.inl
        ⟨hA, hLNear x ⟨hA.1, reachIn hx⟩ y he, hyF, hyG, h.symm⟩⟩)
    · rw [hpaintB hB hx] at h
      exact hy (reachStep hx ⟨he, reachIn hx, Or.inr
        ⟨hB, hRNear x ⟨hB.1, reachIn hx⟩ y he, hyF, hyG, h.symm⟩⟩)
  apply hBad
  refine ⟨paint, ?_⟩
  intro x y he h
  by_cases hxF : x ∈ F
  · exact noF hxF he h
  by_cases hyF : y ∈ F
  · exact noF hyF (hSymm he) h.symm
  by_cases hxG : x ∈ G
  · exact noG hxG he h
  by_cases hyG : y ∈ G
  · exact noG hyG (hSymm he) h.symm
  by_cases hx : reachable x <;> by_cases hy : reachable y
  · simp only [paint, if_neg hxF, if_neg hxG, if_pos hx, if_neg hyF, if_neg hyG, if_pos hy] at h
    exact hBase x y hxF hxG hyF hyG he ((Equiv.swap 0 1).injective h)
  · exact noReachElse hx hyF hyG hy he h
  · exact noReachElse hy hxF hxG hx (hSymm he) h.symm
  · exact hBase x y hxF hxG hyF hyG he
      ((hpaintElse hxF hxG hx).symm.trans (h.trans (hpaintElse hyF hyG hy)))

end Coloring

end BorsukFormal.Cospherical.Equilateral
