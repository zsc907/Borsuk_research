module

public import BorsukFormal.Cospherical.Core
import Mathlib.Tactic

@[expose] public section

namespace BorsukFormal.Cospherical

variable {α : Type*}

def ProperFive (edge : α → α → Prop) (color : α → Fin 5) : Prop :=
  ∀ x y, edge x y → color x ≠ color y

def TransferColor := {i : Fin 5 // i = 1 ∨ i = 3 ∨ i = 4}

private theorem TransferColor.ne_zero (i : TransferColor) : i.1 ≠ 0 := by
  obtain ⟨i, hi⟩ := i
  change i ≠ 0
  rcases hi with rfl | rfl | rfl <;> decide

/-- If the color-0 neighbors cannot all be moved, one sees every transfer color. -/
theorem exists_blocked_neighbor {edge : α → α → Prop} (symm : ∀ ⦃x y⦄, edge x y → edge y x)
    (loopless : ∀ x, ¬ edge x x) (p : α) (color : α → Fin 5)
    (off_p : ∀ x y, x ≠ p → y ≠ p → edge x y → color x ≠ color y)
    (bad : ¬ ∃ c, ProperFive edge c) :
    ∃ x, x ≠ p ∧ color x = 0 ∧ edge p x ∧
      ∀ i : TransferColor, ∃ z, z ≠ p ∧ color z = i.1 ∧ edge x z := by
  classical
  by_contra hb
  let move (x : α) := x ≠ p ∧ color x = 0 ∧ edge p x
  have hs (x : {x // move x}) :
      ∃ i : TransferColor, ∀ z, z ≠ p → edge x.1 z → color z ≠ i.1 := by
    have hn : ¬ ∀ i : TransferColor, ∃ z, z ≠ p ∧ color z = i.1 ∧ edge x.1 z :=
      fun hh => hb ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hh⟩
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact ⟨i, fun z hz he heq => hi ⟨z, hz, heq, he⟩⟩
  choose spare hspare using hs
  let f (x : α) : Fin 5 :=
    if x = p then 0 else if hx : move x then (spare ⟨x, hx⟩).1 else color x
  have fp : f p = 0 := by simp [f]
  have moved (x : α) (hx : move x) : f x = (spare ⟨x, hx⟩).1 := by
    simp only [f, ite_eq_right hx.1, dite_eq_left hx]
  have kept (x : α) (hx : x ≠ p) (hm : ¬ move x) : f x = color x := by
    simp only [f, ite_eq_right hx, dite_eq_right hm]
  have neighbor (x : α) (he : edge p x) : f x ≠ 0 := by
    have hx : x ≠ p := fun h => loopless p (h ▸ he)
    by_cases hm : move x
    · rw [moved x hm]
      exact (spare ⟨x, hm⟩).ne_zero
    · rw [kept x hx hm]
      exact fun h => hm ⟨hx, h, he⟩
  apply bad
  refine ⟨f, ?_⟩
  intro x y he
  by_cases hx : x = p
  · subst x
    exact fp ▸ Ne.symm (neighbor y he)
  by_cases hy : y = p
  · subst y
    exact fp ▸ neighbor x (symm he)
  by_cases mx : move x <;> by_cases my : move y
  · exact False.elim (off_p x y hx hy he (mx.2.1.trans my.2.1.symm))
  · rw [moved x mx, kept y hy my]
    exact Ne.symm (hspare ⟨x, mx⟩ y hy he)
  · rw [kept x hx mx, moved y my]
    exact hspare ⟨y, my⟩ x hx (symm he)
  · rw [kept x hx mx, kept y hy my]
    exact off_p x y hx hy he

def AwayFrom (p q o x : α) : Prop := x ≠ p ∧ x ≠ q ∧ x ≠ o

/-- Insert a triangle in colors 0, 1, and 4. Failure produces an edge between
the two groups that must both move to color 4. -/
theorem exists_cross_blocker {edge : α → α → Prop} (symm : ∀ ⦃x y⦄, edge x y → edge y x)
    (loopless : ∀ x, ¬ edge x x) {p q o : α} (hpq : p ≠ q)
    (hpo : p ≠ o) (hqo : q ≠ o) (color : α → Fin 5)
    (base_ne4 : ∀ x, color x ≠ 4)
    (outside : ∀ x y, AwayFrom p q o x → AwayFrom p q o y → edge x y → color x ≠ color y)
    (noBoth : ∀ x, AwayFrom p q o x → edge x o → ¬ edge x p ∧ ¬ edge x q)
    (bad : ¬ ∃ c, ProperFive edge c) :
    ∃ x y, AwayFrom p q o x ∧ AwayFrom p q o y ∧ color x = 0 ∧ color y = 1 ∧
      edge x p ∧ edge y q ∧ edge x y := by
  classical
  by_contra hb
  let moveP (x : α) := AwayFrom p q o x ∧ color x = 0 ∧ edge x p
  let moveQ (x : α) := AwayFrom p q o x ∧ color x = 1 ∧ edge x q
  let f (x : α) : Fin 5 :=
    if x = p then 0 else if x = q then 1 else if x = o ∨ moveP x ∨ moveQ x then 4 else color x
  have fp : f p = 0 := by simp [f]
  have fq : f q = 1 := by simp [f, hpq.symm]
  have fo : f o = 4 := by simp [f, hpo.symm, hqo.symm]
  have moved (x : α) (hx : AwayFrom p q o x) (hm : moveP x ∨ moveQ x) : f x = 4 := by
    simp [f, hx.1, hx.2.1, hm]
  have kept (x : α) (hx : AwayFrom p q o x) (hm : ¬ (moveP x ∨ moveQ x)) : f x = color x := by
    simp [f, hx.1, hx.2.1, hx.2.2, hm]
  have at_p (x : α) (he : edge x p) : f x ≠ 0 := by
    by_cases hp : x = p
    · exact False.elim (loopless p (hp ▸ he))
    by_cases hq : x = q
    · simp [hq, fq]
    by_cases ho : x = o
    · simp [ho, fo]
    have hx : AwayFrom p q o x := ⟨hp, hq, ho⟩
    by_cases hm : moveP x ∨ moveQ x
    · rw [moved x hx hm]; decide
    · rw [kept x hx hm]
      exact fun h => hm (Or.inl ⟨hx, h, he⟩)
  have at_q (x : α) (he : edge x q) : f x ≠ 1 := by
    by_cases hp : x = p
    · simp [hp, fp]
    by_cases hq : x = q
    · exact False.elim (loopless q (hq ▸ he))
    by_cases ho : x = o
    · simp [ho, fo]
    have hx : AwayFrom p q o x := ⟨hp, hq, ho⟩
    by_cases hm : moveP x ∨ moveQ x
    · rw [moved x hx hm]; decide
    · rw [kept x hx hm]
      exact fun h => hm (Or.inr ⟨hx, h, he⟩)
  have at_o (x : α) (he : edge x o) : f x ≠ 4 := by
    by_cases hp : x = p
    · simp [hp, fp]
    by_cases hq : x = q
    · simp [hq, fq]
    by_cases ho : x = o
    · exact False.elim (loopless o (ho ▸ he))
    have hx : AwayFrom p q o x := ⟨hp, hq, ho⟩
    have hn := noBoth x hx he
    rw [kept x hx (fun hm => hm.elim (fun h => hn.1 h.2.2) (fun h => hn.2 h.2.2))]
    exact base_ne4 x
  apply bad
  refine ⟨f, ?_⟩
  intro x y he
  by_cases hxp : x = p
  · subst x; rw [fp]; exact Ne.symm (at_p y (symm he))
  by_cases hxq : x = q
  · subst x; rw [fq]; exact Ne.symm (at_q y (symm he))
  by_cases hxo : x = o
  · subst x; rw [fo]; exact Ne.symm (at_o y (symm he))
  by_cases hyp : y = p
  · subst y; rw [fp]; exact at_p x he
  by_cases hyq : y = q
  · subst y; rw [fq]; exact at_q x he
  by_cases hyo : y = o
  · subst y; rw [fo]; exact at_o x he
  have hx : AwayFrom p q o x := ⟨hxp, hxq, hxo⟩
  have hy : AwayFrom p q o y := ⟨hyp, hyq, hyo⟩
  by_cases mx : moveP x ∨ moveQ x <;> by_cases my : moveP y ∨ moveQ y
  · exfalso
    rcases mx with mx | mx <;> rcases my with my | my
    · exact outside x y hx hy he (mx.2.1.trans my.2.1.symm)
    · exact hb ⟨x, y, hx, hy, mx.2.1, my.2.1, mx.2.2, my.2.2, he⟩
    · exact hb ⟨y, x, hy, hx, my.2.1, mx.2.1, my.2.2, mx.2.2, symm he⟩
    · exact outside x y hx hy he (mx.2.1.trans my.2.1.symm)
  · rw [moved x hx mx, kept y hy my]; exact Ne.symm (base_ne4 y)
  · rw [kept x hx mx, moved y hy my]; exact base_ne4 x
  · rw [kept x hx mx, kept y hy my]; exact outside x y hx hy he

end BorsukFormal.Cospherical
