/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicLogic
import Mathlib.Data.Fintype.Prod

/-!
# Which colour is the last bean?

A can contains black and white coffee beans. As long as there are at least two, you draw two of
them without looking.

* If both are white or both are black, you throw them away and put one black bean into the can.
* If one is black and one is white, you throw the black one away and put the white one back.

With every round there is one bean less, so in the end one is left. Which colour does it have?
It seems to depend on luck. But it depends only on what was in the can at the beginning.

This is a small program that makes random choices. **Dynamic logic** is a language for claims about
such programs. It has two forms:

* `[α] φ` says that `φ` is true after *every* run of the program `α` that comes to an end;
* `⟨α⟩ φ` says that *some* run of `α` ends with `φ`.

In Lean they are written `.box α φ` and `diamond α φ`.
-/

namespace DynamicLogicTest.Tour

open DynamicLogic Formula

/-!
# A program is a set of arrows

Here are all the ways in which the game can go with two black and two white beans.

```figure
s22 (0,1) "2 black, 2 white" .accent
s30 (0,0) "3 black"
s12 (1.6,1) "1 black, 2 white"
s20 (1.6,0) "2 black"
s02 (3.2,1) "2 white"
s10 (3.2,0) "1 black" .mark
s22 -> s30
s22 -> s12 "other"
s12 -> s20
s12 -> s02 "mixed"
s30 -> s20 "two black"
s20 -> s10 "two black"
s02 -> s10
caption: An arrow upwards means that two white beans were drawn. The arrow “other” stands for two
draws with the same effect: two black beans, or one of each. Every path ends with one black bean.
```

A **model** gives the states and, for every action, the arrows between them. It also says which
basic facts are true in which state.
-/

/-- The three possible draws. -/
inductive Draw | twoWhite | twoBlack | mixed

/-- Three facts about a can. -/
inductive Fact | atLeastTwo | someWhite | oddWhite

/-- A state is a pair: the number of black beans and the number of white beans. -/
def can : Model (ℕ × ℕ) Draw Fact where
  rel
    | .twoWhite, s, t => 2 ≤ s.2 ∧ t = (s.1 + 1, s.2 - 2)
    | .twoBlack, s, t => 2 ≤ s.1 ∧ t = (s.1 - 1, s.2)
    | .mixed, s, t => 1 ≤ s.1 ∧ 1 ≤ s.2 ∧ t = (s.1 - 1, s.2)
  val s := {f | match f with
    | .atLeastTwo => 2 ≤ s.1 + s.2
    | .someWhite => 1 ≤ s.2
    | .oddWhite => s.2 % 2 = 1}

/-!
Bigger programs are built from actions: `α ; β` is one after the other, `α ∪ β` is one of the two,
`α*` is `α` any number of times, and `φ?` goes on only if `φ` is true. Loops need nothing new:
`while φ do α` is `(φ? ; α)* ; ¬φ?`.
-/

/-- One round: one of the three draws. -/
abbrev draw : Program Draw Fact :=
  .choice (.act .twoWhite) (.choice (.act .twoBlack) (.act .mixed))

abbrev atLeastTwo : Formula Draw Fact := .atom .atLeastTwo

/-- The whole game. -/
abbrev game : Program Draw Fact := .whileDo atLeastTwo draw

/-!
If there are only finitely many states, truth can be computed. So we take the same can with at most
four beans of each colour. Then Lean can check claims about all runs with `decide`.
-/

abbrev someWhite : Formula Draw Fact := .atom .someWhite

def smallCan : Model (Fin 5 × Fin 5) Draw Fact where
  rel a s t := can.rel a (s.1, s.2) (t.1, t.2)
  val s := can.val (s.1, s.2)

instance (a : Draw) (s t : Fin 5 × Fin 5) : Decidable (smallCan.rel a s t) := by
  cases a <;> unfold smallCan can <;> infer_instance

instance (s : Fin 5 × Fin 5) (f : Fact) : Decidable (f ∈ smallCan.val s) := by
  cases f <;> unfold smallCan can <;> simp only [Set.mem_ofPred_eq] <;> infer_instance

/-- With two black and two white beans, every run of the game ends without a white bean. -/
example : Holds smallCan (.box game someWhite.neg) (2, 2) := by decide +kernel

/-- After one round, there may or may not be a white bean left. -/
example : Holds smallCan (diamond draw someWhite) (2, 2) ∧
    Holds smallCan (diamond draw someWhite.neg) (2, 2) := by decide +kernel

/-!
# Look for what does not change

For a can of any size one cannot try all runs. One needs an **invariant**, something that every
round leaves as it was. White beans leave the can only in pairs. So if their number is odd, it
stays odd, and if it is even, it stays even.
-/

abbrev oddWhite : Formula Draw Fact := .atom .oddWhite

/-- If the number of white beans is odd, then it is odd after every draw. -/
theorem draw_keeps_odd : can.Satisfies (triple oddWhite draw oddWhite) := by
  rw [satisfies_triple_iff]
  rintro ⟨b, w⟩ t hs ht
  simp only [rel_choice, rel_act, holds_atom, can, Set.mem_ofPred_eq] at *
  rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> dsimp only <;> omega

/-!
The formula `φ → [α] ψ` is called a **Hoare triple** and is written `triple φ α ψ`. The while rule
says: if the body of a loop preserves `φ` whenever the condition `χ` is true, then after the loop
`φ` is still true, and `χ` is false. `Provable Γ` means that there is a formal derivation which may
use the formulas in `Γ`.
-/

example {Act Atom : Type} {Γ : Set (Formula Act Atom)} {φ χ : Formula Act Atom}
    {α : Program Act Atom} (h : Provable Γ (triple (φ.conj χ) α φ)) :
    Provable Γ (triple φ (.whileDo χ α) (φ.conj χ.neg)) :=
  h.triple_whileDo

/-- The same with the facts about our can as `Γ`. After the game, the number of white beans is
odd, and there are fewer than two beans. -/
theorem game_keeps_odd :
    can.Satisfies (triple oddWhite game (oddWhite.conj atLeastTwo.neg)) := by
  refine Model.provable_theory_iff.mp (Provable.triple_whileDo ?_)
  refine .triple_consequence (.taut fun v => ?_) (.ax draw_keeps_odd)
    (.taut fun _ h => h)
  simp only [propEval_imp, propEval_conj]
  exact And.left

/-- So if the number of white beans is odd at the beginning, the last bean is white. -/
example {s t : ℕ × ℕ} (hs : s.2 % 2 = 1) (ht : Rel can game s t) : t = (0, 1) := by
  have h := satisfies_triple_iff.mp game_keeps_odd s t (holds_atom.mpr hs) ht
  obtain ⟨odd, few⟩ := holds_conj.mp h
  replace odd : t.2 % 2 = 1 := holds_atom.mp odd
  replace few : ¬ 2 ≤ t.1 + t.2 := fun h => holds_neg.mp few (holds_atom.mpr h)
  exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-!
# Two axioms pin down “any number of times”

The while rule is not an axiom here. It is derived from the axioms of Segerberg, and two of these
are about iteration:

* `[α*] φ ↔ φ ∧ [α] [α*] φ`: no round at all, or one round and then again any number;
* `φ ∧ [α*] (φ → [α] φ) → [α*] φ`: mathematical induction, with rounds in place of numbers.

Do they say enough about `α*`? Yes. Let `R` be the arrows of `α`. If some relation `S` satisfies
both laws for all properties `P` of states, then `S` connects two states exactly if one can get from
one to the other in finitely many steps of `R`.
-/

example {State : Type} {R S : State → State → Prop} :
    ((∀ (P : State → Prop) (s : State),
        (∀ t, S s t → P t) ↔ P s ∧ ∀ u, R s u → ∀ t, S u t → P t) ∧
      ∀ (P : State → Prop) (s : State),
        (P s ∧ ∀ t, S s t → P t → ∀ u, R t u → P u) → ∀ t, S s t → P t) ↔
    S = Relation.ReflTransGen R :=
  eq_reflTransGen_iff

/-!
# A program that never ends keeps every promise

Somebody changes the condition of the loop to “while there is a white bean”. If a single white bean
is left, the condition is true, but no draw is possible. The program has no run that comes to an
end. So *everything* is true after every such run, even `⊥`, which is never true.
-/

abbrev badGame : Program Draw Fact := .whileDo someWhite draw

example : Holds smallCan (.box badGame .falsum) (0, 1) := by decide +kernel

/-!
That is why a triple is called *partial* correctness. One also has to show that the program comes
to an end. For the real game this holds for every can: some run reaches a state with fewer than two
beans. The proof uses `exists_rel_whileDo`, which asks for something that gets smaller in every
round. Here it is the number of beans.
-/

/-- If there are two beans, some draw is possible, and one bean less is left. -/
theorem draw_removes_one (s : ℕ × ℕ) (hs : 2 ≤ s.1 + s.2) :
    ∃ t, Rel can draw s t ∧ t.1 + t.2 < s.1 + s.2 := by
  simp only [rel_choice, rel_act, can]
  by_cases hw : 2 ≤ s.2
  · exact ⟨_, .inl ⟨hw, rfl⟩, by dsimp only; omega⟩
  by_cases hb : 2 ≤ s.1
  · exact ⟨_, .inr (.inl ⟨hb, rfl⟩), by dsimp only; omega⟩
  · exact ⟨_, .inr (.inr ⟨by omega, by omega, rfl⟩), by dsimp only; omega⟩

example (s : ℕ × ℕ) : ∃ t, Rel can game s t := by
  have h := exists_rel_whileDo (M := can) (φ := verum) (χ := atLeastTwo) (α := draw)
    (measure fun s : ℕ × ℕ => s.1 + s.2).wf (fun s _ hs =>
      let ⟨t, ht, less⟩ := draw_removes_one s (holds_atom.mp hs)
      ⟨t, ht, holds_verum, less⟩) s holds_verum
  exact h.imp fun _ => And.left

/-!
“Some run” is all that the language can say. Take the program that tosses a coin and then either
stops or gets stuck. Its arrows are the same as those of the program that does nothing, so no
formula can tell the two apart.
-/

example : Rel can (.choice .abort .skip) = Rel can .skip := rel_abort_choice .skip can

/-!
# No finite number of tests is enough

Suppose that `p` is true now, after one step, after two steps, and so on. Then it is true after any
number of steps, `[a*] p`. That needs all of the infinitely many premises. Any finite number of them
is compatible with `¬ [a*] p`. Logicians say that the logic is **not compact**.
-/

example (a : Draw) (p : Fact) :
    let Γ : Set (Formula Draw Fact) :=
      insert (neg (.box (.star (.act a)) (.atom p))) (Set.range (boxPow a p))
    ¬ Satisfiable.{0, 0, 0} Γ ∧ ∀ Δ ⊆ Γ, Δ.Finite → Satisfiable.{0, 0, 0} Δ :=
  not_compact a p

/-!
So no sound system of finite derivations can draw all conclusions from infinitely many premises
about a state. For single formulas the axioms are known to be complete: they prove everything that
is valid. The library proves the other direction, that everything provable is valid
(`Provable.valid`). Completeness is not proved here.
-/

end DynamicLogicTest.Tour
