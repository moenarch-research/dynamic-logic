/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

/-!
# Propositional dynamic logic: programs, formulas and relational semantics

Propositional dynamic logic (PDL) has two kinds of expressions that contain each other. Programs are
built from atomic actions by sequence, choice, iteration and tests of formulas. Formulas are built
from atoms by the propositional connectives and by `[α] φ`: after every terminating run of the
program `α`, the formula `φ` is true.

A program denotes a relation between states: `Rel M α s t` says that some run of `α` from `s` ends
in `t`. A program can have several runs, or none. That it can also run for ever cannot be seen from
this relation.

## Main definitions

* `DynamicLogic.Program`, `DynamicLogic.Formula`: the two kinds of expressions.
* `DynamicLogic.Model`: states with a relation for every action and a set of atoms for every state.
* `DynamicLogic.Rel`, `DynamicLogic.Holds`: the meaning of programs and formulas.
* `DynamicLogic.Program.ite`, `DynamicLogic.Program.whileDo`: conditionals and loops, defined from
  tests, choice and iteration.

## References

* M. J. Fischer and R. E. Ladner, *Propositional dynamic logic of regular programs*, Journal of
  Computer and System Sciences 18, 1979
* D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, 2000, chapter 5
-/

@[expose] public section

universe u v w

namespace DynamicLogic

mutual

/-- Programs over the actions `Act` and the atoms `Atom`. -/
inductive Program (Act : Type u) (Atom : Type v) : Type (max u v) where
  /-- An atomic action. -/
  | act : Act → Program Act Atom
  /-- `α ; β`: first `α`, then `β`. -/
  | seq : Program Act Atom → Program Act Atom → Program Act Atom
  /-- `α ∪ β`: one of the two, chosen nondeterministically. -/
  | choice : Program Act Atom → Program Act Atom → Program Act Atom
  /-- `α*`: `α` some finite number of times, possibly not at all. -/
  | star : Program Act Atom → Program Act Atom
  /-- `φ?`: go on if `φ` is true, otherwise fail. -/
  | test : Formula Act Atom → Program Act Atom

/-- Formulas over the actions `Act` and the atoms `Atom`. -/
inductive Formula (Act : Type u) (Atom : Type v) : Type (max u v) where
  /-- An atomic formula. -/
  | atom : Atom → Formula Act Atom
  /-- Falsity. -/
  | falsum : Formula Act Atom
  /-- Implication. -/
  | imp : Formula Act Atom → Formula Act Atom → Formula Act Atom
  /-- `[α] φ`: after every terminating run of `α`, `φ` is true. -/
  | box : Program Act Atom → Formula Act Atom → Formula Act Atom

end

variable {Act : Type u} {Atom : Type v}

namespace Formula

/-- Negation: `φ → ⊥`. -/
def neg (φ : Formula Act Atom) : Formula Act Atom := .imp φ .falsum

/-- Truth: `⊥ → ⊥`. -/
def verum : Formula Act Atom := .imp .falsum .falsum

/-- Conjunction: `¬(φ → ¬ψ)`. -/
def conj (φ ψ : Formula Act Atom) : Formula Act Atom := neg (.imp φ (neg ψ))

/-- Disjunction: `¬φ → ψ`. -/
def disj (φ ψ : Formula Act Atom) : Formula Act Atom := .imp (neg φ) ψ

/-- Equivalence: `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Formula Act Atom) : Formula Act Atom := conj (.imp φ ψ) (.imp ψ φ)

/-- `⟨α⟩ φ`, "some run of `α` ends in a state with `φ`": `¬[α]¬φ`. -/
def diamond (α : Program Act Atom) (φ : Formula Act Atom) : Formula Act Atom :=
  neg (.box α (neg φ))

end Formula

namespace Program

open Formula

/-- The program that does nothing: `⊤?`. -/
def skip : Program Act Atom := .test verum

/-- The program without any terminating run: `⊥?`. -/
def abort : Program Act Atom := .test .falsum

/-- `if φ then α else β`: `(φ? ; α) ∪ (¬φ? ; β)`. -/
def ite (φ : Formula Act Atom) (α β : Program Act Atom) : Program Act Atom :=
  .choice (.seq (.test φ) α) (.seq (.test φ.neg) β)

/-- `while φ do α`: `(φ? ; α)* ; ¬φ?`. -/
def whileDo (φ : Formula Act Atom) (α : Program Act Atom) : Program Act Atom :=
  .seq (.star (.seq (.test φ) α)) (.test φ.neg)

end Program

/-- A model: a relation between states for every action, and the atoms that are true at every
state. -/
structure Model (State : Type w) (Act : Type u) (Atom : Type v) where
  /-- The possible steps of an action. -/
  rel : Act → State → State → Prop
  /-- The atoms that are true at a state. -/
  val : State → Set Atom

variable {State : Type w}

mutual

/-- `Rel M α s t`: some run of the program `α` that begins at `s` ends at `t`. -/
def Rel (M : Model State Act Atom) : Program Act Atom → State → State → Prop
  | .act a => M.rel a
  | .seq α β => fun s t => ∃ u, Rel M α s u ∧ Rel M β u t
  | .choice α β => fun s t => Rel M α s t ∨ Rel M β s t
  | .star α => Relation.ReflTransGen (Rel M α)
  | .test φ => fun s t => s = t ∧ Holds M φ s

/-- `Holds M φ s`: the formula `φ` is true at the state `s` of `M`. -/
def Holds (M : Model State Act Atom) : Formula Act Atom → State → Prop
  | .atom a => fun s => a ∈ M.val s
  | .falsum => fun _ => False
  | .imp φ ψ => fun s => Holds M φ s → Holds M ψ s
  | .box α φ => fun s => ∀ t, Rel M α s t → Holds M φ t

end

section Lemmas

open Formula Program

variable {M : Model State Act Atom} {s t : State} {α β : Program Act Atom} {φ ψ : Formula Act Atom}

@[simp] theorem rel_act {a : Act} : Rel M (.act a) s t ↔ M.rel a s t := by
  rw [Rel]

@[simp] theorem rel_seq : Rel M (.seq α β) s t ↔ ∃ u, Rel M α s u ∧ Rel M β u t := by
  rw [Rel]

@[simp] theorem rel_choice : Rel M (.choice α β) s t ↔ Rel M α s t ∨ Rel M β s t := by
  rw [Rel]

/-- Iteration is the reflexive transitive closure. -/
theorem rel_star : Rel M (.star α) s t ↔ Relation.ReflTransGen (Rel M α) s t := by
  rw [Rel]

@[simp] theorem rel_test : Rel M (.test φ) s t ↔ s = t ∧ Holds M φ s := by
  rw [Rel]

@[simp] theorem holds_atom {a : Atom} : Holds M (.atom a) s ↔ a ∈ M.val s := by
  rw [Holds]

@[simp] theorem holds_falsum : Holds M .falsum s ↔ False := by
  rw [Holds]

@[simp] theorem holds_imp : Holds M (.imp φ ψ) s ↔ (Holds M φ s → Holds M ψ s) := by
  rw [Holds]

/-- The truth condition of `[α] φ`: every run of `α` from `s` ends in a state with `φ`. -/
theorem holds_box : Holds M (.box α φ) s ↔ ∀ t, Rel M α s t → Holds M φ t := by
  rw [Holds]

@[simp] theorem holds_neg : Holds M φ.neg s ↔ ¬ Holds M φ s := by
  rw [neg, holds_imp, holds_falsum]

@[simp] theorem holds_verum : Holds M verum s := by
  simp [verum]

@[simp] theorem holds_conj : Holds M (φ.conj ψ) s ↔ Holds M φ s ∧ Holds M ψ s := by
  simp [conj]

@[simp] theorem holds_disj : Holds M (φ.disj ψ) s ↔ Holds M φ s ∨ Holds M ψ s := by
  simp [disj, or_iff_not_imp_left]

@[simp] theorem holds_iff : Holds M (φ.iff ψ) s ↔ (Holds M φ s ↔ Holds M ψ s) := by
  simp [Formula.iff, iff_iff_implies_and_implies]

/-- The truth condition of `⟨α⟩ φ`: some run of `α` from `s` ends in a state with `φ`. -/
theorem holds_diamond : Holds M (diamond α φ) s ↔ ∃ t, Rel M α s t ∧ Holds M φ t := by
  simp [diamond, holds_box]

@[simp] theorem rel_skip : Rel M skip s t ↔ s = t := by
  simp [skip]

@[simp] theorem rel_abort : ¬ Rel M abort s t := by
  simp [abort]

/-- A run of `if φ then α else β` is a run of `α` from a state with `φ`, or a run of `β` from a
state without. -/
theorem rel_ite : Rel M (Program.ite φ α β) s t ↔
    Holds M φ s ∧ Rel M α s t ∨ ¬ Holds M φ s ∧ Rel M β s t := by
  simp only [Program.ite, rel_choice, rel_seq, rel_test, holds_neg]
  constructor
  · rintro (⟨_, ⟨rfl, h⟩, h'⟩ | ⟨_, ⟨rfl, h⟩, h'⟩)
    exacts [.inl ⟨h, h'⟩, .inr ⟨h, h'⟩]
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [.inl ⟨s, ⟨rfl, h⟩, h'⟩, .inr ⟨s, ⟨rfl, h⟩, h'⟩]

/-- A loop runs its body from states with `φ`, some number of times, and ends in a state without
`φ`. -/
theorem rel_whileDo : Rel M (whileDo φ α) s t ↔
    Relation.ReflTransGen (fun x y => Holds M φ x ∧ Rel M α x y) s t ∧ ¬ Holds M φ t := by
  have h : Rel M (.seq (.test φ) α) = fun x y => Holds M φ x ∧ Rel M α x y := by
    funext x y
    simp only [rel_seq, rel_test, eq_iff_iff]
    constructor
    · rintro ⟨_, ⟨rfl, h⟩, h'⟩
      exact ⟨h, h'⟩
    · exact fun ⟨h, h'⟩ => ⟨x, ⟨rfl, h⟩, h'⟩
  simp only [whileDo, rel_seq, rel_star, h, rel_test, holds_neg]
  constructor
  · rintro ⟨_, h, rfl, h'⟩
    exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => ⟨t, h, rfl, h'⟩

/-- The unfolding of a loop. -/
theorem rel_whileDo_iff_ite :
    Rel M (whileDo φ α) s t ↔ Rel M (Program.ite φ (.seq α (whileDo φ α)) skip) s t := by
  rw [rel_ite, rel_whileDo]
  simp only [rel_seq, rel_whileDo, rel_skip]
  constructor
  · rintro ⟨h, ht⟩
    rcases h.cases_head with rfl | ⟨u, ⟨hs, hsu⟩, hut⟩
    · exact .inr ⟨ht, rfl⟩
    · exact .inl ⟨hs, u, hsu, hut, ht⟩
  · rintro (⟨hs, u, hsu, hut, ht⟩ | ⟨hs, rfl⟩)
    · exact ⟨.head ⟨hs, hsu⟩ hut, ht⟩
    · exact ⟨.refl, hs⟩

end Lemmas

/-- `φ` is true at every state of `M`. -/
def Model.Satisfies (M : Model State Act Atom) (φ : Formula Act Atom) : Prop := ∀ s, Holds M φ s

/-- `φ` is valid: it is true at every state of every model with states in `Type w`. -/
def Valid (φ : Formula Act Atom) : Prop :=
  ∀ (State : Type w) (M : Model State Act Atom), M.Satisfies φ

end DynamicLogic
