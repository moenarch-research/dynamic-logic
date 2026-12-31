/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicLogic.Hilbert

/-!
# While programs and Hoare logic

The Hoare triple `{φ} α {ψ}` is the formula `φ → [α] ψ`: if `φ` is true and `α` terminates, then `ψ`
is true. This is partial correctness. The rules of Hoare logic are derived rules of the Hilbert
system for PDL. They hold in every single model too, by `Model.provable_theory_iff`.

While programs are the commands `Command`. They are translated to programs of PDL, and the
translation is checked against an independent big-step semantics.

Total correctness adds that `α` terminates. PDL can express only that some run terminates,
`⟨α⟩ ⊤`. For deterministic programs, such as while programs over deterministic actions, this is
termination. For others it is not: `abort ∪ skip` and `skip` have the same terminating runs, so no
formula sees that one branch of the first program fails. The relation of `abort ∪ skip` is even
functional. So it is the program that has to be deterministic, not only its relation.

## Main definitions

* `DynamicLogic.Command`: while programs; `DynamicLogic.Command.toProgram`: their translation.
* `DynamicLogic.BigStep`: the big-step semantics.
* `DynamicLogic.Hoare`: the calculus of Hoare, with derivability in PDL as side condition of the
  rule of consequence.
* `DynamicLogic.triple`, `DynamicLogic.totalTriple`: partial and total correctness as formulas.

## Main statements

* `DynamicLogic.Provable.triple_whileDo` and its neighbours: Hoare's rules are derivable.
* `DynamicLogic.Hoare.provable`: every derivation in Hoare's calculus is one in PDL.
* `DynamicLogic.rel_toProgram_iff_bigStep`: the two semantics of while programs agree.
* `DynamicLogic.functional_toProgram`: the relation of a while program over functional actions is
  functional.
* `DynamicLogic.exists_rel_whileDo`: a loop has a terminating run if its body always has a run that
  decreases along a well-founded relation.
* `DynamicLogic.satisfies_totalTriple_iff`: if the relation of `α` is functional, `totalTriple` is
  equivalent to `φ → ⟨α⟩ ψ`.

## References

* C. A. R. Hoare, *An axiomatic basis for computer programming*, Communications of the ACM 12, 1969
* D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, 2000, chapters 4 and 5
-/

@[expose] public section

universe u v w

namespace DynamicLogic

open Formula Program

variable {Act : Type u} {Atom : Type v} {State : Type w}

/-- `{φ} α {ψ}`, partial correctness: `φ → [α] ψ`. -/
def triple (φ : Formula Act Atom) (α : Program Act Atom) (ψ : Formula Act Atom) :
    Formula Act Atom :=
  .imp φ (.box α ψ)

/-- Total correctness, for deterministic programs: `φ → [α] ψ ∧ ⟨α⟩ ⊤`. For other programs it only
says that some run terminates and that all terminating runs end with `ψ`. -/
def totalTriple (φ : Formula Act Atom) (α : Program Act Atom) (ψ : Formula Act Atom) :
    Formula Act Atom :=
  .imp φ (conj (.box α ψ) (diamond α verum))

variable {M : Model State Act Atom} {Γ : Set (Formula Act Atom)}
variable {α β : Program Act Atom} {φ ψ χ φ' ψ' : Formula Act Atom}

/-- A triple holds in a model if and only if every run of `α` that begins with `φ` ends with `ψ`. -/
theorem satisfies_triple_iff :
    M.Satisfies (triple φ α ψ) ↔ ∀ s t, Holds M φ s → Rel M α s t → Holds M ψ t := by
  simp only [Model.Satisfies, triple, holds_imp, holds_box]
  exact ⟨fun h s t hs => h s hs t, fun h s hs t => h s t hs⟩

/-! ### Hoare's rules as derived rules -/

namespace Provable

/-- The rule for the program that does nothing. -/
theorem triple_skip : Provable Γ (triple φ skip φ) :=
  (boxTest verum φ).of_taut fun v => by
    simp only [triple, skip, propEval_imp, propEval_iff]; tauto

/-- After `abort` anything holds, since there is no after. -/
theorem triple_abort : Provable Γ (triple φ abort ψ) :=
  (boxTest .falsum ψ).of_taut fun v => by
    simp only [triple, abort, propEval_imp, propEval_iff, propEval_falsum]; tauto

/-- The rule of composition. -/
theorem triple_seq (h : Provable Γ (triple φ α χ)) (h' : Provable Γ (triple χ β ψ)) :
    Provable Γ (triple φ (.seq α β) ψ) :=
  (h.imp_trans (box_mono α h')).imp_trans (boxSeq α β ψ).iff_mpr

/-- The rule for nondeterministic choice. -/
theorem triple_choice (h : Provable Γ (triple φ α ψ)) (h' : Provable Γ (triple φ β ψ)) :
    Provable Γ (triple φ (.choice α β) ψ) :=
  (h.of_taut₂ h' fun v => by simp only [triple, propEval_imp, propEval_conj]; tauto).imp_trans
    (boxChoice α β ψ).iff_mpr

/-- The rule for tests: afterwards the test is true. -/
theorem triple_test : Provable Γ (triple φ (.test χ) (φ.conj χ)) :=
  (boxTest χ (φ.conj χ)).of_taut fun v => by
    simp only [triple, propEval_imp, propEval_iff, propEval_conj]; tauto

/-- The rule of consequence. -/
theorem triple_consequence (hφ : Provable Γ (.imp φ' φ)) (h : Provable Γ (triple φ α ψ))
    (hψ : Provable Γ (.imp ψ ψ')) : Provable Γ (triple φ' α ψ') :=
  (hφ.imp_trans h).imp_trans (box_mono α hψ)

/-- The rule for iteration: what `α` preserves, `α*` preserves. -/
theorem triple_star (h : Provable Γ (triple φ α φ)) : Provable Γ (triple φ (.star α) φ) :=
  h.loop

/-- The conditional rule. -/
theorem triple_ite (h : Provable Γ (triple (φ.conj χ) α ψ))
    (h' : Provable Γ (triple (φ.conj χ.neg) β ψ)) : Provable Γ (triple φ (ite χ α β) ψ) :=
  triple_choice (triple_seq triple_test h) (triple_seq triple_test h')

/-- The while rule: if the body preserves the invariant `φ` whenever the condition `χ` is true, then
after the loop `φ` is still true and `χ` is false. -/
theorem triple_whileDo (h : Provable Γ (triple (φ.conj χ) α φ)) :
    Provable Γ (triple φ (whileDo χ α) (φ.conj χ.neg)) :=
  triple_seq (triple_star (triple_seq triple_test h)) triple_test

end Provable

/-! ### While programs -/

/-- While programs over the actions `Act`, with formulas as conditions. -/
inductive Command (Act : Type u) (Atom : Type v) where
  /-- Do nothing. -/
  | skip : Command Act Atom
  /-- An action. -/
  | act : Act → Command Act Atom
  /-- One command after the other. -/
  | seq : Command Act Atom → Command Act Atom → Command Act Atom
  /-- `if φ then c else d`. -/
  | cond : Formula Act Atom → Command Act Atom → Command Act Atom → Command Act Atom
  /-- `while φ do c`. -/
  | loop : Formula Act Atom → Command Act Atom → Command Act Atom

/-- A while program as a program of PDL. -/
def Command.toProgram : Command Act Atom → Program Act Atom
  | .skip => Program.skip
  | .act a => .act a
  | .seq c d => .seq c.toProgram d.toProgram
  | .cond φ c d => Program.ite φ c.toProgram d.toProgram
  | .loop φ c => Program.whileDo φ c.toProgram

/-- `BigStep M c s t`: the command `c`, begun at `s`, ends at `t`. -/
inductive BigStep (M : Model State Act Atom) : Command Act Atom → State → State → Prop where
  /-- Nothing changes. -/
  | skip (s : State) : BigStep M .skip s s
  /-- An action makes one of its steps. -/
  | act {a : Act} {s t : State} : M.rel a s t → BigStep M (.act a) s t
  /-- The second command begins where the first one ends. -/
  | seq {c d : Command Act Atom} {s t u : State} :
    BigStep M c s u → BigStep M d u t → BigStep M (.seq c d) s t
  /-- The condition is true. -/
  | condTrue {φ : Formula Act Atom} {c d : Command Act Atom} {s t : State} :
    Holds M φ s → BigStep M c s t → BigStep M (.cond φ c d) s t
  /-- The condition is false. -/
  | condFalse {φ : Formula Act Atom} {c d : Command Act Atom} {s t : State} :
    ¬ Holds M φ s → BigStep M d s t → BigStep M (.cond φ c d) s t
  /-- The condition is true: run the body and begin again. -/
  | loopTrue {φ : Formula Act Atom} {c : Command Act Atom} {s t u : State} :
    Holds M φ s → BigStep M c s u → BigStep M (.loop φ c) u t → BigStep M (.loop φ c) s t
  /-- The condition is false: stop. -/
  | loopFalse {φ : Formula Act Atom} {c : Command Act Atom} {s : State} :
    ¬ Holds M φ s → BigStep M (.loop φ c) s s

/-- The translation to PDL has the intended runs. -/
theorem rel_toProgram_iff_bigStep {c : Command Act Atom} {s t : State} :
    Rel M c.toProgram s t ↔ BigStep M c s t := by
  constructor
  · intro h
    induction c generalizing s t with
    | skip => exact rel_skip.mp h ▸ .skip s
    | act a => exact .act (rel_act.mp h)
    | seq c d ihc ihd =>
      obtain ⟨u, hu, ht⟩ := rel_seq.mp h
      exact .seq (ihc hu) (ihd ht)
    | cond φ c d ihc ihd =>
      rcases rel_ite.mp h with ⟨hs, h⟩ | ⟨hs, h⟩
      exacts [.condTrue hs (ihc h), .condFalse hs (ihd h)]
    | loop φ c ih =>
      obtain ⟨hst, ht⟩ := rel_whileDo.mp h
      clear h
      induction hst using Relation.ReflTransGen.head_induction_on with
      | refl => exact .loopFalse ht
      | head hsu _ ih' => exact .loopTrue hsu.1 (ih hsu.2) ih'
  · intro h
    induction h with
    | skip s => exact rel_skip.mpr rfl
    | act h => exact rel_act.mpr h
    | seq _ _ ih ih' => exact rel_seq.mpr ⟨_, ih, ih'⟩
    | condTrue hs _ ih => exact rel_ite.mpr (.inl ⟨hs, ih⟩)
    | condFalse hs _ ih => exact rel_ite.mpr (.inr ⟨hs, ih⟩)
    | loopTrue hs _ _ ih ih' =>
      obtain ⟨h, ht⟩ := rel_whileDo.mp ih'
      exact rel_whileDo.mpr ⟨.head ⟨hs, ih⟩ h, ht⟩
    | loopFalse hs => exact rel_whileDo.mpr ⟨.refl, hs⟩

/-- Hoare's calculus for while programs. The axioms for the single actions are taken from `Γ`, and
the rule of consequence may use everything that is derivable from `Γ` in PDL. -/
inductive Hoare (Γ : Set (Formula Act Atom)) :
    Formula Act Atom → Command Act Atom → Formula Act Atom → Prop where
  /-- The rule for `skip`. -/
  | skip (φ : Formula Act Atom) : Hoare Γ φ .skip φ
  /-- An assumption about an action. -/
  | act {φ ψ : Formula Act Atom} {a : Act} : triple φ (.act a) ψ ∈ Γ → Hoare Γ φ (.act a) ψ
  /-- The rule of composition. -/
  | seq {φ χ ψ : Formula Act Atom} {c d : Command Act Atom} :
    Hoare Γ φ c χ → Hoare Γ χ d ψ → Hoare Γ φ (.seq c d) ψ
  /-- The conditional rule. -/
  | cond {φ χ ψ : Formula Act Atom} {c d : Command Act Atom} :
    Hoare Γ (φ.conj χ) c ψ → Hoare Γ (φ.conj χ.neg) d ψ → Hoare Γ φ (.cond χ c d) ψ
  /-- The while rule. -/
  | loop {φ χ : Formula Act Atom} {c : Command Act Atom} :
    Hoare Γ (φ.conj χ) c φ → Hoare Γ φ (.loop χ c) (φ.conj χ.neg)
  /-- The rule of consequence. -/
  | consequence {φ φ' ψ ψ' : Formula Act Atom} {c : Command Act Atom} :
    Provable Γ (.imp φ' φ) → Hoare Γ φ c ψ → Provable Γ (.imp ψ ψ') → Hoare Γ φ' c ψ'

/-- Every derivation in Hoare's calculus is a derivation in PDL. -/
theorem Hoare.provable {c : Command Act Atom} (h : Hoare Γ φ c ψ) :
    Provable Γ (triple φ c.toProgram ψ) := by
  induction h with
  | skip φ => exact .triple_skip
  | act h => exact .ax h
  | seq _ _ ih ih' => exact .triple_seq ih ih'
  | cond _ _ ih ih' => exact .triple_ite ih ih'
  | loop _ ih => exact .triple_whileDo ih
  | consequence hφ _ hψ ih => exact .triple_consequence hφ ih hψ

/-- Soundness of Hoare's calculus for the big-step semantics. -/
theorem Hoare.sound {c : Command Act Atom} (h : Hoare Γ φ c ψ) (hΓ : ∀ χ ∈ Γ, M.Satisfies χ)
    {s t : State} (hs : Holds M φ s) (hst : BigStep M c s t) : Holds M ψ t :=
  satisfies_triple_iff.mp (h.provable.sound hΓ) s t hs (rel_toProgram_iff_bigStep.mpr hst)

/-! ### Termination and determinism -/

/-- A relation is functional when every state has at most one successor. -/
def Functional (r : State → State → Prop) : Prop := ∀ s t t', r s t → r s t' → t = t'

/-- The relation of a while program over functional actions is functional. -/
theorem functional_toProgram (hM : ∀ a, Functional (M.rel a)) (c : Command Act Atom) :
    Functional (Rel M c.toProgram) := by
  intro s t t' h h'
  rw [rel_toProgram_iff_bigStep] at h h'
  induction h generalizing t' with
  | skip s => cases h'; rfl
  | act h => cases h' with | act h' => exact hM _ _ _ _ h h'
  | seq _ _ ih ih' =>
    cases h' with | seq h₁ h₂ => exact ih' _ (ih _ h₁ ▸ h₂)
  | condTrue hs _ ih =>
    cases h' with
    | condTrue _ h' => exact ih _ h'
    | condFalse hn _ => exact absurd hs hn
  | condFalse hn _ ih =>
    cases h' with
    | condTrue hs _ => exact absurd hs hn
    | condFalse _ h' => exact ih _ h'
  | loopTrue hs _ _ ih ih' =>
    cases h' with
    | loopTrue _ h₁ h₂ => exact ih' _ (ih _ h₁ ▸ h₂)
    | loopFalse hn => exact absurd hs hn
  | loopFalse hn =>
    cases h' with
    | loopTrue hs _ _ => exact absurd hs hn
    | loopFalse _ => rfl

/-- `totalTriple φ α ψ` holds in a model if and only if from every state with `φ` all terminating
runs of `α` end with `ψ`, and there is one. -/
theorem satisfies_totalTriple :
    M.Satisfies (totalTriple φ α ψ) ↔ ∀ s, Holds M φ s →
      (∀ t, Rel M α s t → Holds M ψ t) ∧ ∃ t, Rel M α s t := by
  simp [Model.Satisfies, totalTriple, holds_box, holds_diamond]

/-- If the relation of `α` is functional, `totalTriple φ α ψ` is equivalent to `φ → ⟨α⟩ ψ`. -/
theorem satisfies_totalTriple_iff (hα : Functional (Rel M α)) :
    M.Satisfies (totalTriple φ α ψ) ↔ M.Satisfies (.imp φ (diamond α ψ)) := by
  rw [satisfies_totalTriple]
  simp only [Model.Satisfies, holds_imp, holds_diamond]
  constructor
  · intro h s hs
    obtain ⟨h₁, t, ht⟩ := h s hs
    exact ⟨t, ht, h₁ t ht⟩
  · intro h s hs
    obtain ⟨t, ht, hψ⟩ := h s hs
    exact ⟨fun t' ht' => hα s t t' ht ht' ▸ hψ, t, ht⟩

/-- Total correctness implies partial correctness. The converse fails for `abort`. -/
theorem satisfies_triple_of_totalTriple (h : M.Satisfies (totalTriple φ α ψ)) :
    M.Satisfies (triple φ α ψ) :=
  satisfies_triple_iff.mpr fun s t hs => (satisfies_totalTriple.mp h s hs).1 t

/-- `abort` is totally correct for no satisfiable precondition. -/
theorem satisfies_totalTriple_abort :
    M.Satisfies (totalTriple φ abort ψ) ↔ ∀ s, ¬ Holds M φ s := by
  simp [satisfies_totalTriple]

/-- The endless loop has the same runs as `abort`, namely none. -/
theorem rel_whileDo_verum : Rel M (whileDo verum α) = Rel M abort := by
  funext s t
  simp [rel_whileDo]

/-- Termination of loops: suppose that from every state with the invariant `φ` and the condition
`χ` some run of the body ends in a state with `φ` that is smaller in a well-founded relation. Then
from every state with `φ` some run of the loop terminates, with `φ ∧ ¬χ`. -/
theorem exists_rel_whileDo {r : State → State → Prop} (hr : WellFounded r)
    (h : ∀ s, Holds M φ s → Holds M χ s → ∃ t, Rel M α s t ∧ Holds M φ t ∧ r t s) (s : State)
    (hs : Holds M φ s) : ∃ t, Rel M (whileDo χ α) s t ∧ Holds M (φ.conj χ.neg) t := by
  induction s using hr.induction with
  | _ s ih =>
    by_cases hχ : Holds M χ s
    · obtain ⟨u, hsu, hu, hru⟩ := h s hs hχ
      obtain ⟨t, ht, hφ⟩ := ih u hru hu
      obtain ⟨hut, htχ⟩ := rel_whileDo.mp ht
      exact ⟨t, rel_whileDo.mpr ⟨.head ⟨hχ, hsu⟩ hut, htχ⟩, hφ⟩
    · exact ⟨s, rel_whileDo.mpr ⟨.refl, hχ⟩, holds_conj.mpr ⟨hs, holds_neg.mpr hχ⟩⟩

/-! ### Actions as functions -/

/-- The model in which the actions are all functions on the states, and the atoms all properties of
states. Assignments to variables are such functions, if the states are stores. -/
def functionModel (State : Type w) : Model State (State → State) (State → Prop) where
  rel f s t := t = f s
  val s := {p | p s}

/-- In the model of functions, an atom is true at the states that have the property. -/
theorem holds_functionModel_atom {p : State → Prop} {s : State} :
    Holds (functionModel State) (.atom p) s ↔ p s := holds_atom

/-- In the model of functions, an action leads from a state to its value and nowhere else. -/
theorem rel_functionModel_act {f : State → State} {s t : State} :
    Rel (functionModel State) (.act f) s t ↔ t = f s := rel_act

/-- Hoare's axiom of assignment, for an arbitrary function on the states: `{p ∘ f} f {p}`. -/
theorem satisfies_triple_act (f : State → State) (p : State → Prop) :
    (functionModel State).Satisfies (triple (.atom (p ∘ f)) (.act f) (.atom p)) :=
  satisfies_triple_iff.mpr fun s t hs ht => by
    rw [rel_functionModel_act.mp ht]
    exact holds_functionModel_atom.mpr (holds_functionModel_atom.mp hs)

/-- In the model of functions every action is functional. -/
theorem functional_functionModel (f : State → State) :
    Functional ((functionModel State).rel f) :=
  fun _ _ _ h h' => h.trans h'.symm

end DynamicLogic
