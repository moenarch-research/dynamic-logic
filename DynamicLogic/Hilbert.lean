/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicLogic.Laws

/-!
# A Hilbert system for propositional dynamic logic

The system has the propositional tautologies and Segerberg's axioms, with modus ponens and
necessitation as rules. `Provable Γ φ` allows the formulas in `Γ` as additional axioms. They are
used like axioms, also under necessitation, so soundness is about models in which `Γ` is true at
every state. There is no deduction theorem: `[α] φ` is derivable from `φ`, but `φ → [α] φ` is in
general not a theorem. With `Γ = ∅` this is the usual notion of a theorem of PDL.

The system is sound. That it is complete for `Γ = ∅` (Kozen and Parikh) is not proved here.

## Main definitions

* `DynamicLogic.Tautology`: an instance of a propositional tautology, in which boxes count as atoms.
* `DynamicLogic.Provable`: derivability.

## Main statements

* `DynamicLogic.Provable.sound`: what is derivable from `Γ` is true wherever `Γ` is.
* `DynamicLogic.not_provable_falsum`: the system is consistent.
* `DynamicLogic.Provable.loop`: the rule of invariance, from `φ → [α] φ` to `φ → [α*] φ`.
* `DynamicLogic.Provable.box_star_box_star`: `[α*] φ → [α*] [α*] φ` is derivable.

## References

* K. Segerberg, *A completeness theorem in the modal logic of programs*, 1977
* D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, 2000, chapter 5
* D. Kozen and R. Parikh, *An elementary proof of the completeness of PDL*, Theoretical Computer
  Science 14, 1981
-/

@[expose] public section

universe u v w

namespace DynamicLogic

open Formula Program

variable {Act : Type u} {Atom : Type v}

/-- The truth value of a formula, given truth values for the atoms and the formulas `[α] φ`. -/
def propEval (v : Formula Act Atom → Prop) : Formula Act Atom → Prop
  | .atom a => v (.atom a)
  | .falsum => False
  | .imp φ ψ => propEval v φ → propEval v ψ
  | .box α φ => v (.box α φ)

/-- `φ` is an instance of a propositional tautology: it is true for all truth values of the atoms
and of the formulas `[α] ψ` in it. -/
def Tautology (φ : Formula Act Atom) : Prop := ∀ v, propEval v φ

section propEval

variable {v : Formula Act Atom → Prop} {φ ψ : Formula Act Atom}

@[simp] theorem propEval_falsum : propEval v .falsum ↔ False := Iff.rfl

@[simp] theorem propEval_imp : propEval v (.imp φ ψ) ↔ (propEval v φ → propEval v ψ) := Iff.rfl

@[simp] theorem propEval_neg : propEval v φ.neg ↔ ¬ propEval v φ := Iff.rfl

@[simp] theorem propEval_verum : propEval v verum := id

@[simp] theorem propEval_conj : propEval v (φ.conj ψ) ↔ propEval v φ ∧ propEval v ψ := by
  simp [conj]

@[simp] theorem propEval_disj : propEval v (φ.disj ψ) ↔ propEval v φ ∨ propEval v ψ := by
  simp [disj, or_iff_not_imp_left]

@[simp] theorem propEval_iff : propEval v (φ.iff ψ) ↔ (propEval v φ ↔ propEval v ψ) := by
  simp [Formula.iff, iff_iff_implies_and_implies]

/-- Truth at a state is a propositional truth value. -/
theorem propEval_holds {State : Type w} (M : Model State Act Atom) (s : State)
    (φ : Formula Act Atom) : propEval (fun ψ => Holds M ψ s) φ ↔ Holds M φ s := by
  match φ with
  | .atom a => rfl
  | .falsum => simp
  | .imp φ ψ => rw [propEval_imp, holds_imp, propEval_holds M s φ, propEval_holds M s ψ]
  | .box α φ => rfl

/-- Tautologies are valid. -/
theorem Tautology.valid (h : Tautology φ) : Valid.{u, v, w} φ :=
  fun _ M s => (propEval_holds M s φ).mp (h _)

end propEval

/-- `Provable Γ φ`: the formula `φ` is derivable from the additional axioms `Γ`. -/
inductive Provable (Γ : Set (Formula Act Atom)) : Formula Act Atom → Prop where
  /-- The additional axioms. -/
  | ax {φ : Formula Act Atom} : φ ∈ Γ → Provable Γ φ
  /-- Propositional tautologies. -/
  | taut {φ : Formula Act Atom} : Tautology φ → Provable Γ φ
  /-- `[α] (φ → ψ) → ([α] φ → [α] ψ)`. -/
  | boxImp (α : Program Act Atom) (φ ψ : Formula Act Atom) :
    Provable Γ (.imp (.box α (.imp φ ψ)) (.imp (.box α φ) (.box α ψ)))
  /-- `[α ; β] φ ↔ [α] [β] φ`. -/
  | boxSeq (α β : Program Act Atom) (φ : Formula Act Atom) :
    Provable Γ (.iff (.box (.seq α β) φ) (.box α (.box β φ)))
  /-- `[α ∪ β] φ ↔ [α] φ ∧ [β] φ`. -/
  | boxChoice (α β : Program Act Atom) (φ : Formula Act Atom) :
    Provable Γ (.iff (.box (.choice α β) φ) (conj (.box α φ) (.box β φ)))
  /-- `[ψ?] φ ↔ (ψ → φ)`. -/
  | boxTest (ψ φ : Formula Act Atom) : Provable Γ (.iff (.box (.test ψ) φ) (.imp ψ φ))
  /-- `[α*] φ ↔ φ ∧ [α] [α*] φ`. -/
  | boxStar (α : Program Act Atom) (φ : Formula Act Atom) :
    Provable Γ (.iff (.box (.star α) φ) (conj φ (.box α (.box (.star α) φ))))
  /-- `φ ∧ [α*] (φ → [α] φ) → [α*] φ`. -/
  | induction (α : Program Act Atom) (φ : Formula Act Atom) :
    Provable Γ (.imp (φ.conj (.box (.star α) (.imp φ (.box α φ)))) (.box (.star α) φ))
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Act Atom} : Provable Γ (.imp φ ψ) → Provable Γ φ → Provable Γ ψ
  /-- Necessitation. -/
  | nec (α : Program Act Atom) {φ : Formula Act Atom} : Provable Γ φ → Provable Γ (.box α φ)

variable {Γ Δ : Set (Formula Act Atom)} {α β : Program Act Atom} {φ ψ χ : Formula Act Atom}

/-- Soundness: what is derivable from `Γ` is true at every state of every model in which `Γ` is
true at every state. -/
theorem Provable.sound (h : Provable Γ φ) {State : Type w} {M : Model State Act Atom}
    (hΓ : ∀ ψ ∈ Γ, M.Satisfies ψ) : M.Satisfies φ := by
  induction h with
  | ax h => exact hΓ _ h
  | taut h => exact h.valid _ M
  | boxImp α φ ψ => exact valid_box_imp α φ ψ _ M
  | boxSeq α β φ => exact valid_box_seq α β φ _ M
  | boxChoice α β φ => exact valid_box_choice α β φ _ M
  | boxTest ψ φ => exact valid_box_test φ ψ _ M
  | boxStar α φ => exact valid_box_star α φ _ M
  | induction α φ => exact valid_induction α φ _ M
  | mp _ _ ih ih' => exact fun s => holds_imp.mp (ih s) (ih' s)
  | nec _ _ ih => exact fun s => holds_box.mpr fun t _ => ih t

/-- The theorems of PDL are valid. -/
theorem Provable.valid (h : Provable ∅ φ) : Valid.{u, v, w} φ :=
  fun _ _ => h.sound fun _ h => h.elim

/-- The formulas that are true at every state of `M`. -/
def Model.theory {State : Type w} (M : Model State Act Atom) : Set (Formula Act Atom) :=
  {φ | M.Satisfies φ}

/-- The theory of a model is closed under derivation. So every derived rule of the system is a rule
about each single model as well. -/
theorem Model.provable_theory_iff {State : Type w} {M : Model State Act Atom} :
    Provable M.theory φ ↔ M.Satisfies φ :=
  ⟨fun h => h.sound fun _ h => h, fun h => .ax (show φ ∈ M.theory from h)⟩

/-- The system is consistent. -/
theorem not_provable_falsum : ¬ Provable (∅ : Set (Formula Act Atom)) .falsum := fun h =>
  holds_falsum.mp (h.valid Unit ⟨fun _ _ _ => True, fun _ => ∅⟩ ())

namespace Provable

/-! ### Derived rules -/

/-- More axioms prove more. -/
theorem mono (hΓ : Γ ⊆ Δ) (h : Provable Γ φ) : Provable Δ φ := by
  induction h with
  | ax h => exact .ax (hΓ h)
  | taut h => exact .taut h
  | boxImp => exact .boxImp ..
  | boxSeq => exact .boxSeq ..
  | boxChoice => exact .boxChoice ..
  | boxTest => exact .boxTest ..
  | boxStar => exact .boxStar ..
  | induction => exact .induction ..
  | mp _ _ ih ih' => exact ih.mp ih'
  | nec α _ ih => exact .nec α ih

/-- Propositional reasoning from one premise. -/
theorem of_taut (h : Provable Γ φ) (ht : Tautology (.imp φ ψ)) : Provable Γ ψ :=
  (taut ht).mp h

/-- Propositional reasoning from two premises. -/
theorem of_taut₂ (h : Provable Γ φ) (h' : Provable Γ ψ) (ht : Tautology (.imp φ (.imp ψ χ))) :
    Provable Γ χ :=
  ((taut ht).mp h).mp h'

theorem imp_trans (h : Provable Γ (.imp φ ψ)) (h' : Provable Γ (.imp ψ χ)) :
    Provable Γ (.imp φ χ) :=
  h.of_taut₂ h' fun v => by simp only [propEval_imp]; tauto

theorem conj_intro (h : Provable Γ φ) (h' : Provable Γ ψ) : Provable Γ (φ.conj ψ) :=
  h.of_taut₂ h' fun v => by simp only [propEval_imp, propEval_conj]; tauto

theorem iff_mp (h : Provable Γ (φ.iff ψ)) : Provable Γ (.imp φ ψ) :=
  h.of_taut fun v => by simp only [propEval_imp, propEval_iff]; tauto

theorem iff_mpr (h : Provable Γ (φ.iff ψ)) : Provable Γ (.imp ψ φ) :=
  h.of_taut fun v => by simp only [propEval_imp, propEval_iff]; tauto

/-- Monotonicity: from `φ → ψ` to `[α] φ → [α] ψ`. -/
theorem box_mono (α : Program Act Atom) (h : Provable Γ (.imp φ ψ)) :
    Provable Γ (.imp (.box α φ) (.box α ψ)) :=
  (boxImp α φ ψ).mp (.nec α h)

/-- `[α] (φ ∧ ψ) ↔ [α] φ ∧ [α] ψ`. It is often listed as an axiom, but it is derivable. -/
theorem box_conj (α : Program Act Atom) (φ ψ : Formula Act Atom) :
    Provable Γ (.iff (.box α (φ.conj ψ)) (conj (.box α φ) (.box α ψ))) := by
  have h₁ : Provable Γ (.imp (.box α (φ.conj ψ)) (.box α φ)) :=
    box_mono α (taut fun v => by simp only [propEval_imp, propEval_conj]; tauto)
  have h₂ : Provable Γ (.imp (.box α (φ.conj ψ)) (.box α ψ)) :=
    box_mono α (taut fun v => by simp only [propEval_imp, propEval_conj]; tauto)
  have h₃ : Provable Γ (.imp (.box α φ) (.box α (.imp ψ (φ.conj ψ)))) :=
    box_mono α (taut fun v => by simp only [propEval_imp, propEval_conj]; tauto)
  have h₄ : Provable Γ (.imp (.box α φ) (.imp (.box α ψ) (.box α (φ.conj ψ)))) :=
    h₃.imp_trans (boxImp ..)
  exact (h₁.conj_intro (h₂.conj_intro h₄)).of_taut fun v => by
    simp only [propEval_imp, propEval_conj, propEval_iff]; tauto

/-- `[α*] φ → φ`. -/
theorem box_star_imp (α : Program Act Atom) (φ : Formula Act Atom) :
    Provable Γ (.imp (.box (.star α) φ) φ) :=
  (boxStar α φ).of_taut fun v => by simp only [propEval_imp, propEval_conj, propEval_iff]; tauto

/-- `[α*] φ → [α] [α*] φ`. -/
theorem box_star_imp_box (α : Program Act Atom) (φ : Formula Act Atom) :
    Provable Γ (.imp (.box (.star α) φ) (.box α (.box (.star α) φ))) :=
  (boxStar α φ).of_taut fun v => by simp only [propEval_imp, propEval_conj, propEval_iff]; tauto

/-- The rule of invariance: from `φ → [α] φ` to `φ → [α*] φ`. -/
theorem loop (h : Provable Γ (.imp φ (.box α φ))) : Provable Γ (.imp φ (.box (.star α) φ)) :=
  (nec (.star α) h).of_taut₂ (induction α φ) fun v => by
    simp only [propEval_imp, propEval_conj]; tauto

/-- `[α*] φ → [α*] [α*] φ`. -/
theorem box_star_box_star (α : Program Act Atom) (φ : Formula Act Atom) :
    Provable Γ (.imp (.box (.star α) φ) (.box (.star α) (.box (.star α) φ))) :=
  loop (box_star_imp_box α φ)

end Provable

end DynamicLogic
