/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicLogic.Semantics
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Function.Iterate

/-!
# Deciding truth in finite models

If a model has finitely many states and its actions and atoms are decidable, truth of formulas and
the relations of programs are decidable. The procedure computes with sets of states: `boxSet M α A`
is the set of the states from which every run of `α` ends in `A`. For `α*` it iterates
`X ↦ A ∩ boxSet M α X`, beginning with all states, as often as there are states.

This decides truth in a given model. It does not decide validity.

## Main definitions

* `DynamicLogic.check`: the set of the states at which a formula is true.
* `DynamicLogic.boxSet`: the weakest precondition of a set of states.

## Main statements

* `DynamicLogic.mem_check`, `DynamicLogic.mem_boxSet`: correctness.
* `DynamicLogic.decidableHolds`, `DynamicLogic.decidableRel`: the resulting instances.
-/

@[expose] public section

namespace DynamicLogic

/-- Iterating a decreasing monotone function from the full set as often as there are elements leads
to a fixed point. -/
theorem iterate_card_univ_fixed {α : Type*} [Fintype α] {f : Finset α → Finset α}
    (hf : Monotone f) :
    f (f^[Fintype.card α] Finset.univ) = f^[Fintype.card α] Finset.univ := by
  have hsub : ∀ n, f (f^[n] Finset.univ) ⊆ f^[n] Finset.univ := fun n => by
    induction n with
    | zero => exact Finset.subset_univ _
    | succ n ih => rw [Function.iterate_succ_apply']; exact hf ih
  have hshrink : ∀ n, f (f^[n] Finset.univ) = f^[n] Finset.univ ∨
      (f^[n] Finset.univ).card + n ≤ Fintype.card α := fun n => by
    induction n with
    | zero => exact .inr (Finset.card_le_univ _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f (f^[n] Finset.univ) = f^[n] Finset.univ
      · exact .inl (congrArg f h)
      · have := Finset.card_lt_card ((hsub n).ssubset_of_ne h)
        exact .inr (by have := ih.resolve_left h; omega)
  refine (hshrink _).elim id fun h => ?_
  have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega :
    (f^[Fintype.card α] Finset.univ).card ≤ 0))
  exact Finset.Subset.antisymm (hsub _) (hempty ▸ Finset.empty_subset _)

variable {State Act Atom : Type*} [Fintype State] [DecidableEq State]
variable (M : Model State Act Atom) [∀ a s t, Decidable (M.rel a s t)]
variable [∀ s a, Decidable (a ∈ M.val s)]

mutual

/-- The states from which every run of the program ends in the given set. -/
def boxSet : Program Act Atom → Finset State → Finset State
  | .act a => fun A => Finset.univ.filter fun s => ∀ t, M.rel a s t → t ∈ A
  | .seq α β => fun A => boxSet α (boxSet β A)
  | .choice α β => fun A => boxSet α A ∩ boxSet β A
  | .star α => fun A => (fun X => A ∩ boxSet α X)^[Fintype.card State] Finset.univ
  | .test φ => fun A => (check φ)ᶜ ∪ A

/-- The states at which the formula is true. -/
def check : Formula Act Atom → Finset State
  | .atom a => Finset.univ.filter fun s => a ∈ M.val s
  | .falsum => ∅
  | .imp φ ψ => (check φ)ᶜ ∪ check ψ
  | .box α φ => boxSet α (check φ)

end

mutual

/-- `boxSet` computes the weakest precondition. -/
theorem mem_boxSet : ∀ (α : Program Act Atom) (A : Finset State) (s : State),
    s ∈ boxSet M α A ↔ ∀ t, Rel M α s t → t ∈ A
  | .act a => fun A s => by simp [boxSet]
  | .seq α β => fun A s => by
    rw [boxSet, mem_boxSet α]
    simp only [mem_boxSet β, rel_seq]
    exact ⟨fun h t ⟨u, hu, ht⟩ => h u hu t ht, fun h u hu t ht => h t ⟨u, hu, ht⟩⟩
  | .choice α β => fun A s => by
    rw [boxSet, Finset.mem_inter, mem_boxSet α, mem_boxSet β]
    simp only [rel_choice, or_imp, forall_and]
  | .test φ => fun A s => by
    rw [boxSet, Finset.mem_union, Finset.mem_compl, mem_check φ]
    simp only [rel_test]
    constructor
    · rintro h t ⟨rfl, hφ⟩
      exact h.resolve_left (not_not.mpr hφ)
    · intro h
      by_cases hφ : Holds M φ s
      exacts [.inr (h s ⟨rfl, hφ⟩), .inl hφ]
  | .star α => fun A s => by
    have hα := mem_boxSet α
    have hmono : Monotone fun X => A ∩ boxSet M α X := fun X Y h s hs => by
      simp only [Finset.mem_inter, hα] at hs ⊢
      exact ⟨hs.1, fun t ht => h (hs.2 t ht)⟩
    have hfix := iterate_card_univ_fixed hmono
    rw [boxSet]
    simp only [rel_star]
    constructor
    · intro hs t ht
      have hstep : ∀ x, x ∈ (fun X => A ∩ boxSet M α X)^[Fintype.card State] Finset.univ →
          x ∈ A ∧ ∀ y, Rel M α x y →
            y ∈ (fun X => A ∩ boxSet M α X)^[Fintype.card State] Finset.univ := fun x hx => by
        rw [← hfix] at hx
        simpa only [Finset.mem_inter, hα] using hx
      refine (hstep t ?_).1
      induction ht with
      | refl => exact hs
      | tail _ h ih => exact (hstep _ ih).2 _ h
    · intro h
      have : ∀ n x, (∀ t, Relation.ReflTransGen (Rel M α) x t → t ∈ A) →
          x ∈ (fun X => A ∩ boxSet M α X)^[n] Finset.univ := fun n => by
        induction n with
        | zero => exact fun _ _ => Finset.mem_univ _
        | succ n ih =>
          intro x hx
          rw [Function.iterate_succ_apply']
          simp only [Finset.mem_inter, hα]
          exact ⟨hx x .refl, fun y hy => ih y fun t ht => hx t (.head hy ht)⟩
      exact this _ s h

/-- `check` computes the states at which a formula is true. -/
theorem mem_check : ∀ (φ : Formula Act Atom) (s : State), s ∈ check M φ ↔ Holds M φ s
  | .atom a => fun s => by simp [check]
  | .falsum => fun s => by simp [check]
  | .imp φ ψ => fun s => by
    rw [check, Finset.mem_union, Finset.mem_compl, mem_check φ, mem_check ψ, holds_imp]
    exact imp_iff_not_or.symm
  | .box α φ => fun s => by
    rw [check, mem_boxSet α, holds_box]
    simp only [mem_check φ]

end

/-- Truth at a state of a finite model is decidable. -/
instance decidableHolds (φ : Formula Act Atom) (s : State) : Decidable (Holds M φ s) :=
  decidable_of_iff _ (mem_check M φ s)

/-- Whether a program has a run between two states of a finite model is decidable. -/
instance decidableRel (α : Program Act Atom) (s t : State) : Decidable (Rel M α s t) :=
  decidable_of_iff (s ∉ boxSet M α {t}ᶜ) <| by
    rw [mem_boxSet]
    simp

end DynamicLogic
