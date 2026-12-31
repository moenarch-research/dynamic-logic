/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicLogic.Semantics

/-!
# Bisimulation

A bisimulation between two models relates states with the same atoms such that every step of an
atomic action on one side can be answered by a step of the same action on the other side. The
program operations of PDL are safe for bisimulation: the condition for the atomic actions already
gives it for all programs. And related states satisfy the same formulas. The two statements depend
on each other, because programs contain tests, and are proved by one mutual induction.

Intersection of programs is not safe, so no program of PDL denotes it.

## Main definitions

* `DynamicLogic.IsBisimulation`.

## Main statements

* `DynamicLogic.IsBisimulation.forth`, `DynamicLogic.IsBisimulation.back`: safety.
* `DynamicLogic.IsBisimulation.holds_iff`: invariance of truth.
* `DynamicLogic.not_exists_program_inter`: intersection is not definable.

## References

* J. van Benthem, *Program constructions that are safe for bisimulation*, Studia Logica 60, 1998
* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001, section 2.7
-/

@[expose] public section

namespace DynamicLogic

variable {S T Act Atom : Type*} {M : Model S Act Atom} {N : Model T Act Atom} {R : S → T → Prop}

/-- `R` is a bisimulation between `M` and `N`. The conditions speak about atomic actions only. -/
structure IsBisimulation (M : Model S Act Atom) (N : Model T Act Atom) (R : S → T → Prop) :
    Prop where
  /-- Related states have the same atoms. -/
  val_eq : ∀ {s t}, R s t → M.val s = N.val t
  /-- Steps of an action in `M` are answered in `N`. -/
  forth_act : ∀ {a s t s'}, R s t → M.rel a s s' → ∃ t', N.rel a t t' ∧ R s' t'
  /-- Steps of an action in `N` are answered in `M`. -/
  back_act : ∀ {a s t t'}, R s t → N.rel a t t' → ∃ s', M.rel a s s' ∧ R s' t'

namespace IsBisimulation

/-- The converse of a bisimulation is a bisimulation. -/
theorem symm (h : IsBisimulation M N R) : IsBisimulation N M (fun t s => R s t) :=
  ⟨fun hR => (h.val_eq hR).symm, h.back_act, h.forth_act⟩

mutual

/-- Safety and its mirror image, for one program. -/
theorem safe (hR : IsBisimulation M N R) : ∀ α : Program Act Atom,
    (∀ s t s', R s t → Rel M α s s' → ∃ t', Rel N α t t' ∧ R s' t') ∧
      ∀ s t t', R s t → Rel N α t t' → ∃ s', Rel M α s s' ∧ R s' t'
  | .act a =>
    ⟨fun _ _ _ h h' => by simpa using hR.forth_act h (rel_act.mp h'),
      fun _ _ _ h h' => by simpa using hR.back_act h (rel_act.mp h')⟩
  | .seq α β => by
    refine ⟨fun s t s' h h' => ?_, fun s t t' h h' => ?_⟩
    · obtain ⟨u, hu, hu'⟩ := rel_seq.mp h'
      obtain ⟨x, hx, hR₁⟩ := (safe hR α).1 _ _ _ h hu
      obtain ⟨y, hy, hR₂⟩ := (safe hR β).1 _ _ _ hR₁ hu'
      exact ⟨y, rel_seq.mpr ⟨x, hx, hy⟩, hR₂⟩
    · obtain ⟨u, hu, hu'⟩ := rel_seq.mp h'
      obtain ⟨x, hx, hR₁⟩ := (safe hR α).2 _ _ _ h hu
      obtain ⟨y, hy, hR₂⟩ := (safe hR β).2 _ _ _ hR₁ hu'
      exact ⟨y, rel_seq.mpr ⟨x, hx, hy⟩, hR₂⟩
  | .choice α β => by
    refine ⟨fun s t s' h h' => ?_, fun s t t' h h' => ?_⟩
    · rcases rel_choice.mp h' with h' | h'
      · exact ((safe hR α).1 _ _ _ h h').imp fun _ h => ⟨rel_choice.mpr (.inl h.1), h.2⟩
      · exact ((safe hR β).1 _ _ _ h h').imp fun _ h => ⟨rel_choice.mpr (.inr h.1), h.2⟩
    · rcases rel_choice.mp h' with h' | h'
      · exact ((safe hR α).2 _ _ _ h h').imp fun _ h => ⟨rel_choice.mpr (.inl h.1), h.2⟩
      · exact ((safe hR β).2 _ _ _ h h').imp fun _ h => ⟨rel_choice.mpr (.inr h.1), h.2⟩
  | .star α => by
    refine ⟨fun s t s' h h' => ?_, fun s t t' h h' => ?_⟩
    · induction rel_star.mp h' with
      | refl => exact ⟨t, rel_star.mpr .refl, h⟩
      | tail h₁ h₂ ih =>
        obtain ⟨x, hx, hR₁⟩ := ih (rel_star.mpr h₁)
        obtain ⟨y, hy, hR₂⟩ := (safe hR α).1 _ _ _ hR₁ h₂
        exact ⟨y, rel_star.mpr ((rel_star.mp hx).tail hy), hR₂⟩
    · induction rel_star.mp h' with
      | refl => exact ⟨s, rel_star.mpr .refl, h⟩
      | tail h₁ h₂ ih =>
        obtain ⟨x, hx, hR₁⟩ := ih (rel_star.mpr h₁)
        obtain ⟨y, hy, hR₂⟩ := (safe hR α).2 _ _ _ hR₁ h₂
        exact ⟨y, rel_star.mpr ((rel_star.mp hx).tail hy), hR₂⟩
  | .test φ => by
    refine ⟨fun s t s' h h' => ?_, fun s t t' h h' => ?_⟩
    · obtain ⟨rfl, hφ⟩ := rel_test.mp h'
      exact ⟨t, rel_test.mpr ⟨rfl, (holds_iff hR φ _ _ h).mp hφ⟩, h⟩
    · obtain ⟨rfl, hφ⟩ := rel_test.mp h'
      exact ⟨s, rel_test.mpr ⟨rfl, (holds_iff hR φ _ _ h).mpr hφ⟩, h⟩

/-- Related states satisfy the same formulas. -/
theorem holds_iff (hR : IsBisimulation M N R) :
    ∀ (φ : Formula Act Atom) (s : S) (t : T), R s t → (Holds M φ s ↔ Holds N φ t)
  | .atom a => fun s t h => by rw [holds_atom, holds_atom, hR.val_eq h]
  | .falsum => fun s t _ => by rw [holds_falsum, holds_falsum]
  | .imp φ ψ => fun s t h => by
    rw [holds_imp, holds_imp, holds_iff hR φ s t h, holds_iff hR ψ s t h]
  | .box α φ => fun s t h => by
    rw [holds_box, holds_box]
    constructor
    · intro hs t' ht
      obtain ⟨s', hs', h'⟩ := (safe hR α).2 _ _ _ h ht
      exact (holds_iff hR φ _ _ h').mp (hs s' hs')
    · intro ht s' hs
      obtain ⟨t', ht', h'⟩ := (safe hR α).1 _ _ _ h hs
      exact (holds_iff hR φ _ _ h').mpr (ht t' ht')

end

/-- Safety: runs of every program in `M` are answered in `N`. -/
theorem forth (hR : IsBisimulation M N R) (α : Program Act Atom) {s s' : S} {t : T} (h : R s t)
    (hs : Rel M α s s') : ∃ t', Rel N α t t' ∧ R s' t' :=
  (hR.safe α).1 _ _ _ h hs

/-- Safety: runs of every program in `N` are answered in `M`. -/
theorem back (hR : IsBisimulation M N R) (α : Program Act Atom) {s : S} {t t' : T} (h : R s t)
    (ht : Rel N α t t') : ∃ s', Rel M α s s' ∧ R s' t' :=
  (hR.safe α).2 _ _ _ h ht

end IsBisimulation

/-- Intersection is not a program operation of PDL: for different actions `a` and `b`, no program
denotes in every model the relation of the pairs that are connected by `a` and also by `b`. -/
theorem not_exists_program_inter {a b : Act} (hab : a ≠ b) :
    ¬ ∃ α : Program Act Atom, ∀ (State : Type) (M : Model State Act Atom) (s t : State),
      Rel M α s t ↔ M.rel a s t ∧ M.rel b s t := by
  rintro ⟨α, h⟩
  -- in `M` the actions lead to the same state, in `N` to different ones
  let M : Model (Fin 2) Act Atom := ⟨fun c s t => (c = a ∨ c = b) ∧ s = 0 ∧ t = 1, fun _ => ∅⟩
  let N : Model (Fin 3) Act Atom :=
    ⟨fun c s t => (c = a ∧ s = 0 ∧ t = 1) ∨ (c = b ∧ s = 0 ∧ t = 2), fun _ => ∅⟩
  have hR : IsBisimulation M N fun s t => (s = 0 ↔ t = 0) := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · rintro c s t s' hst ⟨rfl | rfl, rfl, rfl⟩
      · exact ⟨1, .inl ⟨rfl, hst.mp rfl, rfl⟩, by decide⟩
      · exact ⟨2, .inr ⟨rfl, hst.mp rfl, rfl⟩, by decide⟩
    · rintro c s t t' hst (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨1, ⟨.inl rfl, hst.mpr rfl, rfl⟩, by decide⟩
      · exact ⟨1, ⟨.inr rfl, hst.mpr rfl, rfl⟩, by decide⟩
  have hM : Rel M α 0 1 := (h _ M 0 1).mpr ⟨⟨.inl rfl, rfl, rfl⟩, ⟨.inr rfl, rfl, rfl⟩⟩
  obtain ⟨t', ht', -⟩ := hR.forth α (s := 0) (t := 0) (by decide) hM
  obtain ⟨ha, hb⟩ := (h _ N 0 t').mp ht'
  have ha : t' = 1 := ha.elim (·.2.2) fun h => absurd h.1 hab
  have hb : t' = 2 := hb.elim (fun h => absurd h.1.symm hab) (·.2.2)
  exact absurd (ha.symm.trans hb) (by decide)

end DynamicLogic
