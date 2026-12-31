/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicLogic

/-! The definitions mean what they should: instances, countermodels to the schemes that fail, and
the need for the hypotheses. -/

namespace DynamicLogicTest.Sanity

open DynamicLogic Formula

/-- The atoms `p` and `q` are `true` and `false`; there is one action `()`. -/
abbrev p : Formula Unit Bool := .atom true

/-- The atom `false`. -/
abbrev q : Formula Unit Bool := .atom false

/-- The only action. -/
abbrev a : Program Unit Bool := .act ()

/-- From 0 one can go to 1, where `p` holds, or to 2, where `q` holds; 1 and 2 are ends. -/
abbrev fork : Model (Fin 3) Unit Bool where
  rel _ s t := s = 0 ∧ t ≠ 0
  val s := {b | b = true ∧ s = 1 ∨ b = false ∧ s = 2}

instance (c : Unit) (s t : Fin 3) : Decidable (fork.rel c s t) :=
  inferInstanceAs (Decidable (s = 0 ∧ t ≠ 0))

instance (s : Fin 3) (b : Bool) : Decidable (b ∈ fork.val s) :=
  inferInstanceAs (Decidable (b = true ∧ s = 1 ∨ b = false ∧ s = 2))

/-- What fails at some state of the fork is not a theorem of PDL. -/
theorem not_provable {φ : Formula Unit Bool} (h : ∃ s, ¬ Holds fork φ s) : ¬ Provable ∅ φ :=
  fun hφ => let ⟨s, hs⟩ := h; hs (hφ.valid _ _ s)

/-! ### Box and diamond -/

example : Holds fork (diamond a p) 0 ∧ ¬ Holds fork (.box a p) 0 := by decide

/-- At an end every box is true and every diamond is false. -/
example : Holds fork (.box a .falsum) 1 ∧ ¬ Holds fork (diamond a verum) 1 := by decide

/-! ### What is not a theorem -/

/-- `φ → [a] φ`, here for `φ = ¬p`: truth need not be preserved, although `⊢ φ` gives `⊢ [a] φ`. -/
example : ¬ Provable ∅ (.imp p.neg (.box a p.neg)) := not_provable (by decide)

/-- `[a] p → ⟨a⟩ p`: a program need not have a run. -/
example : ¬ Provable ∅ (.imp (.box a p) (diamond a p)) := not_provable (by decide)

/-- `⟨a⟩ p → [a] p`: a program can have several runs. -/
example : ¬ Provable ∅ (.imp (diamond a p) (.box a p)) := not_provable (by decide)

/-- `⟨a⟩ p ∧ ⟨a⟩ q → ⟨a⟩ (p ∧ q)`. -/
example : ¬ Provable ∅ (.imp (conj (diamond a p) (diamond a q)) (diamond a (p.conj q))) :=
  not_provable (by decide)

/-- `[a] (p ∨ q) → [a] p ∨ [a] q`. -/
example : ¬ Provable ∅ (.imp (.box a (p.disj q)) (disj (.box a p) (.box a q))) :=
  not_provable (by decide)

/-- `[a ∪ p?] q ↔ [a] q ∨ [p?] q`, with "or" in place of "and". -/
example : ¬ Provable ∅ (.imp (disj (.box a q) (.box (.test p) q)) (.box (.choice a (.test p)) q)) :=
  not_provable (by decide)

/-- `[a] p → [a*] p`: iteration includes no step at all. -/
example : ¬ Provable ∅ (.imp (.box a p) (.box (.star a) p)) :=
  fun h => absurd (h.valid Bool ⟨fun _ _ t => t = true, fun s => {_b | s = true}⟩ false) (by
    simp only [holds_imp, holds_box, rel_star, holds_atom]
    exact fun h => absurd (h (fun t ht => rel_act.mp ht) false .refl) (by simp))

/-- The induction axiom needs `[a*]` in its premise: `p ∧ (p → [a] p) → [a*] p` fails. -/
example : ¬ Provable ∅ (.imp (p.conj (.imp p (.box a p))) (.box (.star a) p)) := by
  intro h
  -- on 0 → 1 → 2 → … with `p` at 0 and 1
  have h := h.valid ℕ ⟨fun _ m n => n = m + 1, fun n => {_b | n < 2}⟩ 0
  simp only [holds_imp, holds_conj, holds_box, rel_star, holds_atom] at h
  have := h ⟨by simp, fun _ t ht => by rw [rel_act.mp ht]; simp⟩ 2
    (.tail (.single (rel_act.mpr rfl)) (rel_act.mpr rfl))
  simp at this

/-! ### Tautologies -/

/-- Boxes count as atoms: `[a] p → [a] p` is an instance of a tautology, `[a] (p → p)` is valid but
not one. -/
example : Tautology (.imp (.box a p) (.box a p)) ∧ ¬ Tautology (.box a (.imp p p)) ∧
    Provable ∅ (.box a (.imp p p)) :=
  ⟨fun _ h => h, fun h => h fun _ => False, .nec a (.taut fun _ h => h)⟩

/-! ### Additional axioms -/

/-- Soundness with premises is not vacuous: `fork` satisfies `p → [a] ⊥`, and then also what
follows from it. -/
example : fork.Satisfies (.imp p (.box (.star a) p)) := by
  have h : ∀ ψ ∈ ({.imp p (.box a p)} : Set (Formula Unit Bool)), fork.Satisfies ψ := by
    rintro _ rfl
    exact (by decide : ∀ s, Holds fork (.imp p (.box a p)) s)
  exact (Provable.loop (.ax rfl)).sound h

/-- From `p` as an additional axiom `[a] p` is derivable, but `p → [a] p` is not a theorem: there is
no deduction theorem for `Provable`. -/
example : Provable {p} (.box a p) ∧ ¬ Provable ∅ (.imp p (.box a p)) := by
  refine ⟨.nec a (.ax rfl), fun h => ?_⟩
  have h := h.valid Bool ⟨fun _ _ t => t = false, fun s => {_b | s = true}⟩ true
  simp only [holds_imp, holds_box, holds_atom] at h
  exact absurd (h (by simp) false (rel_act.mpr rfl)) (by simp)

/-! ### Iteration -/

/-- The unfolding law alone does not determine iteration: if `R` is equality, the relation that
always holds satisfies it, too. -/
example : ∃ R S : Bool → Bool → Prop, (∀ (P : Bool → Prop) (s : Bool),
    (∀ t, S s t → P t) ↔ P s ∧ ∀ u, R s u → ∀ t, S u t → P t) ∧ S ≠ Relation.ReflTransGen R := by
  refine ⟨Eq, fun _ _ => True,
    fun P s => ⟨fun h => ⟨h s trivial, fun u _ => h⟩, fun h => h.2 s rfl⟩, fun h => ?_⟩
  have key : ∀ x, Relation.ReflTransGen Eq false x → x = false := fun x hx => by
    induction hx with
    | refl => rfl
    | tail _ h ih => exact h.symm.trans ih
  exact absurd (key true ((congrFun (congrFun h false) true).mp trivial)) (by decide)

/-- The induction axiom alone does not, either: equality satisfies it for every `R`. -/
example : ∃ R S : Bool → Bool → Prop, (∀ (P : Bool → Prop) (s : Bool),
    (P s ∧ ∀ t, S s t → P t → ∀ u, R t u → P u) → ∀ t, S s t → P t) ∧
      S ≠ Relation.ReflTransGen R :=
  ⟨fun _ _ => True, Eq, fun P s h t hst => hst ▸ h.1, fun h =>
    absurd ((congrFun (congrFun h false) true).mpr (.single trivial)) (by decide)⟩

/-! ### Compactness -/

/-- `not_compact` is about a particular set; satisfiable infinite sets exist as well. -/
example : Satisfiable.{0, 0, 0} (Set.range (boxPow () true)) :=
  ⟨Unit, ⟨fun _ _ _ => False, fun _ => Set.univ⟩, (), by
    rintro _ ⟨_ | n, rfl⟩
    · exact holds_atom.mpr trivial
    · rw [boxPow, Function.iterate_succ_apply', holds_box]
      exact fun t ht => (rel_act.mp ht).elim⟩

/-! ### The decision procedure -/

/-- The states at which `p` is true; the ends satisfy every box; iteration includes no step, so the
start must be in the set as well; a failing test makes every box true. -/
example : check fork p = {1} ∧ check fork (.box a p) = {1, 2} ∧ boxSet fork a {1, 2} = {0, 1, 2} ∧
    boxSet fork (.star a) {1, 2} = {1, 2} ∧ boxSet fork (.star a) {0, 1} = {1} ∧
    boxSet fork (.test p) ∅ = {0, 2} ∧ boxSet fork .abort ∅ = {0, 1, 2} := by decide

/-- The order matters: `p? ; a` has no run at all, and `a ; p?` has one from 0 to 1. -/
example : boxSet fork (.seq (.test p) a) ∅ = {0, 1, 2} ∧
    boxSet fork (.seq a (.test p)) ∅ = {1, 2} := by decide

/-! ### Hoare logic -/

/-- The while rule needs the preservation of the invariant: without it the conclusion is false. -/
example : ¬ fork.Satisfies (triple (p.disj q).neg (.whileDo (p.disj q).neg a)
    ((p.disj q).neg.conj (p.disj q).neg.neg)) := fun h =>
  absurd (h 0) (by decide)

/-- Partial but not total correctness. -/
example : fork.Satisfies (triple verum .abort .falsum) ∧
    ¬ fork.Satisfies (totalTriple verum .abort .falsum) :=
  ⟨Provable.triple_abort.valid _ _, fun h => satisfies_totalTriple_abort.mp h 0 holds_verum⟩

/-- `satisfies_totalTriple_iff` needs determinism: some run of `a` from 0 reaches `p`, but not
all of them do. -/
example : fork.Satisfies (.imp (diamond a verum) (diamond a p)) ∧
    ¬ fork.Satisfies (totalTriple (diamond a verum) a p) ∧ ¬ Functional (Rel fork a) := by
  refine ⟨(by decide : ∀ s, _), fun h => absurd (h 0) (by decide), fun h => ?_⟩
  exact absurd (h 0 1 2 (by decide) (by decide)) (by decide)

/-- Without a decreasing measure a loop need not terminate. -/
example : ¬ ∃ t, Rel (⟨fun _ s t => s = t, fun _ => Set.univ⟩ : Model Unit Unit Bool)
    (.whileDo p a) () t := by
  rintro ⟨t, h⟩
  exact (rel_whileDo.mp h).2 (holds_atom.mpr trivial)

/-! ### Bisimulation -/

/-- The conditions of a bisimulation cannot be dropped: equality of atoms alone is not enough. -/
example : fork.val 0 = (⟨fun _ _ _ => False, fun _ => ∅⟩ : Model Unit Unit Bool).val () ∧
    ¬ ∃ R : Fin 3 → Unit → Prop,
      IsBisimulation fork (⟨fun _ _ _ => False, fun _ => ∅⟩ : Model Unit Unit Bool) R ∧ R 0 () := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun b => by revert b; decide, ?_⟩
  rintro ⟨R, hR, h⟩
  exact (hR.forth_act (a := ()) h (show fork.rel () 0 1 by decide)).elim fun _ h => h.1.elim

end DynamicLogicTest.Sanity
