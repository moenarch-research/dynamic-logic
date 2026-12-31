/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicLogic

/-! Worked examples: Euclid's algorithm proved correct in Hoare logic, a counter checked by
`decide`, and a program that may fail. -/

namespace DynamicLogicTest

open DynamicLogic Formula

/-! ### Euclid's algorithm by subtraction -/

/-- The store: two natural numbers. -/
abbrev Store := ℕ × ℕ

/-- Subtract the smaller number from the larger one until they are equal. -/
def euclid : Command (Store → Store) (Store → Prop) :=
  .loop (.atom fun s => s.1 ≠ s.2) <|
    .cond (.atom fun s => s.2 < s.1) (.act fun s => (s.1 - s.2, s.2))
      (.act fun s => (s.1, s.2 - s.1))

/-- Both numbers are positive and their greatest common divisor is `g`. -/
def invariant (g : ℕ) (s : Store) : Prop := s.1.gcd s.2 = g ∧ 0 < s.1 ∧ 0 < s.2

/-- The invariant holds before an action if it holds after it. -/
theorem act_rule (f : Store → Store) (p : Store → Prop)
    (φ : Formula (Store → Store) (Store → Prop))
    (h : ∀ s, Holds (functionModel Store) φ s → p (f s)) :
    Hoare (functionModel Store).theory φ (.act f) (.atom p) :=
  .consequence (.ax (show (functionModel Store).Satisfies _ from fun s => holds_imp.mpr fun hs =>
      holds_functionModel_atom.mpr (h s hs)))
    (.act (satisfies_triple_act f p)) (.taut fun _ h => h)

/-- The Hoare derivation: if the algorithm stops, both numbers are the greatest common divisor. -/
theorem euclid_hoare (g : ℕ) : Hoare (functionModel Store).theory (.atom (invariant g)) euclid
    (.atom fun s => s.1 = g ∧ s.2 = g) := by
  refine .consequence (.taut fun _ h => h) (.loop (.cond ?_ ?_)) (.ax ?_)
  · refine act_rule _ _ _ fun s hs => ?_
    simp only [holds_conj, holds_functionModel_atom, invariant] at hs ⊢
    obtain ⟨⟨⟨h, h₁, h₂⟩, -⟩, hlt⟩ := hs
    exact ⟨by rw [Nat.gcd_sub_self_left hlt.le, h], by omega, h₂⟩
  · refine act_rule _ _ _ fun s hs => ?_
    simp only [holds_conj, holds_neg, holds_functionModel_atom, invariant] at hs ⊢
    obtain ⟨⟨⟨h, h₁, h₂⟩, hne⟩, hle⟩ := hs
    exact ⟨by rw [Nat.gcd_sub_self_right (not_lt.mp hle), h], h₁, by omega⟩
  · intro s
    simp only [holds_imp, holds_conj, holds_neg, holds_functionModel_atom, invariant]
    rintro ⟨⟨h, -, -⟩, heq⟩
    have heq : s.1 = s.2 := not_not.mp heq
    rw [← heq, Nat.gcd_self] at h
    exact ⟨h, heq ▸ h⟩

/-- One round of the loop keeps the invariant and makes the sum of the numbers smaller. -/
theorem euclid_body (g : ℕ) (s : Store) (hs : invariant g s) (hne : s.1 ≠ s.2) :
    ∃ t, BigStep (functionModel Store) (.cond (.atom fun s => s.2 < s.1)
        (.act fun s => (s.1 - s.2, s.2)) (.act fun s => (s.1, s.2 - s.1))) s t ∧
      invariant g t ∧ t.1 + t.2 < s.1 + s.2 := by
  obtain ⟨h, h₁, h₂⟩ := hs
  by_cases hlt : s.2 < s.1
  · refine ⟨_, .condTrue (holds_functionModel_atom.mpr hlt) (.act rfl), ⟨?_, ?_, h₂⟩, ?_⟩
    · rw [Nat.gcd_sub_self_left hlt.le, h]
    all_goals dsimp only; omega
  · refine ⟨_, .condFalse (fun h => hlt (holds_functionModel_atom.mp h)) (.act rfl),
      ⟨?_, h₁, ?_⟩, ?_⟩
    · rw [Nat.gcd_sub_self_right (not_lt.mp hlt), h]
    all_goals dsimp only; omega

/-- The algorithm terminates on positive numbers, and then both numbers are the greatest common
divisor of the numbers at the beginning. -/
theorem euclid_correct (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    BigStep (functionModel Store) euclid (m, n) (m.gcd n, m.gcd n) := by
  have hinv : Holds (functionModel Store) (.atom (invariant (m.gcd n))) (m, n) :=
    holds_functionModel_atom.mpr ⟨rfl, hm, hn⟩
  have hbody := fun (s : Store) (hs : Holds (functionModel Store) (.atom (invariant (m.gcd n))) s)
      (hne : Holds (functionModel Store) (.atom fun s => s.1 ≠ s.2) s) =>
    (euclid_body _ s (holds_functionModel_atom.mp hs) (holds_functionModel_atom.mp hne)).imp
      fun _ h => And.intro (rel_toProgram_iff_bigStep.mpr h.1)
        (And.intro (holds_functionModel_atom.mpr h.2.1) h.2.2)
  obtain ⟨t, ht, -⟩ :=
    exists_rel_whileDo (measure fun s : Store => s.1 + s.2).wf hbody (m, n) hinv
  have hrun : BigStep (functionModel Store) euclid (m, n) t := rel_toProgram_iff_bigStep.mp ht
  obtain ⟨h₁, h₂⟩ := holds_functionModel_atom.mp
    ((euclid_hoare (m.gcd n)).sound (fun _ h => h) hinv hrun)
  rwa [show t = (m.gcd n, m.gcd n) from Prod.ext h₁ h₂] at hrun

example : BigStep (functionModel Store) euclid (12, 18) (6, 6) :=
  euclid_correct 12 18 (by decide) (by decide)

/-- On `(0, 1)` the algorithm runs for ever. So the precondition is needed, and partial correctness
says nothing here. -/
example : ¬ ∃ t, BigStep (functionModel Store) euclid (0, 1) t := by
  rintro ⟨t, ht⟩
  rw [← rel_toProgram_iff_bigStep] at ht
  obtain ⟨hreach, hend⟩ := rel_whileDo.mp ht
  have : t = (0, 1) := by
    clear hend ht
    induction hreach with
    | refl => rfl
    | tail _ h ih =>
      have hstep := rel_toProgram_iff_bigStep.mp h.2
      rw [ih] at hstep
      cases hstep with
      | condTrue h _ => exact absurd (holds_functionModel_atom.mp h) (by decide)
      | condFalse _ h => cases h with | act h => exact h
  exact hend (holds_functionModel_atom.mpr (by simp [this]))

/-! ### A counter -/

/-- The actions on a counter. -/
inductive Press
  | up
  | reset
  deriving DecidableEq

open Press

/-- The counter goes from 0 to 3 and stops there; it can be reset to 0. The atom `n` says that the
counter shows `n`. -/
abbrev counter : Model (Fin 4) Press (Fin 4) where
  rel
    | up, s, t => t.val = s.val + 1
    | reset, _, t => t = 0
  val s := {n | n = s}

instance (a : Press) (s t : Fin 4) : Decidable (counter.rel a s t) :=
  match a with
  | up => inferInstanceAs (Decidable (t.val = s.val + 1))
  | reset => inferInstanceAs (Decidable (t = 0))

instance (s a : Fin 4) : Decidable (a ∈ counter.val s) := inferInstanceAs (Decidable (a = s))

/-- Pressing `up` twice leads from 0 to 2. -/
example : Rel counter (.seq (.act up) (.act up)) 0 2 := by decide

/-- By `up` alone every value is reached from 0, but 0 is not reached from 1. -/
example : (∀ t, Rel counter (.star (.act up)) 0 t) ∧ ¬ Rel counter (.star (.act up)) 1 0 := by
  decide

/-- `while ¬3 do up` ends at 3, from every state. -/
example : ∀ s, Holds counter (diamond (.whileDo (neg (.atom 3)) (.act up)) (.atom 3)) s := by decide

/-- `up` is not always possible: after `up` at 3 anything holds. -/
example : Holds counter (.box (.act up) .falsum) 3 ∧
    ¬ Holds counter (.box (.act up) .falsum) 2 := by
  decide

/-- A test in the middle of a program: `(up ; ¬2?)*` never gets past 1. -/
example : Holds counter
    (.box (.star (.seq (.act up) (.test (neg (.atom 2))))) (disj (.atom 0) (.atom 1))) 0 := by
  decide

/-! ### Failure and nondeterminism -/

/-- `abort ∪ skip` has the same runs as `skip`, so it is totally correct in the sense of
`totalTriple`, although one of its branches fails. For nondeterministic programs `⟨α⟩ ⊤` does not
mean that every branch terminates. This is so although the relation is functional. -/
example {State Act Atom : Type} (M : Model State Act Atom) (φ : Formula Act Atom) :
    M.Satisfies (totalTriple φ (.choice .abort .skip) φ) ∧
      Functional (Rel M (.choice .abort .skip)) := by
  rw [satisfies_totalTriple, rel_abort_choice]
  exact ⟨fun s hs => ⟨fun t h => rel_skip.mp h ▸ hs, s, rel_skip.mpr rfl⟩,
    fun _ _ _ h h' => (rel_skip.mp h).symm.trans (rel_skip.mp h')⟩

/-- `abort` is partially correct for every specification. -/
example (φ ψ : Formula ℕ ℕ) : Provable ∅ (triple φ .abort ψ) := .triple_abort

/-- A derivation in the Hilbert system: what the body preserves, two rounds of the loop preserve. -/
example (a : ℕ) (φ : Formula ℕ ℕ) (h : Provable ∅ (.imp φ (.box (.act a) φ))) :
    Provable ∅ (.imp φ (.box (.seq (.star (.act a)) (.star (.act a))) φ)) :=
  Provable.triple_seq (.triple_star h) (.triple_star h)

/-! ### Bisimulation -/

/-- One state with a loop, and an infinite line. -/
example (φ : Formula Unit Empty) (n : ℕ) :
    Holds (⟨fun _ _ _ => True, fun _ => ∅⟩ : Model Unit Unit Empty) φ () ↔
      Holds (⟨fun _ m k => k = m + 1, fun _ => ∅⟩ : Model ℕ Unit Empty) φ n := by
  refine IsBisimulation.holds_iff (R := fun _ _ => True) ⟨fun _ => rfl, ?_, ?_⟩ φ _ _ trivial
  · exact fun _ _ => ⟨_, rfl, trivial⟩
  · exact fun _ _ => ⟨(), trivial, trivial⟩

end DynamicLogicTest
