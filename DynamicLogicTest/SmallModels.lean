/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicLogic

/-! All 64 models with two states, one action and one atom, and lists of small programs and
formulas, for the exhaustive tests. -/

namespace DynamicLogicTest.Exhaustive

open DynamicLogic Formula

/-- The model given by the four possible steps and the two truth values of the atom. -/
abbrev model (ff ft tf tt pf pt : Bool) : Model Bool Unit Unit where
  rel _ s t := cond s (cond t tt tf) (cond t ft ff) = true
  val s := {_u | cond s pt pf = true}

/-- A computed test holds at both states of all 64 models. -/
def everywhere (f : (M : Model Bool Unit Unit) → [∀ a s t, Decidable (M.rel a s t)] →
    [∀ s a, Decidable (a ∈ M.val s)] → Bool → Bool) : Bool :=
  let bs := [false, true]
  bs.all fun ff => bs.all fun ft => bs.all fun tf => bs.all fun tt =>
    bs.all fun pf => bs.all fun pt =>
      letI : ∀ s a, Decidable (a ∈ (model ff ft tf tt pf pt).val s) :=
        fun s _ => inferInstanceAs (Decidable (cond s pt pf = true))
      f (model ff ft tf tt pf pt) false && f (model ff ft tf tt pf pt) true

/-- The formula is true at every state of all 64 models. -/
def true₆₄ (φ : Formula Unit Unit) : Bool := everywhere fun M _ _ s => decide (Holds M φ s)

/-- The only atom. -/
abbrev p : Formula Unit Unit := .atom ()

/-- The only action. -/
abbrev a : Program Unit Unit := .act ()

/-- The programs that are built from `a` and tests of `p` and `¬p` by at most `n` nested
operations. -/
def programs : ℕ → List (Program Unit Unit)
  | 0 => [a, .test p, .test p.neg]
  | n + 1 => let s := programs n
    s ++ s.map .star ++ s.flatMap (fun α => s.map (.seq α)) ++ s.flatMap fun α => s.map (.choice α)

example : (programs 1).length = 24 := by decide

/-- A few formulas, some of them with programs inside. -/
def formulas : List (Formula Unit Unit) := [p, p.neg, .falsum, .box a p, diamond (.star a) p]

end DynamicLogicTest.Exhaustive
