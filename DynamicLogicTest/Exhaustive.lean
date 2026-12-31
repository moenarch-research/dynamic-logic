/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicLogicTest.SmallModels

/-! Exhaustive runs of the decision procedure over the small models: the runs of programs, and
Segerberg's axioms.

The kernel checks the examples. The larger runs use `#guard`, which only evaluates them: they are
tests, not proofs. -/

namespace DynamicLogicTest.Exhaustive

open DynamicLogic Formula

/-! ### Agreement with the runs computed in another way -/

/-- The runs of a program without boxes inside its tests, computed directly. With two states, one
step is enough for iteration. -/
def run (M : Model Bool Unit Unit) [∀ a s t, Decidable (M.rel a s t)]
    [∀ s a, Decidable (a ∈ M.val s)] : Program Unit Unit → Bool → Bool → Bool
  | .act c, s, t => decide (M.rel c s t)
  | .seq α β, s, t => run M α s false && run M β false t || run M α s true && run M β true t
  | .choice α β, s, t => run M α s t || run M β s t
  | .star α, s, t => s == t || run M α s t
  | .test φ, s, t => s == t && decide (Holds M φ s)

example : ((programs 0).all fun α => everywhere fun M _ _ s =>
    [false, true].all fun t => decide (Rel M α s t) == run M α s t) = true := by decide +kernel

#guard (programs 1).all fun α => everywhere fun M _ _ s =>
  [false, true].all fun t => decide (Rel M α s t) == run M α s t

/-! ### The axioms -/

/-- The axioms for iteration, for `a` and `p`. -/
example : (true₆₄ (.iff (.box (.star a) p) (conj p (.box a (.box (.star a) p)))) &&
    true₆₄ (.imp (p.conj (.box (.star a) (.imp p (.box a p)))) (.box (.star a) p))) = true := by
  decide +kernel

#guard (programs 1).all fun α => formulas.all fun φ =>
  true₆₄ (.iff (.box (.star α) φ) (conj φ (.box α (.box (.star α) φ)))) &&
  true₆₄ (.imp (φ.conj (.box (.star α) (.imp φ (.box α φ)))) (.box (.star α) φ)) &&
  true₆₄ (.iff (.box (.test φ) p) (.imp φ p))

#guard (programs 0).all fun α => (programs 1).all fun β => formulas.all fun φ =>
  true₆₄ (.iff (.box (.seq α β) φ) (.box α (.box β φ))) &&
  true₆₄ (.iff (.box (.choice α β) φ) (conj (.box α φ) (.box β φ)))

/-- The search also finds the failures: without `[a*]` in the premise of induction, without the
first conjunct of the unfolding law, and with sequence reversed. -/
example : (true₆₄ (.imp (.box a p) (.box (.star a) p)) ||
    true₆₄ (.iff (.box (.star a) p) (.box a (.box (.star a) p))) ||
    true₆₄ (.iff (.box (.seq a (.test p)) p) (.box (.seq (.test p) a) p)) ||
    true₆₄ (.imp p (.box a p))) = false := by decide +kernel

end DynamicLogicTest.Exhaustive
