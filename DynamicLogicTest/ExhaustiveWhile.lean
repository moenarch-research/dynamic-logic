/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicLogicTest.SmallModels

/-! Exhaustive runs of the decision procedure over the small models: the while rule.

The kernel checks the example. The larger run uses `#guard`, which only evaluates it: it is a test,
not a proof. -/

namespace DynamicLogicTest.Exhaustive

open DynamicLogic Formula

/-! ### The while rule -/

/-- If the body preserves the invariant at every state of a model, the loop does, and ends with the
condition false. -/
def whileRule (φ χ : Formula Unit Unit) (α : Program Unit Unit) : Bool :=
  everywhere fun M _ _ s =>
    !([false, true].all fun t => decide (Holds M (triple (φ.conj χ) α φ) t)) ||
      decide (Holds M (triple φ (.whileDo χ α) (φ.conj χ.neg)) s)

example : whileRule p (.box a p) a = true := by decide +kernel

#guard (programs 1).all fun α => formulas.all fun φ => formulas.all fun χ => whileRule φ χ α

end DynamicLogicTest.Exhaustive
