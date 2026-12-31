# dynamic-logic

[![CI](https://github.com/moenarch-research/dynamic-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/dynamic-logic/actions/workflows/ci.yml)

Propositional dynamic logic (PDL), and Hoare logic for while programs derived from it, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/dynamic-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/dynamic-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`DynamicLogic.Semantics`](DynamicLogic/Semantics.lean) | programs and formulas by mutual induction, relational semantics, conditionals and loops |
| [`DynamicLogic.Laws`](DynamicLogic/Laws.lean) | Segerberg’s axioms are valid; the two axioms for iteration determine the reflexive transitive closure; laws of programs; PDL is not compact |
| [`DynamicLogic.Hilbert`](DynamicLogic/Hilbert.lean) | a Hilbert system, its soundness and consistency, derived rules |
| [`DynamicLogic.Hoare`](DynamicLogic/Hoare.lean) | Hoare’s rules derived in the Hilbert system; while programs with a big-step semantics; partial and total correctness, termination, determinism |
| [`DynamicLogic.Bisimulation`](DynamicLogic/Bisimulation.lean) | truth is invariant and all program operations are safe under bisimulation; intersection of programs is not definable |
| [`DynamicLogic.Decide`](DynamicLogic/Decide.lean) | truth and program relations in finite models are decidable |

A program denotes the relation between the states before and after its terminating runs. `Provable Γ φ` is derivability with the formulas of `Γ` as additional axioms.

For example:

```lean
theorem Provable.triple_whileDo (h : Provable Γ (triple (φ.conj χ) α φ)) :
    Provable Γ (triple φ (whileDo χ α) (φ.conj χ.neg))
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "DynamicLogic"
git = "https://github.com/moenarch-research/dynamic-logic"
rev = "v0.1.0"
```

Then `import DynamicLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Missing are:

* completeness of the Hilbert system, the finite model property, and decidability of validity. `decide` only settles truth in one given finite model;
* completeness of Hoare’s calculus relative to the assertions;
* converse, intersection and other extensions of the programs, and first-order dynamic logic. Assignments are treated as functions on the states, in `functionModel`.

The relational semantics does not record that a program can run for ever. So total correctness of a nondeterministic program cannot be expressed; `totalTriple` has its usual meaning for deterministic programs only.

## Related work

* [lean4-pdl](https://github.com/m4lvin/lean4-pdl) by Malvin Gattinger and others proves Craig interpolation for PDL with a tableau system, and soundness and completeness of that system. It is much larger than this library. It has no Hoare logic.
* [PDL-Completeness-Lean4](https://github.com/LucaDiMauro96/PDL-Completeness-Lean4) proves weak completeness of a Hilbert system for PDL with tests, and strong completeness with an infinitary rule. Completeness is what is missing here.
* [rspdl-lean](https://github.com/felipeperet/rspdl-lean) treats a variant with storing and recovering, without tests and iteration. [dLean](https://github.com/eneoli/dLean) treats differential dynamic logic, for programs with differential equations.
* Lean itself contains tools for proving Hoare triples about programs written in Lean, in `Std.Do`. [leanified-hoare-logic](https://github.com/facebookresearch/leanified-hoare-logic) has a Hoare logic for a small imperative language with procedures and arrays.

This library is about the step from the axioms of PDL to Hoare’s rules, about what these axioms determine, and about the limits of the language: compactness, bisimulation and intersection.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* M. J. Fischer and R. E. Ladner, *Propositional dynamic logic of regular programs*, Journal of Computer and System Sciences 18, 1979
* K. Segerberg, *A completeness theorem in the modal logic of programs*, Notices of the American Mathematical Society 24, 1977
* D. Kozen and R. Parikh, *An elementary proof of the completeness of PDL*, Theoretical Computer Science 14, 1981
* D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, 2000
* C. A. R. Hoare, *An axiomatic basis for computer programming*, Communications of the ACM 12, 1969
* J. van Benthem, *Program constructions that are safe for bisimulation*, Studia Logica 60, 1998
* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
