# modal-logic

[![CI](https://github.com/moenarch-research/modal-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/modal-logic/actions/workflows/ci.yml)

Kripke semantics for propositional modal logic, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/modal-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/modal-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ModalLogic.Frame`](ModalLogic/Frame.lean) | frames, `Box` and `Dia` on world-propositions, the five standard frame conditions |
| [`ModalLogic.Formula`](ModalLogic/Formula.lean) | formulas, truth and validity; the schemes K, T, D, B, 4 and 5 on their frames |
| [`ModalLogic.Cube`](ModalLogic/Cube.lean) | the fifteen systems of the modal cube as frame conditions, with their inclusions |
| [`ModalLogic.Correspondence`](ModalLogic/Correspondence.lean) | frame correspondence for T, D, B, 4 and 5, and the general Lemmon–Scott case `◇ʰ □ⁱ p → □ʲ ◇ᵏ p` |
| [`ModalLogic.Graph`](ModalLogic/Graph.lean) | frames as Mathlib digraphs and quivers, accessibility as reachability |
| [`ModalLogic.TwoDimensional`](ModalLogic/TwoDimensional.lean) | two-dimensional validity, and when necessitation is admissible for it |
| [`ModalLogic.Counterfactual`](ModalLogic/Counterfactual.lean) | counterfactuals from selection functions: strict, Stalnaker and Lewis |

`Frame`, `Formula` and `Cube` import nothing and use no axioms.

For example:

```lean
theorem Frame.transitive_iff_valid_axiom4 :
    F.Transitive ↔ Valid F (.imp (.box (.atom ())) (.box (.box (.atom ()))))
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ModalLogic"
git = "https://github.com/moenarch-research/modal-logic"
rev = "v0.1.0"
```

Then `import ModalLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The library is semantic. It has no proof calculus, and so no completeness theorem.

## Related work

These Lean 4 projects contain what is missing here, calculi and completeness:

* [hjvromen/modal-logic](https://github.com/hjvromen/modal-logic): soundness, completeness, decidability and interpolation for the fifteen logics of the cube.
* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation): provability logic up to arithmetical completeness, besides first-order logic and arithmetic. [FormalizedFormalLogic/ModalLogic](https://github.com/FormalizedFormalLogic/ModalLogic) maps the logics of neighbourhood semantics.

This library is about frames alone. It adds the general Lemmon–Scott correspondence, two-dimensional validity and counterfactuals.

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

## Origin

The library started from material in [formal-logos](https://github.com/moritzbrantner/formal-logos) and is developed independently of it.

## Licence

[Apache 2.0](LICENSE)
