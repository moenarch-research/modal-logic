# modal-logic

[![CI](https://github.com/moenarch-research/modal-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/modal-logic/actions/workflows/ci.yml)

Kripke semantics and proof systems for propositional modal logic, in Lean 4 on top of Mathlib. Soundness and strong completeness are proved for the fifteen systems of the modal cube.

**[Tour with examples](https://moenarch-research.github.io/modal-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/modal-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ModalLogic.Frame`](ModalLogic/Frame.lean) | frames, `Box` and `Dia` on world-propositions, the five standard frame conditions |
| [`ModalLogic.Formula`](ModalLogic/Formula.lean) | formulas, truth and validity; the schemes K, T, D, B, 4 and 5 on their frames |
| [`ModalLogic.Cube`](ModalLogic/Cube.lean) | the five schemes and the fifteen systems of the modal cube: axioms and frame conditions |
| [`ModalLogic.Correspondence`](ModalLogic/Correspondence.lean) | frame correspondence for T, D, B, 4 and 5, and the general Lemmon–Scott case `◇ʰ □ⁱ p → □ʲ ◇ᵏ p` |
| [`ModalLogic.Calculus`](ModalLogic/Calculus.lean) | for any logic with classical implication and falsity: tautologies, derivability from premises, the deduction theorem, Lindenbaum's lemma |
| [`ModalLogic.Hilbert`](ModalLogic/Hilbert.lean) | K with any set of additional axioms, the fifteen systems, derived rules, derivations between the schemes, substitution |
| [`ModalLogic.Completeness`](ModalLogic/Completeness.lean) | the canonical model; soundness and strong completeness; consistency and compactness |
| [`ModalLogic.Inclusions`](ModalLogic/Inclusions.lean) | which system proves which scheme, all inclusions; the fifteen systems are pairwise different, and every other combination of the five schemes gives one of them |
| [`ModalLogic.FiniteModel`](ModalLogic/FiniteModel.lean) | filtration, the finite model property with a bound, decidability |
| [`ModalLogic.Decide`](ModalLogic/Decide.lean) | frame conditions, truth and validity on finite frames by `decide` |
| [`ModalLogic.Graph`](ModalLogic/Graph.lean) | frames as Mathlib quivers, accessibility and reachability |
| [`ModalLogic.TwoDimensional`](ModalLogic/TwoDimensional.lean) | two-dimensional validity, and when necessitation is admissible for it |
| [`ModalLogic.Counterfactual`](ModalLogic/Counterfactual.lean) | counterfactuals from selection functions: strict, Stalnaker and Lewis |

`Frame`, `Formula` and `Cube` do not import Mathlib.

For example:

```lean
theorem Frame.transitive_iff_valid_axiom4 :
    F.Transitive ↔ Valid F (.imp (.box (.atom ())) (.box (.box (.atom ()))))

theorem System.derives_iff_entails : S.Derives Γ φ ↔ Entails.{max u v} S Γ φ

theorem System.proves_iff_valid : S.Proves φ ↔
    ∀ (World : Type (max u v)) (F : Frame World), S.Satisfies F → Valid F φ
```

Here `S` is any of the fifteen systems and `Γ` any set of formulas. The atoms are in `Type v`, and `u` is arbitrary.

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ModalLogic"
git = "https://github.com/moenarch-research/modal-logic"
rev = "v0.2.0"
```

Then `import ModalLogic`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

[CHANGELOG.md](CHANGELOG.md) says what changed between the versions.

## Scope

* The language has one box and one diamond. There are no agents, no fixed points and no quantifiers.
* Completeness is proved for K with any set of the schemes D, T, B, 4 and 5. For K with other axioms (`KProves`) there is soundness, the canonical model and the truth lemma, but no completeness theorem. The Lemmon–Scott schemes are treated on frames only.
* Consequence is local. Global consequence, where the premises are true at all worlds, is not covered.
* The decision procedure searches all frames up to an exponential bound. It finds small countermodels, but it does not finish in reasonable time for theorems. There is no tactic that proves modal formulas.
* There is no sequent calculus, no interpolation theorem and no complexity result.

## Related work

* [hjvromen/modal-logic](https://github.com/hjvromen/modal-logic) proves soundness, completeness, decidability and the finite model property for the same fifteen logics, and that they are pairwise different. It also has Craig interpolation and Beth definability, which are missing here, and a tactic for validity in K. The proofs in this library were written independently of it.
* [leanprover/cslib](https://github.com/leanprover/cslib/tree/main/Cslib/Logics/Modal) defines the fifteen logics of the cube by classes of models, for a language with operators of any arity, and proves inclusions between them. It has a denotational semantics as well. We found no proof system for them there.
* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) has provability logic up to arithmetical completeness, besides first-order logic and arithmetic. [FormalizedFormalLogic/ModalLogic](https://github.com/FormalizedFormalLogic/ModalLogic) maps the logics of neighbourhood semantics. The older development in its folder `ModalLogicArchive` has Hilbert systems with Kripke completeness for the logics of the cube and for many others, such as GL, Grz and S4.3, and also filtrations and the Lemmon–Scott correspondence, there named after Geach.

None of the results on modal logic here is new. Besides them the library has two-dimensional validity and counterfactuals. It is the common base of the libraries for epistemic, deontic, conditional, hybrid and provability logic of this organisation.

## References

* P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*, 2001
* B. F. Chellas, *Modal Logic: An Introduction*, 1980
* J. Garson, *Modal Logic*, Stanford Encyclopedia of Philosophy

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
