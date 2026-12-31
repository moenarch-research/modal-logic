# Changelog

## 0.2.0

New:

* `ModalLogic.Calculus`: `IsBoolean`, `IsTautology`, `Calculus`, `Calculus.Derives` with the deduction theorem, and `Calculus.IsMaximal` with Lindenbaum's lemma. The module does not mention modal operators and can be used for other logics.
* `ModalLogic.Hilbert`: `KProves Ax`, derivability in K with additional axioms, and the fifteen systems as `System.Proves` and `System.Derives`. Derived rules, derivations between the schemes, substitution. New connectives `Formula.verum`, `Formula.disj` and `Formula.biimp`.
* `ModalLogic.Completeness`: the canonical model, soundness and strong completeness of the fifteen systems, consistency, compactness.
* `ModalLogic.Inclusions`: which schemes each system proves, the inclusions between the systems, and that the systems are pairwise different.
* `ModalLogic.FiniteModel`: the finite model property with a bound, and decidability.
* `ModalLogic.Decide`: `Decidable` instances for frame conditions, truth and validity on finite frames.
* `Scheme` with `Scheme.form` and `Scheme.Condition`, `System.basis` and `System.satisfies_iff` in `ModalLogic.Cube`; `Formula.axiomK` and its neighbours.
* `Frame.comap` and `holds_comap`: truth is invariant under surjective maps that induce the accessibility relation.
* `Frame.reachable_iff_access_iff`: reachability is accessibility exactly on the reflexive transitive frames.
* Tests for every definition, and for all frames with two and three worlds.

Removed, because nothing used them:

* `Frame.toDigraph`, `Frame.ofDigraph` and their lemmas. They only repackaged a relation. `Digraph.mk F.access` and `Frame.mk G.Adj` do the same.
* `TwoDimensional.ContentTransport` and `TwoDimensional.DiagonalValid.necessitated`. The definition was the missing step of the theorem, so the theorem said nothing.

What can break:

* `ModalLogic.Graph` no longer imports `Mathlib.Combinatorics.Digraph.Basic`. The same holds for `ModalLogic.Correspondence`, which imports `Graph`. A module that got other parts of Mathlib through one of them, such as `Mathlib.Data.Set.Image` or `Mathlib.Tactic.Choose`, has to import them itself.
* A file with `open ModalLogic` sees new names, among them `Calculus`, `KProves`, `IsBoolean`, `IsTautology`, `BoolVal`, `Tautology`, `Scheme`, `profile` and `decidableHolds`. With `open ModalLogic.Formula` also `verum`, `disj`, `biimp`, `subst`, `impList` and `atoms`. A definition of the same name that is opened as well becomes ambiguous.

All other names of 0.1.0 have kept their meaning.

## 0.1.0

First version: frames, formulas, validity, the frame conditions of the modal cube, correspondence including Lemmon–Scott, frames as graphs, two-dimensional validity, counterfactuals.
