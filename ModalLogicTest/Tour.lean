/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ModalLogic

/-!
# Truth at a possible world

Some things are true but might have been false. Others could not have been false. Modal logic makes
this precise with two operators: `□ p`, "necessarily `p`", and `◇ p`, "possibly `p`".

Kripke's idea was to explain them with *possible worlds*. A **frame** is a collection of worlds,
together with a relation that says which worlds are accessible from which. Then

* `□ p` is true at a world if `p` is true at every accessible world;
* `◇ p` is true at a world if `p` is true at some accessible world.

The worlds need not be anything mysterious. They can be moments in time, states of a program, or
the situations that an agent cannot rule out. In this library they are the elements of any type.
-/

namespace ModalLogicTest.Tour

open ModalLogic

/-!
# A frame with three worlds

Read the three worlds as three moments. Each moment has access to itself and to all later ones.
The atom `p` becomes true only at the end.

```figure
w0 (0,0) "0" "not p"
w1 (1,0) "1" "not p"
w2 (2,0) "2" "p" .accent
w0 -> w0
w1 -> w1
w2 -> w2
w0 -> w1
w1 -> w2
w0 -> w2 .curve
caption: The frame `line`. An arrow leads to each accessible world.
```
-/

/-- Three worlds; `w` has access to `v` when `w ≤ v`. -/
def line : Frame (Fin 3) := ⟨(· ≤ ·)⟩

/-- There is one atom. It is true at world 2 only. -/
def last : Valuation (Fin 3) Unit := fun w _ => w = 2

/-- The formula that consists of this atom. -/
abbrev p : Formula Unit := .atom ()

/-- At world 0, `p` is possible: world 2 is accessible, and `p` is true there. -/
example : Holds line last 0 (.diamond p) := ⟨2, Fin.zero_le 2, rfl⟩

/-- But `p` is not necessary at world 0, because world 0 has access to itself. -/
example : ¬ Holds line last 0 (.box p) :=
  fun h => absurd (h 0 (le_refl 0)) (by decide : ¬ (0 : Fin 3) = 2)

/-- At world 2, `p` is necessary: there is nothing else to see. -/
example : Holds line last 2 (.box p) := fun v hv => le_antisymm (Fin.le_last v) hv

/-!
# The shape of the frame decides the laws

Is everything that is necessary also true? Is it necessarily necessary? The answer depends on the
accessibility relation. A formula is **valid** on a frame if it is true at every world, whatever
the atoms mean. Five well-known laws are valid exactly on the frames with a certain shape:

| Law | Formula | Valid exactly when access is |
| --- | --- | --- |
| T | `□ p → p` | reflexive |
| D | `□ p → ◇ p` | serial: every world has access to some world |
| B | `p → □ ◇ p` | symmetric |
| 4 | `□ p → □ □ p` | transitive |
| 5 | `◇ p → □ ◇ p` | Euclidean: worlds seen from one world see each other |

The library proves all five equivalences. This is the one for law 4:
-/

example {World : Type} (F : Frame World) :
    F.Transitive ↔ Valid F (.imp (.box p) (.box (.box p))) :=
  F.transitive_iff_valid_axiom4

/-!
So a question about all formulas and all valuations becomes a question about arrows. Our three
moments are ordered, so access is transitive, and law 4 holds. Access is not Euclidean: moment 0
sees both 1 and 0, but 1 does not see 0. So law 5 fails.
-/

example : Valid line (.imp (.box p) (.box (.box p))) :=
  line.transitive_iff_valid_axiom4.mp fun _ _ _ => le_trans

example : ¬ Valid line (.imp (.diamond p) (.box (.diamond p))) :=
  fun h => absurd (line.euclidean_iff_valid_axiom5.mpr h 0 1 0 (Fin.zero_le 1) le_rfl)
    (by decide : ¬ (1 : Fin 3) ≤ 0)

/-!
All five are cases of one theorem, `convergent_iff_valid`. It covers every law of the form
`◇ … ◇ □ … □ p → □ … □ ◇ … ◇ p`, with any number of operators in each of the four places. Such a law
is valid exactly when certain forks in the frame can be closed again.

# Fifteen logics

Combining the five laws gives fifteen different logics, often drawn as a cube. The type `System`
lists them, and `System.Satisfies` gives the frame condition of each. S4 asks for a reflexive and
transitive relation, as in our example. S5 asks for a reflexive and Euclidean one, which makes
access an equivalence relation.
-/

example : System.S4.Satisfies line := ⟨fun _ => le_rfl, fun _ _ _ => le_trans⟩

example {World : Type} {F : Frame World} (h : System.S5.Satisfies F) :
    System.S4.Satisfies F :=
  h.s4_of_s5

/-!
# From arrows to proofs

So far a law was something that is true in frames. There is another way to say what a logic is: by
**axioms and rules**, without any worlds. The system K has as axioms the tautologies of ordinary
logic, the law `□ (p → q) → (□ p → □ q)`, and `◇ p ↔ ¬ □ ¬ p`. There are two rules. From `φ → ψ` and
`φ` one may infer `ψ`. And if `φ` is a theorem, so is `□ φ`. The other systems add some of the laws
from the table. S4 adds T and 4, S5 adds T and 5.

`System.S5.Proves φ` says that there is such a proof of `φ`. For example, S5 proves law B, although
B is not among its axioms:
-/

example : System.S5.Proves (.imp p (.box (.diamond p))) :=
  KProves.axiomB_of_axiomT_axiom5
    (System.proves_of_mem_basis (s := .T) (by decide))
    (System.proves_of_mem_basis (s := .five) (by decide)) p

/-!
Do proofs and frames agree? They do. A formula has a proof in a system exactly if it is valid on
all frames of that system. That proofs lead only to valid formulas is called **soundness**. That no
valid formula lacks a proof is **completeness**. Both hold for all fifteen systems, and also for
proofs from premises, finitely or infinitely many (`System.derives_iff_entails`).
-/

example (S : System) (φ : Formula Unit) :
    S.Proves φ ↔
      ∀ (World : Type) (F : Frame World), S.Satisfies F → Valid F φ :=
  System.proves_iff_valid.{0}

/-!
Soundness shows that something has *no* proof. The three moments form an S4 frame on which law 5
fails. So nobody will ever derive law 5 in S4:
-/

example : ¬ System.S4.Proves (.imp (.diamond p) (.box (.diamond p))) := fun h =>
  absurd (line.euclidean_iff_valid_axiom5.mpr
    (h.sound (F := line) ⟨fun _ => le_rfl, fun _ _ _ => le_trans⟩)
    0 1 0 (Fin.zero_le 1) le_rfl) (by decide : ¬ (1 : Fin 3) ≤ 0)

/-!
In the same way small frames show that the fifteen systems are pairwise different
(`System.eq_of_proves_iff`). It is even enough to look at finite frames, up to a size that depends
on the formula (`System.proves_iff_valid_fin`). So a computer can decide what has a proof. The
procedure in this library is simple and slow: it finds small counterexamples, and cannot confirm a
theorem in reasonable time.

There is a trap in proofs from premises. The rule that leads from `φ` to `□ φ` is for theorems only.
From the premise that it rains, it does not follow that it rains necessarily:
-/

example : ¬ System.S4.Derives {p} (.box p) := fun h =>
  absurd (System.derives_iff_entails.{0}.mp h Bool ⟨fun _ _ => True⟩
    ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩ (fun w _ => w = true) true
    (by rintro _ rfl; rfl) false trivial) Bool.false_ne_true

/-!
# If things had been different

"If I had struck the match, it would have lit." Such a **counterfactual** is not about all worlds
where I strike the match. In some of them the match is wet. It is about the *closest* ones, those
that differ from ours as little as possible.

This has a surprising effect. If I had struck the match, it would have lit. But if I had struck it
*and it had been wet*, it would not have lit. With an ordinary "if … then", both
sentences could be true only if no struck match were wet. For counterfactuals both can be true.

```figure
w0 (0,0) "0" "our world"
w1 (1,0) "1" "struck, dry, lit" .accent
w2 (2,0) "2" "struck, wet, not lit"
w0 -- w1 "closest"
w1 -- w2 "further away" .dashed
caption: World 1 is the closest world in which the match is struck. To find a wet match one has to
go further, to world 2.
```
-/

open Counterfactual

/-- The distance of a world from ours is its number. -/
def distance : Fin 3 → Fin 3 → ℕ := fun _ v => v

def struck : Set (Fin 3) := {1, 2}

def wet : Set (Fin 3) := {2}

def lit : Set (Fin 3) := {1}

/-- If the match had been struck, it would have lit. -/
example : Would (leastSelection distance) 0 struck lit := by
  rintro v ⟨hv, _, closest⟩
  have : (v : ℕ) ≤ 1 := closest ⟨1, by simp [struck], rfl⟩
  rcases hv with rfl | rfl
  · rfl
  · exact absurd this (by decide)

/-- If it had been struck and had been wet, it would not have lit. -/
example : Would (leastSelection distance) 0 (struck ∩ wet) litᶜ := by
  rintro v ⟨⟨-, rfl⟩, -⟩
  simp [lit]

/-!
`Would` works with any rule that selects the worlds that matter. The library compares three:

* all accessible worlds, which gives the *strict* conditional;
* at most one world, as in Stalnaker's theory;
* the closest worlds under a ranking, as in Lewis's theory.

With at most one selected world, either "if `A` were so, `Q` would be" or "if `A` were so, `Q`
would not be" is true. That is `singleSelection_excluded_middle`. With several closest worlds
both can be false.
-/

end ModalLogicTest.Tour
