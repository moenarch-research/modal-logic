/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ModalLogic

/-! Worked examples: a three-world `S4` frame, and a two-dimensional content that is valid but
not necessary. -/

namespace ModalLogicTest

open ModalLogic

/-- Three worlds in a line; each sees itself and everything after it. -/
def line : Frame (Fin 3) := ⟨(· ≤ ·)⟩

instance : DecidableRel line.access :=
  inferInstanceAs (DecidableRel ((· ≤ ·) : Fin 3 → Fin 3 → Prop))

example : System.S4.Satisfies line := ⟨fun _ => le_rfl, fun _ _ _ => le_trans⟩

example : ¬ line.Symmetric := fun h => absurd (h 0 1 (by decide)) (by decide)

/-- One atom, true only at the last world. -/
def V : Valuation (Fin 3) Unit := fun w _ => w = 2

example : Holds line V 0 (.diamond (.atom ())) := ⟨2, by decide, rfl⟩

example : ¬ Holds line V 0 (.box (.atom ())) := fun h =>
  absurd (show (0 : Fin 3) = 2 from h 0 le_rfl) (by decide)

example : Holds line V 2 (.box (.atom ())) := fun v hv => le_antisymm (Fin.le_last v) hv

/-- 4 is the instance `h = 0`, `i = 1`, `j = 2`, `k = 0` of the convergence scheme. -/
example : (Formula.atom ()).convergence 0 1 2 0 =
    .imp (.box (.atom ())) (.box (.box (.atom ()))) := rfl

open TwoDimensional in
/-- On a two-world frame with universal access, "`P` holds here iff it actually holds" is true at
every world designated as actual but is not necessary. -/
example : DiagonalValid (fun _ => True) (Agreement (· = true)) ∧
    ¬ NecessitatedValid ⟨fun _ _ => True⟩ (fun _ => True) (Agreement (· = true)) :=
  ⟨diagonalValid_agreement _, fun h => absurd ((h true trivial false trivial).mpr rfl) (by decide)⟩

open Counterfactual in
/-- Strengthening the antecedent fails for counterfactuals with closest worlds. -/
example : ∃ (rank : Fin 3 → Fin 3 → ℕ) (A B Q : Set (Fin 3)),
    Would (leastSelection rank) 0 A Q ∧ ¬ Would (leastSelection rank) 0 (A ∩ B) Q := by
  refine ⟨fun _ v => v, {1, 2}, {2}, {1}, ?_, fun h => ?_⟩
  · rintro v ⟨hv, _, hle⟩
    have : (v : ℕ) ≤ 1 := hle ⟨1, by simp, rfl⟩
    rcases hv with rfl | rfl
    · rfl
    · exact absurd this (by decide)
  · have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) :=
      h ⟨by simp, ⟨2, by simp, rfl⟩, by rintro _ ⟨u, ⟨-, rfl⟩, rfl⟩; exact le_rfl⟩
    exact absurd this (by decide)

end ModalLogicTest
