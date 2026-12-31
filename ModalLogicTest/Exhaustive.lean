/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ModalLogic

/-!
All frames with two and with three worlds. Frame conditions and validity are computed here from
their definitions, without the theorems that connect them.
-/

namespace ModalLogicTest.Exhaustive

open ModalLogic Formula

/-- The five schemes. -/
def allSchemes : List Scheme := [.D, .T, .B, .four, .five]

/-- The fifteen systems. -/
def allSystems : List System :=
  [.K, .KB, .K4, .K5, .K45, .KD, .KDB, .KD4, .KD5, .KD45, .KT, .KTB, .S4, .KB5, .S5]

/-- Nothing is missing in the two lists. -/
example : (∀ s, s ∈ allSchemes) ∧ (∀ S, S ∈ allSystems) ∧ allSystems.length = 15 ∧
    allSystems.Nodup :=
  ⟨fun s => by cases s <;> decide, fun S => by cases S <;> decide, rfl, by decide⟩

/-- The relation on `Fin n` whose graph is given by the bits of a number. The numbers below
`2 ^ (n * n)` give all relations. -/
def rel (n code : ℕ) (w v : Fin n) : Bool := code.testBit (w.val * n + v.val)

/-! ### Two worlds, for all relations -/

/-- **Correspondence** of D, T, B, 4 and 5 on all 16 frames. -/
example : ∀ r : Fin 2 → Fin 2 → Bool, ∀ s ∈ allSchemes,
    s.Condition (.ofBool r) ↔ Valid (.ofBool r) (s.form (.atom ())) := by
  decide +kernel

/-- `Satisfies` holds exactly if the axioms of the system are valid. -/
example : ∀ r : Fin 2 → Fin 2 → Bool, ∀ S ∈ allSystems,
    S.Satisfies (.ofBool r) ↔ ∀ s ∈ S.basis, Valid (.ofBool r) (s.form (.atom ())) := by
  decide +kernel

/-- K and the dual scheme are valid on every frame. -/
example : ∀ r : Fin 2 → Fin 2 → Bool,
    Valid (.ofBool r) (axiomK (.atom false) (.atom true)) ∧
      Valid (.ofBool r) (axiomDual (.atom false)) := by
  decide +kernel

/-! ### Three worlds

There are 512 frames. The first example is checked by the kernel. The `#guard` commands are
evaluated by the Lean interpreter and not checked by the kernel. -/

/-- For each frame, the systems whose condition it satisfies. -/
def satisfied : List (List Bool) :=
  ((List.range 512).map fun c =>
    allSystems.map fun S => decide (S.Satisfies (.ofBool (rel 3 c)))).eraseDups

/-- **Inclusions and differences of the systems.** The frames with three worlds tell all fifteen
systems apart. Among them, the frames of `S'` are frames of `S` exactly if the axioms of `S` are
schemes of `S'`, which is the criterion of `System.proves_imp_proves_iff`. -/
example : (allSystems.zipIdx.all fun (S, i) => allSystems.zipIdx.all fun (S', j) =>
    (satisfied.all fun l => !l[j]! || l[i]!) == decide (S.basis ⊆ S'.schemes)) = true := by
  decide +kernel

/-! Of the 225 pairs of systems, 69 are inclusions, the 15 trivial ones counted. No two different
systems include each other. -/

#guard (allSystems.flatMap fun S => allSystems.filter fun S' => S.basis ⊆ S'.schemes).length = 69

#guard allSystems.all fun S => allSystems.all fun S' =>
  S = S' || !(decide (S.basis ⊆ S'.schemes) && decide (S'.basis ⊆ S.schemes))

/-! Correspondence of the five schemes, with validity computed from the truth definition. -/

#guard (List.range 512).all fun c => allSchemes.all fun s =>
  decide (s.Condition (.ofBool (rel 3 c))) ==
    decide (Valid (.ofBool (rel 3 c)) (s.form (.atom ())))

/-! On the frames of a system all of its schemes hold, also those that are not axioms. -/

#guard (List.range 512).all fun c => allSystems.all fun S =>
  !decide (S.Satisfies (.ofBool (rel 3 c))) ||
    S.schemes.all fun s => decide (s.Condition (.ofBool (rel 3 c)))

/-! All 32 combinations of the schemes: the generated system has the right frames, and every system
is generated. -/

#guard allSchemes.sublists.length = 32

#guard allSchemes.sublists.all fun A => (List.range 512).all fun c =>
  decide ((System.ofSchemes A).Satisfies (.ofBool (rel 3 c))) ==
    A.all fun s => decide (s.Condition (.ofBool (rel 3 c)))

#guard allSystems.all fun S => S ∈ allSchemes.sublists.map System.ofSchemes

end ModalLogicTest.Exhaustive
