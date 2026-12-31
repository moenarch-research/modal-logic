/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ModalLogic

/-!
The Lemmon–Scott correspondence on all frames with two worlds, and the decision procedure of the
fifteen systems on the schemes that they do not prove.
-/

namespace ModalLogicTest.ExhaustiveConvergence

open ModalLogic Formula

variable {World : Type*} [Fintype World] [DecidableEq World]

/-- Is there a path of exactly `n` steps? Computed step by step, without quivers. -/
def steps (r : World → World → Bool) : ℕ → World → World → Bool
  | 0, w, v => decide (w = v)
  | n + 1, w, v => decide (∃ u, r w u = true ∧ steps r n u v = true)

/-- `ExactPath`, which is defined by the length of paths in a quiver, agrees with this. -/
theorem steps_iff {r : World → World → Bool} {n : ℕ} {w v : World} :
    steps r n w v = true ↔ (Frame.ofBool r).ExactPath n w v := by
  induction n generalizing w with
  | zero => simp [steps]
  | succ n ih => simp [steps, ih, Frame.exactPath_succ, Frame.ofBool]

instance (r : World → World → Bool) (n : ℕ) (w v : World) :
    Decidable ((Frame.ofBool r).ExactPath n w v) :=
  decidable_of_iff _ steps_iff

instance (r : World → World → Bool) (h i j k : ℕ) :
    Decidable ((Frame.ofBool r).Convergent h i j k) :=
  inferInstanceAs (Decidable (∀ w a b, (Frame.ofBool r).ExactPath h w a →
    (Frame.ofBool r).ExactPath j w b →
      ∃ c, (Frame.ofBool r).ExactPath i a c ∧ (Frame.ofBool r).ExactPath k b c))

/-- The condition and the validity of the scheme, both computed. -/
def agrees (r : Fin 2 → Fin 2 → Bool) (h i j k : ℕ) : Bool :=
  decide ((Frame.ofBool r).Convergent h i j k) ==
    decide (Valid (.ofBool r) ((Formula.atom ()).convergence h i j k))

/-- **Lemmon–Scott** for all `h`, `i`, `j`, `k` up to 1, on all 16 frames with two worlds. -/
example : ∀ r : Fin 2 → Fin 2 → Bool, ∀ h < 2, ∀ i < 2, ∀ j < 2, ∀ k < 2,
    agrees r h i j k = true := by
  decide +kernel

/-! The same up to 2, evaluated by the interpreter. -/

#guard (List.range 81).all fun c =>
  decide (∀ r : Fin 2 → Fin 2 → Bool, agrees r (c % 3) (c / 3 % 3) (c / 9 % 3) (c / 27) = true)

/-- The five standard conditions are the convergence conditions for these numbers. -/
example : ∀ r : Fin 2 → Fin 2 → Bool,
    ((Frame.ofBool r).Convergent 0 1 0 1 ↔ (Frame.ofBool r).Serial) ∧
    ((Frame.ofBool r).Convergent 0 1 0 0 ↔ (Frame.ofBool r).Reflexive) ∧
    ((Frame.ofBool r).Convergent 0 0 1 1 ↔ (Frame.ofBool r).Symmetric) ∧
    ((Frame.ofBool r).Convergent 0 1 2 0 ↔ (Frame.ofBool r).Transitive) ∧
    ((Frame.ofBool r).Convergent 1 0 1 1 ↔ (Frame.ofBool r).Euclidean) := by
  decide +kernel

/-! ### The decision procedure -/

/-- The fifteen systems. -/
def allSystems : List System :=
  [.K, .KB, .K4, .K5, .K45, .KD, .KDB, .KD4, .KD5, .KD45, .KT, .KTB, .S4, .KB5, .S5]

/-- For every scheme that a system does not contain, the procedure answers that the scheme is not a
theorem. It is evaluated by the interpreter here. -/
def refuted : List (System × Scheme) :=
  allSystems.flatMap fun S => [.D, .T, .B, .four, .five].filterMap fun s =>
    if s ∈ S.schemes then none else some (S, s)

#guard refuted.length = 44
#guard refuted.all fun (S, s) => !decide (S.Proves (s.form (.atom ())))

/-- The same checked by the kernel, where one world is enough for a countermodel. -/
example : ¬ System.KB5.Proves (axiomD (.atom ())) ∧ ¬ System.KB5.Proves (axiomT (.atom ())) ∧
    ¬ System.S5.Proves (.atom ()) ∧ ¬ System.K4.Proves (.diamond (verum : Formula Unit)) := by
  decide +kernel

end ModalLogicTest.ExhaustiveConvergence
