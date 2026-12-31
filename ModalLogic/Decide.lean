/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Pi
public import ModalLogic.Cube

/-!
# Finite frames

On a finite frame with a decidable accessibility relation, the frame conditions, truth and
validity can be decided from their definitions. `decide` then checks examples and countermodels.
Validity quantifies over all valuations, so the time it takes grows exponentially with the number
of worlds and atoms.

## Main definitions

* `ModalLogic.Frame.ofBool`: the frame of a relation with values in `Bool`.
* `ModalLogic.decidableHolds`, `ModalLogic.decidableValid`: truth and validity are decidable.
-/

@[expose] public section

universe u v

namespace ModalLogic

variable {World : Type u} {Atom : Type v}

/-- The frame of a relation with values in `Bool`. -/
def Frame.ofBool (r : World → World → Bool) : Frame World :=
  ⟨fun w v => r w v = true⟩

/-- Accessibility in the frame of a `Bool`-valued relation is decidable. -/
instance (r : World → World → Bool) : DecidableRel (Frame.ofBool r).access :=
  fun w v => inferInstanceAs (Decidable (r w v = true))

/-! ### Frame conditions -/

section Conditions

variable [Fintype World] (F : Frame World) [DecidableRel F.access]

/-- Seriality of a finite frame is decidable. -/
instance : Decidable F.Serial := inferInstanceAs (Decidable (∀ w, ∃ v, F.access w v))

/-- Reflexivity of a finite frame is decidable. -/
instance : Decidable F.Reflexive := inferInstanceAs (Decidable (∀ w, F.access w w))

/-- Symmetry of a finite frame is decidable. -/
instance : Decidable F.Symmetric :=
  inferInstanceAs (Decidable (∀ w v, F.access w v → F.access v w))

/-- Transitivity of a finite frame is decidable. -/
instance : Decidable F.Transitive :=
  inferInstanceAs (Decidable (∀ w v u, F.access w v → F.access v u → F.access w u))

/-- Euclideanness of a finite frame is decidable. -/
instance : Decidable F.Euclidean :=
  inferInstanceAs (Decidable (∀ w v u, F.access w v → F.access w u → F.access v u))

/-- The frame condition of a scheme is decidable on finite frames. -/
instance (s : Scheme) : Decidable (s.Condition F) := by
  cases s <;> unfold Scheme.Condition <;> infer_instance

/-- The frame condition of a system is decidable on finite frames. -/
instance (S : System) : Decidable (S.Satisfies F) := by
  cases S <;> unfold System.Satisfies <;> infer_instance

end Conditions

/-! ### Truth and validity -/

/-- Truth at a world of a finite model is decidable. -/
instance decidableHolds [Fintype World] (F : Frame World) (V : Valuation World Atom)
    [DecidableRel F.access] [∀ w a, Decidable (V w a)] :
    ∀ (w : World) (φ : Formula Atom), Decidable (Holds F V w φ)
  | w, .atom a => inferInstanceAs (Decidable (V w a))
  | _, .falsum => inferInstanceAs (Decidable False)
  | w, .imp φ ψ =>
    have := decidableHolds F V w φ
    have := decidableHolds F V w ψ
    inferInstanceAs (Decidable (Holds F V w φ → Holds F V w ψ))
  | w, .box φ =>
    have := fun v => decidableHolds F V v φ
    inferInstanceAs (Decidable (∀ v, F.access w v → Holds F V v φ))
  | w, .diamond φ =>
    have := fun v => decidableHolds F V v φ
    inferInstanceAs (Decidable (∃ v, F.access w v ∧ Holds F V v φ))

/-- For validity it is enough to consider valuations with values in `Bool`. -/
theorem valid_iff_forall_bool {F : Frame World} {φ : Formula Atom} :
    Valid F φ ↔ ∀ (V : World → Atom → Bool) (w : World), Holds F (fun w a => V w a = true) w φ := by
  classical
  refine ⟨fun h V w => h _ w, fun h V w => ?_⟩
  simpa using h (fun w a => decide (V w a)) w

/-- Validity on a finite frame, for finitely many atoms, is decidable. -/
instance decidableValid [Fintype World] [DecidableEq World] [Fintype Atom] [DecidableEq Atom]
    (F : Frame World) [DecidableRel F.access] (φ : Formula Atom) : Decidable (Valid F φ) :=
  decidable_of_iff _ valid_iff_forall_bool.symm

end ModalLogic
