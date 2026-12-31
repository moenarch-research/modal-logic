/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Frame

/-!
# Propositional modal logic: formulas, truth and validity

This file defines the formulas of propositional modal logic, their truth at a world of a Kripke
model, and validity on a frame. It proves that the schemes K, T, D, B, 4 and 5 are valid on the
corresponding frames. The converse directions are in `ModalLogic.Correspondence`.

Box and diamond are both primitive. They are interdefinable only classically, and none of the
definitions and theorems written here uses an axiom.

## Main definitions

* `ModalLogic.Formula`: modal formulas over a type of atoms.
* `ModalLogic.Holds`: truth of a formula at a world of a model.
* `ModalLogic.Valid`: truth at every world under every valuation.
-/

@[expose] public section

universe u u' v

namespace ModalLogic

/-- Formulas of propositional modal logic over the atoms `Atom`. -/
inductive Formula (Atom : Type v) where
  /-- An atomic formula. -/
  | atom : Atom → Formula Atom
  /-- Falsity. -/
  | falsum : Formula Atom
  /-- Implication. -/
  | imp : Formula Atom → Formula Atom → Formula Atom
  /-- Necessity. -/
  | box : Formula Atom → Formula Atom
  /-- Possibility. -/
  | diamond : Formula Atom → Formula Atom
  deriving Repr, DecidableEq

namespace Formula

variable {Atom : Type v}

/-- Negation: `φ → ⊥`. -/
def neg (φ : Formula Atom) : Formula Atom := .imp φ .falsum

/-- Conjunction in its classical encoding `¬(φ → ¬ψ)`. -/
def conj (φ ψ : Formula Atom) : Formula Atom := neg (.imp φ (neg ψ))

end Formula

/-- A valuation says at which worlds each atom is true. -/
abbrev Valuation (World : Type u) (Atom : Type v) := World → Atom → Prop

variable {World : Type u} {Atom : Type v}

/-- `Holds F V w φ`: the formula `φ` is true at the world `w` of the model `(F, V)`. -/
def Holds (F : Frame World) (V : Valuation World Atom) (w : World) : Formula Atom → Prop
  | .atom a => V w a
  | .falsum => False
  | .imp φ ψ => Holds F V w φ → Holds F V w ψ
  | .box φ => ∀ v, F.access w v → Holds F V v φ
  | .diamond φ => ∃ v, F.access w v ∧ Holds F V v φ

section Holds

variable (F : Frame World) (V : Valuation World Atom) (w : World) (φ ψ : Formula Atom)

/-- An atom is true where the valuation says so. -/
theorem holds_atom (a : Atom) : Holds F V w (.atom a) ↔ V w a := Iff.rfl

/-- Falsity is true nowhere. -/
theorem holds_falsum : Holds F V w .falsum ↔ False := Iff.rfl

/-- An implication is true at a world if truth passes from the antecedent to the consequent there.
-/
theorem holds_imp : Holds F V w (.imp φ ψ) ↔ (Holds F V w φ → Holds F V w ψ) := Iff.rfl

/-- A negation is true where the formula is not. -/
theorem holds_neg : Holds F V w φ.neg ↔ ¬ Holds F V w φ := Iff.rfl

/-- A boxed formula is true where the formula is true at all accessible worlds. -/
theorem holds_box : Holds F V w (.box φ) ↔ F.Box (fun v => Holds F V v φ) w := Iff.rfl

/-- A formula with a diamond is true where the formula is true at some accessible world. -/
theorem holds_diamond : Holds F V w (.diamond φ) ↔ F.Dia (fun v => Holds F V v φ) w := Iff.rfl

end Holds

/-- **Invariance.** Truth in the frame that a surjective map `f` induces is truth at the image under
`f`. In particular the names of the worlds do not matter. -/
theorem holds_comap {World' : Type u'} (F : Frame World) (V : Valuation World Atom)
    {f : World' → World} (hf : Function.Surjective f) (w : World') (φ : Formula Atom) :
    Holds (F.comap f) (fun w => V (f w)) w φ ↔ Holds F V (f w) φ := by
  induction φ generalizing w with
  | atom _ | falsum => exact Iff.rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | box φ ih =>
    refine ⟨fun h v hwv => ?_, fun h v hwv => (ih v).mpr (h (f v) hwv)⟩
    obtain ⟨v, rfl⟩ := hf v
    exact (ih v).mp (h v hwv)
  | diamond φ ih =>
    refine ⟨fun ⟨v, hwv, h⟩ => ⟨f v, hwv, (ih v).mp h⟩, fun ⟨v, hwv, h⟩ => ?_⟩
    obtain ⟨v, rfl⟩ := hf v
    exact ⟨v, hwv, (ih v).mpr h⟩

/-- `Valid F φ`: the formula `φ` is true at every world of `F` under every valuation. -/
def Valid (F : Frame World) (φ : Formula Atom) : Prop :=
  ∀ V w, Holds F V w φ

variable {F : Frame World}

/-- Modus ponens preserves validity. -/
theorem Valid.mp {φ ψ : Formula Atom} (h : Valid F (.imp φ ψ)) (hφ : Valid F φ) : Valid F ψ :=
  fun V w => h V w (hφ V w)

/-- Necessitation preserves validity. -/
theorem Valid.box {φ : Formula Atom} (h : Valid F φ) : Valid F (.box φ) :=
  fun V _ v _ => h V v

/-- K is valid on every frame. -/
theorem valid_axiomK (F : Frame World) (φ ψ : Formula Atom) :
    Valid F (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))) :=
  fun _ _ himp hφ v hwv => himp v hwv (hφ v hwv)

/-- T is valid on reflexive frames. -/
theorem Frame.Reflexive.valid_axiomT (h : F.Reflexive) (φ : Formula Atom) :
    Valid F (.imp (.box φ) φ) :=
  fun _ w hbox => hbox w (h w)

/-- D is valid on serial frames. -/
theorem Frame.Serial.valid_axiomD (h : F.Serial) (φ : Formula Atom) :
    Valid F (.imp (.box φ) (.diamond φ)) := fun _ w hbox =>
  let ⟨v, hwv⟩ := h w
  ⟨v, hwv, hbox v hwv⟩

/-- B is valid on symmetric frames. -/
theorem Frame.Symmetric.valid_axiomB (h : F.Symmetric) (φ : Formula Atom) :
    Valid F (.imp φ (.box (.diamond φ))) :=
  fun _ w hφ v hwv => ⟨w, h w v hwv, hφ⟩

/-- 4 is valid on transitive frames. -/
theorem Frame.Transitive.valid_axiom4 (h : F.Transitive) (φ : Formula Atom) :
    Valid F (.imp (.box φ) (.box (.box φ))) :=
  fun _ w hbox v hwv u hvu => hbox u (h w v u hwv hvu)

/-- 5 is valid on Euclidean frames. -/
theorem Frame.Euclidean.valid_axiom5 (h : F.Euclidean) (φ : Formula Atom) :
    Valid F (.imp (.diamond φ) (.box (.diamond φ))) :=
  fun _ w ⟨u, hwu, hφ⟩ v hwv => ⟨u, h w v u hwv hwu, hφ⟩

end ModalLogic
