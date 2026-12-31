/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

/-!
# Kripke frames

A Kripke frame is a type of worlds with an accessibility relation. This file defines frames, the
necessity and possibility operators they induce on world-propositions, and the five standard frame
conditions together with the implications between them.

This file has no imports, and none of the definitions and theorems written here uses an axiom.

## Main definitions

* `ModalLogic.Frame`: a type of worlds with an accessibility relation.
* `ModalLogic.Frame.Box`, `ModalLogic.Frame.Dia`: truth at all, or at some, accessible worlds.
* `ModalLogic.Frame.Serial`, `ModalLogic.Frame.Reflexive`, `ModalLogic.Frame.Symmetric`,
  `ModalLogic.Frame.Transitive`, `ModalLogic.Frame.Euclidean`: the standard frame conditions.
* `ModalLogic.Frame.comap`: the frame that a map into a frame induces on its domain.
-/

@[expose] public section

universe u v

namespace ModalLogic

/-- A Kripke frame on `World`: an accessibility relation, with no condition imposed. -/
@[ext]
structure Frame (World : Type u) where
  /-- `F.access w v` means that `v` is accessible from `w`. -/
  access : World → World → Prop

namespace Frame

variable {World : Type u} (F : Frame World)

/-- `F.Box P w`: the world-proposition `P` holds at every world accessible from `w`. A world
without successors makes every `P` necessary. -/
def Box (P : World → Prop) (w : World) : Prop :=
  ∀ v, F.access w v → P v

/-- `F.Dia P w`: the world-proposition `P` holds at some world accessible from `w`. -/
def Dia (P : World → Prop) (w : World) : Prop :=
  ∃ v, F.access w v ∧ P v

/-- Every world accesses at least one world. -/
def Serial : Prop :=
  ∀ w, ∃ v, F.access w v

/-- Every world accesses itself. -/
def Reflexive : Prop :=
  ∀ w, F.access w w

/-- Accessibility can be traversed in either direction. -/
def Symmetric : Prop :=
  ∀ w v, F.access w v → F.access v w

/-- Two accessibility steps can be collapsed to one. -/
def Transitive : Prop :=
  ∀ w v u, F.access w v → F.access v u → F.access w u

/-- Worlds accessible from a common origin access one another. -/
def Euclidean : Prop :=
  ∀ w v u, F.access w v → F.access w u → F.access v u

/-- The frame on `World'` in which `w` accesses `v` when `f w` accesses `f v` in `F`. -/
def comap {World' : Type v} (f : World' → World) : Frame World' where
  access w v := F.access (f w) (f v)

variable {F}

/-- A reflexive frame is serial. -/
theorem Reflexive.serial (h : F.Reflexive) : F.Serial :=
  fun w => ⟨w, h w⟩

/-- A reflexive Euclidean frame is symmetric. -/
theorem Reflexive.symmetric_of_euclidean (hr : F.Reflexive) (he : F.Euclidean) : F.Symmetric :=
  fun w v hwv => he w v w hwv (hr w)

/-- A symmetric Euclidean frame is transitive. -/
theorem Symmetric.transitive_of_euclidean (hs : F.Symmetric) (he : F.Euclidean) : F.Transitive :=
  fun w v u hwv hvu => he v w u (hs w v hwv) hvu

/-- A symmetric transitive frame is Euclidean. -/
theorem Symmetric.euclidean_of_transitive (hs : F.Symmetric) (ht : F.Transitive) : F.Euclidean :=
  fun w v u hwv hwu => ht v w u (hs w v hwv) hwu

/-- A reflexive Euclidean frame is transitive. -/
theorem Reflexive.transitive_of_euclidean (hr : F.Reflexive) (he : F.Euclidean) : F.Transitive :=
  (hr.symmetric_of_euclidean he).transitive_of_euclidean he

/-- A serial, symmetric and transitive frame is reflexive. -/
theorem Serial.reflexive_of_symmetric_transitive (h : F.Serial) (hs : F.Symmetric)
    (ht : F.Transitive) : F.Reflexive := fun w =>
  let ⟨v, hwv⟩ := h w
  ht w v w hwv (hs w v hwv)

/-- On a transitive Euclidean frame, a world and its successors see the same worlds. -/
theorem Transitive.access_iff_of_euclidean (ht : F.Transitive) (he : F.Euclidean) {w v : World}
    (hwv : F.access w v) (u : World) : F.access w u ↔ F.access v u :=
  ⟨he w v u hwv, ht w v u hwv⟩

/-! ### Laws of the necessity operator -/

section Box

variable {P Q : World → Prop} {w : World}

/-- Necessity is monotone. -/
theorem Box.mono (h : F.Box P w) (hPQ : ∀ v, P v → Q v) : F.Box Q w :=
  fun v hwv => hPQ v (h v hwv)

/-- Distribution of necessity over implication. -/
theorem Box.mp (h : F.Box (fun v => P v → Q v) w) (hP : F.Box P w) : F.Box Q w :=
  fun v hwv => h v hwv (hP v hwv)

/-- Necessity distributes over conjunction. -/
theorem box_and_iff : F.Box (fun v => P v ∧ Q v) w ↔ F.Box P w ∧ F.Box Q w :=
  ⟨fun h => ⟨h.mono fun _ => And.left, h.mono fun _ => And.right⟩,
    fun h v hwv => ⟨h.1 v hwv, h.2 v hwv⟩⟩

/-- On a reflexive frame, what is necessary holds. -/
theorem Reflexive.of_box (h : F.Reflexive) (hP : F.Box P w) : P w :=
  hP w (h w)

/-- On a serial frame no proposition is necessary together with its negation. -/
theorem Serial.not_box_not (h : F.Serial) (hP : F.Box P w) : ¬ F.Box (fun v => ¬ P v) w :=
  fun hn => let ⟨v, hwv⟩ := h w; hn v hwv (hP v hwv)

/-- On a transitive frame, what is necessary is necessarily necessary. -/
theorem Transitive.box_box (h : F.Transitive) (hP : F.Box P w) : F.Box (F.Box P) w :=
  fun v hwv u hvu => hP u (h w v u hwv hvu)

/-- On a Euclidean frame, what is not necessary is necessarily not necessary. -/
theorem Euclidean.box_not_box (h : F.Euclidean) (hP : ¬ F.Box P w) :
    F.Box (fun v => ¬ F.Box P v) w :=
  fun v hwv hv => hP fun u hwu => hv u (h w v u hwv hwu)

end Box

end Frame

end ModalLogic
