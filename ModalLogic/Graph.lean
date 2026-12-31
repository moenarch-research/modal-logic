/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Logic.Relation
public import ModalLogic.Formula

/-!
# Kripke frames as graphs

A Kripke frame is the same data as a directed graph with loops allowed. This file translates
frames to Mathlib's `Quiver`, so that Mathlib's paths and reachability apply to accessibility.

`Frame.toQuiver` is a definition and not an instance, because several frames may share one type of
worlds. Reachability includes the empty path and closes under composition, so it agrees with
one-step accessibility exactly on the reflexive transitive frames.

## Main statements

* `ModalLogic.Frame.reachable_iff_reflTransGen`: reachability in the quiver of a frame is Mathlib's
  reflexive transitive closure of accessibility.
* `ModalLogic.Frame.reachable_iff_access_iff`: it is accessibility itself if and only if the frame
  is reflexive and transitive.
-/

@[expose] public section

universe u v

namespace ModalLogic.Frame

variable {World : Type u} (F : Frame World)

/-- The quiver with one arrow for each accessibility pair. -/
@[instance_reducible]
def toQuiver : Quiver.{0} World where
  Hom w v := PLift (F.access w v)

/-- There is an arrow from `w` to `v` if and only if `w` accesses `v`. -/
theorem nonempty_hom_iff {w v : World} :
    Nonempty (@Quiver.Hom World F.toQuiver w v) ↔ F.access w v :=
  ⟨fun ⟨h⟩ => h.down, fun h => ⟨⟨h⟩⟩⟩

/-- There is at most one arrow between two worlds. -/
theorem isThin_toQuiver : @Quiver.IsThin World F.toQuiver := by
  intro w v
  change Subsingleton (PLift (F.access w v))
  infer_instance

/-- Reachability in the quiver of a frame is the reflexive transitive closure of accessibility. -/
theorem reachable_iff_reflTransGen {w v : World} :
    @Quiver.Reachable World F.toQuiver w v ↔ Relation.ReflTransGen F.access w v := by
  let := F.toQuiver
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl
    | cons _ e ih => exact ih.tail e.down
  · intro h
    induction h with
    | refl => exact ⟨.nil⟩
    | tail _ e ih =>
      obtain ⟨p⟩ := ih
      exact ⟨p.cons ⟨e⟩⟩

variable {F}

/-- On a reflexive transitive frame, reachability is accessibility. -/
theorem Reflexive.reachable_iff_access (hr : F.Reflexive) (ht : F.Transitive) {w v : World} :
    @Quiver.Reachable World F.toQuiver w v ↔ F.access w v := by
  have : Std.Refl F.access := ⟨hr⟩
  have : IsTrans World F.access := ⟨ht⟩
  rw [reachable_iff_reflTransGen, Relation.reflTransGen_eq_self]

/-- Reachability is accessibility exactly on the reflexive transitive frames. -/
theorem reachable_iff_access_iff :
    (∀ w v, @Quiver.Reachable World F.toQuiver w v ↔ F.access w v) ↔
      F.Reflexive ∧ F.Transitive := by
  refine ⟨fun h => ⟨fun w => ?_, fun w v u hwv hvu => ?_⟩,
    fun h w v => h.1.reachable_iff_access h.2⟩
  · exact (h w w).mp (F.reachable_iff_reflTransGen.mpr .refl)
  · exact (h w u).mp
      (F.reachable_iff_reflTransGen.mpr ((Relation.ReflTransGen.single hwv).tail hvu))

/-- On a transitive frame, a necessity persists along every path. -/
theorem Transitive.holds_box_of_reachable {Atom : Type v} (ht : F.Transitive)
    {V : Valuation World Atom} {φ : Formula Atom} {w v : World}
    (hwv : @Quiver.Reachable World F.toQuiver w v) (hbox : Holds F V w (.box φ)) :
    Holds F V v (.box φ) := by
  let := F.toQuiver
  obtain ⟨p⟩ := hwv
  induction p with
  | nil => exact hbox
  | cons _ e ih => exact ht.valid_axiom4 φ V _ ih _ e.down

end ModalLogic.Frame
