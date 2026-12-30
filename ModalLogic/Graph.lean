/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Logic.Relation
public import ModalLogic.Formula

/-!
# Kripke frames as graphs

A Kripke frame is the same data as a directed graph with loops allowed. This file translates
frames to Mathlib's `Digraph` and `Quiver`, so that Mathlib's paths and reachability apply to
accessibility.

`Frame.toQuiver` is a definition and not an instance, because several frames may share one type of
worlds. Reachability includes the empty path and closes under composition, so it agrees with
one-step accessibility only on reflexive transitive frames.
-/

@[expose] public section

universe u v

namespace ModalLogic.Frame

variable {World : Type u} (F : Frame World)

/-- The directed graph whose edges are the accessibility pairs, loops included. -/
def toDigraph : Digraph World :=
  ⟨F.access⟩

/-- The frame whose accessibility is adjacency in a directed graph. -/
def ofDigraph (G : Digraph World) : Frame World :=
  ⟨G.Adj⟩

@[simp]
theorem toDigraph_adj {w v : World} : F.toDigraph.Adj w v ↔ F.access w v := Iff.rfl

@[simp]
theorem ofDigraph_access (G : Digraph World) {w v : World} :
    (ofDigraph G).access w v ↔ G.Adj w v := Iff.rfl

@[simp]
theorem ofDigraph_toDigraph : ofDigraph F.toDigraph = F := rfl

@[simp]
theorem toDigraph_ofDigraph (G : Digraph World) : (ofDigraph G).toDigraph = G := rfl

/-- The quiver with one arrow for each accessibility pair. -/
@[instance_reducible]
def toQuiver : Quiver.{0} World where
  Hom w v := PLift (F.access w v)

theorem nonempty_hom_iff {w v : World} :
    Nonempty (@Quiver.Hom World F.toQuiver w v) ↔ F.access w v :=
  ⟨fun ⟨h⟩ => h.down, fun h => ⟨⟨h⟩⟩⟩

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
