/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Completeness
public import ModalLogic.Correspondence
public import ModalLogic.Decide

/-!
# The shape of the cube

This file compares the fifteen systems by their theorems. For each system it says which of the
schemes D, T, B, 4 and 5 are theorems. This decides which systems are contained in which, and shows
that the systems are pairwise different. Every other combination of the five schemes has the same
theorems as one of the fifteen.

That a system proves a scheme is shown by a derivation in `ModalLogic.Hilbert`. That it does not is
shown by a frame with three worlds. For the last statement completeness is used: two combinations of
schemes have the same theorems if they have the same frames.

## Main definitions

* `ModalLogic.System.ofSchemes`: the system that a list of schemes generates.

## Main statements

* `ModalLogic.System.proves_atom_iff`: which of the five schemes each system proves.
* `ModalLogic.System.proves_imp_proves_iff`: which systems are contained in which.
* `ModalLogic.System.eq_of_proves_iff`: the fifteen systems are pairwise different.
* `ModalLogic.System.proves_ofSchemes_iff`: every combination of the five schemes gives one of them.

## References

* B. F. Chellas, *Modal Logic: An Introduction*, 1980
* J. Garson, *Modal Logic*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

universe u v

namespace ModalLogic

open Formula

variable {World : Type u} {Atom : Type v}

/-- Each of the five schemes, for a single atom, is valid on exactly the frames that satisfy its
condition. This collects the correspondences of `ModalLogic.Correspondence`. -/
theorem Scheme.condition_iff_valid (s : Scheme) (F : Frame World) (a : Atom) :
    s.Condition F ↔ Valid F (s.form (.atom a)) := by
  refine ⟨fun h => h.valid _, fun h => ?_⟩
  have h' : Valid F (s.form (.atom ())) := fun V w => by
    have := h (fun v _ => V v ()) w
    have e : (s.form (.atom ())).subst (fun _ => .atom a) = s.form (.atom a) :=
      s.subst_form (.atom ()) fun _ => .atom a
    rwa [← e, holds_subst] at this
  cases s with
  | D => exact F.serial_iff_valid_axiomD.mpr h'
  | T => exact F.reflexive_iff_valid_axiomT.mpr h'
  | B => exact F.symmetric_iff_valid_axiomB.mpr h'
  | four => exact F.transitive_iff_valid_axiom4.mpr h'
  | five => exact F.euclidean_iff_valid_axiom5.mpr h'

namespace System

variable {S S' : System} {φ : Formula Atom}

/-! ### Which systems are contained in which -/

/-- If a system does not contain a scheme, then some frame with three worlds satisfies the condition
of the system but not that of the scheme. -/
theorem exists_countermodel {s : Scheme} (h : s ∉ S.schemes) :
    ∃ r : Fin 3 → Fin 3 → Bool, S.Satisfies (.ofBool r) ∧ ¬ s.Condition (.ofBool r) := by
  -- Six frames are enough. The world 2 is there only to have the same number of worlds.
  let frames : List (List (Fin 3 × Fin 3)) :=
    [[], [(0, 1), (1, 1), (2, 2)], [(0, 1), (1, 0), (2, 2)], [(0, 0), (0, 1), (1, 1), (2, 2)],
      [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)],
      [(0, 1), (1, 1), (1, 2), (2, 1), (2, 2)]]
  have key : ∃ l ∈ frames, S.Satisfies (.ofBool fun w v => decide ((w, v) ∈ l)) ∧
      ¬ s.Condition (.ofBool fun w v => decide ((w, v) ∈ l)) := by
    revert h
    cases S <;> cases s <;> decide
  obtain ⟨_, _, h₁, h₂⟩ := key
  exact ⟨_, h₁, h₂⟩

/-- **Which schemes a system proves.** The instance of a scheme for an atom is a theorem of `S` if
and only if the scheme is in the list `S.schemes`. -/
theorem proves_atom_iff {s : Scheme} (a : Atom) :
    S.Proves (s.form (.atom a)) ↔ s ∈ S.schemes := by
  refine ⟨fun h => ?_, fun h => proves_of_mem_schemes h _⟩
  by_contra hs
  obtain ⟨r, hr, hn⟩ := exists_countermodel hs
  exact hn ((s.condition_iff_valid _ a).mpr (h.sound hr))

/-- **Inclusions of the cube.** Every theorem of `S` is a theorem of `S'` if and only if the axioms
of `S` are among the schemes of `S'`. The right side can be decided. At least one atom is needed:
without atoms, `KD` and `KT` have the same theorems. -/
theorem proves_imp_proves_iff [Nonempty Atom] :
    (∀ φ : Formula Atom, S.Proves φ → S'.Proves φ) ↔ S.basis ⊆ S'.schemes := by
  refine ⟨fun h s hs => ?_, fun h φ hφ => hφ.of_basis_subset h⟩
  let a := Classical.arbitrary Atom
  exact (proves_atom_iff a).mp (h _ (proves_of_mem_basis hs _))

/-- **The fifteen systems are pairwise different**: systems with the same theorems are equal. -/
theorem eq_of_proves_iff [Nonempty Atom] (h : ∀ φ : Formula Atom, S.Proves φ ↔ S'.Proves φ) :
    S = S' := by
  have h₁ := proves_imp_proves_iff.mp fun φ => (h φ).mp
  have h₂ := proves_imp_proves_iff.mp fun φ => (h φ).mpr
  revert h₁ h₂
  clear h
  cases S <;> cases S' <;> decide

/-- The system that a list of schemes generates. -/
def ofSchemes (A : List Scheme) : System :=
  let serial := .D ∈ A
  if .T ∈ A ∨ serial ∧ .B ∈ A ∧ (.four ∈ A ∨ .five ∈ A) then
    if .five ∈ A ∨ .B ∈ A ∧ .four ∈ A then .S5
    else if .B ∈ A then .KTB else if .four ∈ A then .S4 else .KT
  else if .B ∈ A then
    if .four ∈ A ∨ .five ∈ A then .KB5 else if serial then .KDB else .KB
  else if serial then
    if .five ∈ A then if .four ∈ A then .KD45 else .KD5 else if .four ∈ A then .KD4 else .KD
  else
    if .five ∈ A then if .four ∈ A then .K45 else .K5 else if .four ∈ A then .K4 else .K

/-- The frames of the generated system are those that satisfy the conditions of all the schemes. -/
theorem satisfies_ofSchemes_iff {A : List Scheme} {F : Frame World} :
    (ofSchemes A).Satisfies F ↔ ∀ s ∈ A, s.Condition F := by
  have forall_iff : (∀ s ∈ A, s.Condition F) ↔ (.D ∈ A → F.Serial) ∧ (.T ∈ A → F.Reflexive) ∧
      (.B ∈ A → F.Symmetric) ∧ (.four ∈ A → F.Transitive) ∧ (.five ∈ A → F.Euclidean) :=
    ⟨fun h => ⟨h .D, h .T, h .B, h .four, h .five⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ s => by
      cases s <;> assumption⟩
  have h₁ : F.Reflexive → F.Serial := Frame.Reflexive.serial
  have h₂ : F.Reflexive → F.Euclidean → F.Symmetric := Frame.Reflexive.symmetric_of_euclidean
  have h₃ : F.Symmetric → F.Euclidean → F.Transitive := Frame.Symmetric.transitive_of_euclidean
  have h₄ : F.Symmetric → F.Transitive → F.Euclidean := Frame.Symmetric.euclidean_of_transitive
  have h₅ : F.Serial → F.Symmetric → F.Transitive → F.Reflexive :=
    Frame.Serial.reflexive_of_symmetric_transitive
  rw [forall_iff]
  by_cases hD : .D ∈ A <;> by_cases hT : .T ∈ A <;> by_cases hB : .B ∈ A <;>
    by_cases h4 : .four ∈ A <;> by_cases h5 : .five ∈ A <;>
    simp only [ofSchemes, hD, hT, hB, h4, h5, Satisfies, or_true, or_false,
      and_true, true_and, and_false, ite_true, ite_false, true_implies, false_implies] <;>
    grind

/-- **There are no other combinations.** Whatever schemes among D, T, B, 4 and 5 are added to K, the
result has the same theorems as one of the fifteen systems. -/
theorem proves_ofSchemes_iff {A : List Scheme} :
    (ofSchemes A).Proves φ ↔ KProves (Scheme.instances {s | s ∈ A}) φ := by
  refine proves_iff_valid.{0}.trans (Iff.trans ?_
    ((Scheme.derives_iff.{0} {s | s ∈ A} ∅ φ).symm.trans Calculus.derives_empty_iff))
  exact forall₂_congr fun World F => ⟨fun h hF V w _ => h (satisfies_ofSchemes_iff.mpr hF) V w,
    fun h hF V w => h (satisfies_ofSchemes_iff.mp hF) V w fun _ hψ => hψ.elim⟩

end System

end ModalLogic
