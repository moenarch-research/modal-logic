/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Hilbert

/-!
# Soundness and completeness

Every system `S` of the modal cube proves exactly the formulas that are valid on all frames with
`S.Satisfies`. The same holds for derivability from an arbitrary set of premises and local
consequence, that is, truth at every world at which all premises are true.

The proof uses one frame for each set of axioms, the canonical frame. Its worlds are the maximal
consistent sets of formulas, and `T` accesses `U` if `U` contains every `φ` with `□φ ∈ T`. A formula
is true at a world of this frame exactly if it belongs to it. Each of the schemes D, T, B, 4 and 5
is treated once: if the axioms prove its instances, then the canonical frame satisfies its
condition. So completeness holds for every set of these schemes, and the fifteen systems are
special cases.

Soundness holds for frames in every universe. For completeness the frames have worlds in
`Type (max u v)`, where `Type v` is the universe of the atoms and `u` is arbitrary. With `u = 0`
this is `Type v`.

## Main definitions

* `ModalLogic.canonicalFrame`, `ModalLogic.canonicalValuation`: the canonical model.
* `ModalLogic.System.Entails`: local consequence over the frames of a system.
* `ModalLogic.System.Consistent`, `ModalLogic.System.Satisfiable`: the two sides of completeness for
  sets of formulas.

## Main statements

* `ModalLogic.holds_canonical_iff`: the truth lemma.
* `ModalLogic.System.derives_iff_entails`: **soundness and strong completeness**.
* `ModalLogic.System.proves_iff_valid`: soundness and completeness for theorems.
* `ModalLogic.System.Entails.exists_finite`, `ModalLogic.System.satisfiable_iff_finite`: compactness
  of local consequence.
* `ModalLogic.System.not_proves_falsum`: consistency.

## References

* P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*, 2001
* B. F. Chellas, *Modal Logic: An Introduction*, 1980
-/

@[expose] public section

universe u v

namespace ModalLogic

open Formula

variable {World : Type u} {Atom : Type v}

/-! ### The canonical model -/

section Canonical

variable (Ax : Set (Formula Atom))

/-- The worlds of the canonical model of the logic with the axioms `Ax`: the maximal consistent sets
of formulas. -/
abbrev CanonicalWorld : Type v := {T : Set (Formula Atom) // (kCalculus Ax).IsMaximal T}

/-- The canonical frame: `T` accesses `U` if `U` contains every formula that is necessary according
to `T`. -/
def canonicalFrame : Frame (CanonicalWorld Ax) where
  access T U := ∀ φ, .box φ ∈ T.1 → φ ∈ U.1

/-- The canonical valuation: an atom is true at the worlds that contain it. -/
def canonicalValuation : Valuation (CanonicalWorld Ax) Atom :=
  fun T a => .atom a ∈ T.1

variable {Ax} {T U : CanonicalWorld Ax} {φ ψ : Formula Atom}

/-- Each world of the canonical model gives a truth-value assignment: true is what belongs to it. -/
theorem CanonicalWorld.boolVal (T : CanonicalWorld Ax) : BoolVal fun φ => φ ∈ T.1 :=
  ⟨T.2.bot_notMem, fun _ _ => T.2.imp_mem_iff⟩

/-- A diamond belongs to `T` if and only if the box of the negation does not. -/
theorem CanonicalWorld.diamond_mem_iff : .diamond φ ∈ T.1 ↔ .box (neg φ) ∉ T.1 := by
  have h := (T.boolVal.biimp_iff _ _).mp (T.2.mem_of_thm (KProves.dual φ))
  exact h.trans (T.boolVal.neg_iff _)

/-- Accessibility in the canonical frame in terms of diamonds. -/
theorem canonicalFrame_access_iff_diamond :
    (canonicalFrame Ax).access T U ↔ ∀ φ ∈ U.1, .diamond φ ∈ T.1 := by
  refine ⟨fun h φ hφ => CanonicalWorld.diamond_mem_iff.mpr fun hn => ?_, fun h φ hφ => ?_⟩
  · exact (U.boolVal.neg_iff φ).mp (h _ hn) hφ
  · by_contra hn
    refine CanonicalWorld.diamond_mem_iff.mp (h _ ((U.boolVal.neg_iff φ).mpr hn)) ?_
    refine (T.boolVal.imp_iff _ _).mp (T.2.mem_of_thm (KProves.box_mono (.taut fun v hv => ?_))) hφ
    simp only [hv.imp_iff, hv.neg_iff]
    tauto

/-- **Existence lemma.** If `□φ` does not belong to `T`, then `φ` is missing at some world that `T`
accesses. -/
theorem CanonicalWorld.exists_access (h : .box φ ∉ T.1) :
    ∃ U, (canonicalFrame Ax).access T U ∧ φ ∉ U.1 := by
  obtain ⟨U, hU, hTU, hφ⟩ := Calculus.exists_isMaximal (C := kCalculus Ax)
    (Γ := {ψ | .box ψ ∈ T.1}) fun hd => h <| T.2.mem_of_derives <|
      (KProves.derives_box hd).mono (by rintro _ ⟨ψ, hψ, rfl⟩; exact hψ)
  exact ⟨⟨U, hU⟩, fun ψ hψ => hTU hψ, hφ⟩

/-- **Truth lemma.** A formula is true at a world of the canonical model if and only if it belongs
to it. -/
theorem holds_canonical_iff :
    Holds (canonicalFrame Ax) (canonicalValuation Ax) T φ ↔ φ ∈ T.1 := by
  induction φ generalizing T with
  | atom a => exact Iff.rfl
  | falsum => exact (iff_false_intro T.2.bot_notMem).symm
  | imp φ ψ ih₁ ih₂ => exact (imp_congr ih₁ ih₂).trans T.2.imp_mem_iff.symm
  | box φ ih =>
    refine ⟨fun h => ?_, fun h U hTU => ih.mpr (hTU φ h)⟩
    by_contra hn
    obtain ⟨U, hTU, hU⟩ := CanonicalWorld.exists_access hn
    exact hU (ih.mp (h U hTU))
  | diamond φ ih =>
    refine ⟨fun ⟨U, hTU, h⟩ => canonicalFrame_access_iff_diamond.mp hTU φ (ih.mp h), fun h => ?_⟩
    obtain ⟨U, hTU, hU⟩ := CanonicalWorld.exists_access (CanonicalWorld.diamond_mem_iff.mp h)
    exact ⟨U, hTU, ih.mpr (by_contra fun hn => hU ((U.boolVal.neg_iff φ).mpr hn))⟩

/-- If all instances of one of the schemes D, T, B, 4 and 5 are theorems, then the canonical frame
satisfies the condition of the scheme. -/
theorem condition_canonicalFrame {s : Scheme} (h : ∀ φ, KProves Ax (s.form φ)) :
    s.Condition (canonicalFrame Ax) := by
  have mem (T : CanonicalWorld Ax) {φ ψ : Formula Atom} (h : KProves Ax (.imp φ ψ))
      (hφ : φ ∈ T.1) : ψ ∈ T.1 := T.2.imp_mem_iff.mp (T.2.mem_of_thm h) hφ
  cases s with
  | D =>
    intro T
    have hd : .diamond verum ∈ T.1 :=
      mem T (h verum) (T.2.mem_of_thm (.nec (.taut fun v hv => hv.verum_iff.mpr trivial)))
    obtain ⟨U, hTU, -⟩ := CanonicalWorld.exists_access (CanonicalWorld.diamond_mem_iff.mp hd)
    exact ⟨U, hTU⟩
  | T => exact fun T φ hφ => mem T (h φ) hφ
  | B =>
    exact fun T U hTU => canonicalFrame_access_iff_diamond.mpr fun φ hφ => hTU _ (mem T (h φ) hφ)
  | four => exact fun T U W hTU hUW φ hφ => hUW φ (hTU _ (mem T (h φ) hφ))
  | five =>
    exact fun T U W hTU hTW => canonicalFrame_access_iff_diamond.mpr fun φ hφ =>
      hTU _ (mem T (h φ) (canonicalFrame_access_iff_diamond.mp hTW φ hφ))

/-- What is not derivable from `Γ` is false at some world of the canonical model at which all of `Γ`
is true. This holds for every set of axioms. The canonical frame need not validate the axioms. -/
theorem exists_canonicalWorld_not_holds {Γ : Set (Formula Atom)}
    (h : ¬ (kCalculus Ax).Derives Γ φ) :
    ∃ T, (∀ ψ ∈ Γ, Holds (canonicalFrame Ax) (canonicalValuation Ax) T ψ) ∧
      ¬ Holds (canonicalFrame Ax) (canonicalValuation Ax) T φ := by
  obtain ⟨T, hT, hΓ, hφ⟩ := Calculus.exists_isMaximal h
  exact ⟨⟨T, hT⟩, fun ψ hψ => holds_canonical_iff.mpr (hΓ hψ), mt holds_canonical_iff.mp hφ⟩

end Canonical

/-! ### Soundness and strong completeness -/

/-- Derivability from premises is sound: on a frame that validates the axioms, `φ` is true at every
world at which the premises are true. -/
theorem KProves.sound_derives {Ax Γ : Set (Formula Atom)} {φ : Formula Atom}
    (h : (kCalculus Ax).Derives Γ φ) {F : Frame World} (hF : ∀ ψ ∈ Ax, Valid F ψ)
    {V : Valuation World Atom} {w : World} (hΓ : ∀ ψ ∈ Γ, Holds F V w ψ) : Holds F V w φ := by
  induction h with
  | hyp h => exact hΓ _ h
  | thm h => exact KProves.sound h hF V w
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

namespace Scheme

/-- The instances of the schemes in `A` are valid on the frames that satisfy the conditions of these
schemes. -/
theorem valid_of_mem_instances {A : Set Scheme} {F : Frame World} (hF : ∀ s ∈ A, s.Condition F) :
    ∀ ψ ∈ instances (Atom := Atom) A, Valid F ψ := by
  rintro _ ⟨s, hs, φ, rfl⟩
  exact (hF s hs).valid φ

/-- **Soundness and strong completeness for every set of the schemes D, T, B, 4 and 5.** A formula
is derivable from `Γ` in K with these schemes if and only if, on all frames that satisfy the
conditions of the schemes, it is true at every world at which `Γ` is true. -/
theorem derives_iff (A : Set Scheme) (Γ : Set (Formula Atom)) (φ : Formula Atom) :
    (kCalculus (instances A)).Derives Γ φ ↔
      ∀ (World : Type (max u v)) (F : Frame World), (∀ s ∈ A, s.Condition F) →
        ∀ (V : Valuation World Atom) (w : World), (∀ ψ ∈ Γ, Holds F V w ψ) → Holds F V w φ := by
  refine ⟨fun h World F hF V w hΓ => KProves.sound_derives h (valid_of_mem_instances hF) hΓ,
    fun h => ?_⟩
  by_contra hd
  obtain ⟨T, hΓ, hφ⟩ := exists_canonicalWorld_not_holds hd
  have hs : Function.Surjective
      (ULift.down.{u} (α := CanonicalWorld (Atom := Atom) (instances A))) := fun T => ⟨⟨T⟩, rfl⟩
  have hF : ∀ s ∈ A, s.Condition ((canonicalFrame (Atom := Atom) (instances A)).comap
      (ULift.down.{u})) := by
    intro s hs'
    have h (φ : Formula Atom) : KProves (instances A) (s.form φ) := .ax ⟨s, hs', φ, rfl⟩
    exact (condition_canonicalFrame h).comap hs
  exact hφ ((holds_comap _ _ hs ⟨T⟩ φ).mp
    (h _ _ hF _ ⟨T⟩ fun ψ hψ => (holds_comap _ _ hs ⟨T⟩ ψ).mpr (hΓ ψ hψ)))

end Scheme

namespace System

variable {S S' : System} {Γ Δ : Set (Formula Atom)} {φ ψ : Formula Atom}

/-- The axioms of a system are valid on its frames. -/
theorem Satisfies.valid_axioms {F : Frame World} (hF : S.Satisfies F) :
    ∀ ψ ∈ S.axioms (Atom := Atom), Valid F ψ :=
  Scheme.valid_of_mem_instances (satisfies_iff.mp hF)

/-- **Soundness.** The theorems of a system are valid on its frames. -/
theorem Proves.sound (h : S.Proves φ) {F : Frame World} (hF : S.Satisfies F) : Valid F φ :=
  KProves.sound h hF.valid_axioms

/-- `S.Entails Γ φ`: local consequence over the frames of `S`. The formula `φ` is true at every
world of a model on such a frame at which all formulas in `Γ` are true. The worlds are in `Type u`.
-/
def Entails (S : System) (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ (World : Type u) (F : Frame World), S.Satisfies F →
    ∀ (V : Valuation World Atom) (w : World), (∀ ψ ∈ Γ, Holds F V w ψ) → Holds F V w φ

/-- Soundness for derivability from premises. -/
theorem Derives.sound (h : S.Derives Γ φ) : Entails.{u} S Γ φ :=
  fun _ _ hF _ _ hΓ => KProves.sound_derives h hF.valid_axioms hΓ

/-- **Soundness and strong completeness of the fifteen systems.** A formula is derivable from `Γ` in
`S` if and only if it is a local consequence of `Γ` over the frames of `S`. -/
theorem derives_iff_entails : S.Derives Γ φ ↔ Entails.{max u v} S Γ φ := by
  refine (Scheme.derives_iff.{u} {s | s ∈ S.basis} Γ φ).trans ?_
  exact forall₂_congr fun _ _ => imp_congr satisfies_iff.symm Iff.rfl

/-- **Soundness and completeness of the fifteen systems.** The theorems of `S` are the formulas that
are valid on all frames of `S`. -/
theorem proves_iff_valid : S.Proves φ ↔
    ∀ (World : Type (max u v)) (F : Frame World), S.Satisfies F → Valid F φ := by
  rw [← derives_empty_iff, derives_iff_entails.{u}]
  exact ⟨fun h World F hF V w => h World F hF V w fun _ hψ => hψ.elim,
    fun h World F hF V w _ => h World F hF V w⟩

/-! ### Consistency and compactness -/

/-- `S.Consistent Γ`: falsity is not derivable from `Γ` in `S`. -/
def Consistent (S : System) (Γ : Set (Formula Atom)) : Prop :=
  ¬ S.Derives Γ .falsum

/-- `S.Satisfiable Γ`: all formulas in `Γ` are true together at some world of a model on a frame of
`S`. The worlds are in `Type u`. -/
def Satisfiable (S : System) (Γ : Set (Formula Atom)) : Prop :=
  ∃ (World : Type u) (F : Frame World), S.Satisfies F ∧
    ∃ (V : Valuation World Atom) (w : World), ∀ ψ ∈ Γ, Holds F V w ψ

/-- Completeness in terms of sets of formulas: a set is consistent if and only if it is satisfiable.
-/
theorem consistent_iff_satisfiable : S.Consistent Γ ↔ Satisfiable.{max u v} S Γ := by
  rw [Consistent, derives_iff_entails.{u}]
  simp only [Entails, Satisfiable, Holds, not_forall, exists_prop, not_false_eq_true, and_true]

/-- **Compactness of local consequence.** A consequence of `Γ` is a consequence of finitely many
formulas in `Γ`. -/
theorem Entails.exists_finite (h : Entails.{max u v} S Γ φ) :
    ∃ Δ ⊆ Γ, Δ.Finite ∧ Entails.{max u v} S Δ φ := by
  obtain ⟨Δ, hΔ, hf, hd⟩ := (derives_iff_entails.{u}.mpr h).exists_finite
  exact ⟨Δ, hΔ, hf, Derives.sound hd⟩

/-- **Compactness.** A set of formulas is satisfiable on the frames of `S` if and only if every
finite part of it is. -/
theorem satisfiable_iff_finite : Satisfiable.{max u v} S Γ ↔
    ∀ Δ ⊆ Γ, Δ.Finite → Satisfiable.{max u v} S Δ := by
  refine ⟨fun ⟨World, F, hF, V, w, h⟩ Δ hΔ _ => ⟨World, F, hF, V, w, fun ψ hψ => h ψ (hΔ hψ)⟩,
    fun h => consistent_iff_satisfiable.{u}.mp fun hd => ?_⟩
  obtain ⟨Δ, hΔ, hf, hd⟩ := hd.exists_finite
  exact consistent_iff_satisfiable.{u}.mpr (h Δ hΔ hf) hd

/-- The frame with one world that sees itself satisfies the conditions of all fifteen systems. -/
theorem satisfies_total (S : System) : S.Satisfies (⟨fun _ _ => True⟩ : Frame Unit) :=
  satisfies_iff.mpr fun s _ => by
    cases s with
    | D => exact fun _ => ⟨(), trivial⟩
    | T => exact fun _ => trivial
    | B => exact fun _ _ _ => trivial
    | four | five => exact fun _ _ _ _ _ => trivial

/-- **Consistency.** No system proves falsity. -/
theorem not_proves_falsum (S : System) : ¬ S.Proves (.falsum : Formula Atom) :=
  fun h => h.sound S.satisfies_total (fun _ _ => True) ()

end System

end ModalLogic
