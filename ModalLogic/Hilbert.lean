/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.Tauto
public import ModalLogic.Calculus
public import ModalLogic.Cube

/-!
# Hilbert systems

`KProves Ax φ` says that `φ` is derivable in the least normal modal logic K with the formulas in
`Ax` as additional axioms. The axioms of K are the propositional tautologies and the scheme K. There
is one more axiom scheme, `◇φ ↔ ¬□¬φ`, because box and diamond are both primitive in
`ModalLogic.Formula`. The rules are modus ponens and necessitation.

Both rules apply to the additional axioms as well: `KProves {p} (□p)` holds. So the formulas in `Ax`
are axioms and not premises. There is no rule of substitution. If `Ax` consists of all instances of
some schemes, the theorems are closed under substitution, as Blackburn, de Rijke and Venema require
of a normal modal logic. For an arbitrary set `Ax`, such as `{p}`, they need not be.

`System.Proves S φ` is the case in which `Ax` consists of the instances of the schemes in
`System.basis S`. The basis is small, and the other schemes of the system are derived here. For
example `S5` has the axioms T and 5, and `System.S5.Proves` contains D, B and 4.

`System.Derives S Γ φ` is derivability from the premises `Γ` for local consequence: theorems and
premises are closed under modus ponens, but necessitation applies to theorems only.

## Main definitions

* `ModalLogic.KProves`: derivability in K with additional axioms.
* `ModalLogic.System.Proves`, `ModalLogic.System.Derives`: the fifteen systems.
* `ModalLogic.Formula.subst`: substitution of formulas for atoms.

## Main statements

* `ModalLogic.KProves.sound`: theorems are valid on every frame on which the axioms are valid.
* `ModalLogic.KProves.axiom4_of_axiomB_axiom5` and its neighbours: derivations of schemes from other
  schemes.
* `ModalLogic.System.Proves.subst`: the theorems of a system are closed under substitution.
* `ModalLogic.System.derives_iff_list`: `φ` is derivable from `Γ` if and only if a formula
  `ψ₁ → … → ψₙ → φ` with `ψ₁, …, ψₙ ∈ Γ` is a theorem.

## References

* B. F. Chellas, *Modal Logic: An Introduction*, 1980
* P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*, 2001
-/

@[expose] public section

universe u v w

namespace ModalLogic

variable {World : Type u} {Atom : Type v}

/-! ### More connectives -/

namespace Formula

/-- Truth, as `⊥ → ⊥`. -/
def verum : Formula Atom := .imp .falsum .falsum

/-- Disjunction in its classical encoding `¬φ → ψ`. -/
def disj (φ ψ : Formula Atom) : Formula Atom := .imp (neg φ) ψ

/-- Equivalence, as the conjunction of both implications. -/
def biimp (φ ψ : Formula Atom) : Formula Atom := conj (.imp φ ψ) (.imp ψ φ)

/-- The formula `ψ₁ → … → ψₙ → φ` for the list `ψ₁, …, ψₙ`. -/
def impList (L : List (Formula Atom)) (φ : Formula Atom) : Formula Atom :=
  L.foldr .imp φ

/-- Simultaneous substitution of formulas for atoms. -/
def subst {Atom' : Type w} (σ : Atom → Formula Atom') : Formula Atom → Formula Atom'
  | .atom a => σ a
  | .falsum => .falsum
  | .imp φ ψ => .imp (subst σ φ) (subst σ ψ)
  | .box φ => .box (subst σ φ)
  | .diamond φ => .diamond (subst σ φ)

end Formula

open Formula

/-- An assignment of truth values to modal formulas that respects falsity and implication. The
atoms, boxes and diamonds may have any values. -/
abbrev BoolVal (v : Formula Atom → Prop) : Prop := IsBoolean .falsum .imp v

/-- Propositional tautologies in the modal language, with boxes and diamonds counted as atoms. -/
abbrev Tautology (φ : Formula Atom) : Prop := IsTautology .falsum .imp φ

namespace IsBoolean

variable {v : Formula Atom → Prop} (hv : BoolVal v) (φ ψ : Formula Atom)
include hv

/-- Falsity is false. -/
theorem falsum_iff : v .falsum ↔ False := iff_false_intro hv.not_bot

/-- A negation is true when the formula is false. -/
theorem neg_iff : v (neg φ) ↔ ¬ v φ := by
  rw [neg, hv.imp_iff, hv.falsum_iff]

/-- `verum` is true. -/
theorem verum_iff : v verum ↔ True := by
  simp [verum, hv.imp_iff]

/-- A conjunction is true when both parts are. -/
theorem conj_iff : v (conj φ ψ) ↔ v φ ∧ v ψ := by
  rw [conj, hv.neg_iff, hv.imp_iff, hv.neg_iff]
  tauto

/-- A disjunction is true when one of the parts is. -/
theorem disj_iff : v (disj φ ψ) ↔ v φ ∨ v ψ := by
  rw [disj, hv.imp_iff, hv.neg_iff]
  tauto

/-- An equivalence is true when both parts have the same truth value. -/
theorem biimp_iff : v (biimp φ ψ) ↔ (v φ ↔ v ψ) := by
  rw [biimp, hv.conj_iff, hv.imp_iff, hv.imp_iff]
  tauto

/-- An iterated implication is true when the conclusion is true or one of the premises false. -/
theorem impList_iff (L : List (Formula Atom)) : v (impList L φ) ↔ ((∀ ψ ∈ L, v ψ) → v φ) := by
  induction L with
  | nil => simp [impList]
  | cons ψ L ih =>
    change v (.imp ψ (impList L φ)) ↔ _
    rw [hv.imp_iff, ih, List.forall_mem_cons, and_imp]

end IsBoolean

/-- Truth at a world is a truth-value assignment. -/
theorem boolVal_holds (F : Frame World) (V : Valuation World Atom) (w : World) :
    BoolVal fun φ => Holds F V w φ :=
  ⟨id, fun _ _ => Iff.rfl⟩

section Holds

variable (F : Frame World) (V : Valuation World Atom) (w : World) (φ ψ : Formula Atom)

/-- `verum` is true at every world. -/
theorem holds_verum : Holds F V w .verum := id

/-- Truth of a conjunction at a world. -/
theorem holds_conj : Holds F V w (φ.conj ψ) ↔ Holds F V w φ ∧ Holds F V w ψ :=
  (boolVal_holds F V w).conj_iff φ ψ

/-- Truth of a disjunction at a world. -/
theorem holds_disj : Holds F V w (φ.disj ψ) ↔ Holds F V w φ ∨ Holds F V w ψ :=
  (boolVal_holds F V w).disj_iff φ ψ

/-- Truth of an equivalence at a world. -/
theorem holds_biimp : Holds F V w (φ.biimp ψ) ↔ (Holds F V w φ ↔ Holds F V w ψ) :=
  (boolVal_holds F V w).biimp_iff φ ψ

/-- **Substitution lemma.** A substitution instance is true where the formula is true under the
valuation that reads each atom as the formula substituted for it. -/
theorem holds_subst {Atom' : Type w} (V : Valuation World Atom') (σ : Atom → Formula Atom') :
    Holds F V w (φ.subst σ) ↔ Holds F (fun v a => Holds F V v (σ a)) w φ := by
  induction φ generalizing w with
  | atom _ | falsum => exact Iff.rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | box φ ih => exact forall₂_congr fun v _ => ih v
  | diamond φ ih => exact exists_congr fun v => and_congr_right fun _ => ih v

end Holds

/-- The dual scheme, `◇φ ↔ ¬□¬φ`. It has to be an axiom because the diamond is primitive. -/
abbrev Formula.axiomDual (φ : Formula Atom) : Formula Atom :=
  biimp (.diamond φ) (neg (.box (neg φ)))

/-- The dual scheme is valid on every frame. -/
theorem valid_axiomDual (F : Frame World) (φ : Formula Atom) : Valid F (axiomDual φ) := by
  intro V w
  rw [holds_biimp, holds_neg]
  simp only [Holds, neg, not_forall, not_not, exists_prop, imp_false]

/-! ### K with additional axioms -/

/-- `KProves Ax φ`: the formula `φ` is derivable in K with the additional axioms `Ax`. Necessitation
applies to them as to all theorems, so they are not premises; for premises see
`ModalLogic.System.Derives`. The set `Ax` is used as it is. To add a scheme, take the set of all its
instances. -/
inductive KProves (Ax : Set (Formula Atom)) : Formula Atom → Prop
  /-- Additional axioms. -/
  | ax {φ : Formula Atom} : φ ∈ Ax → KProves Ax φ
  /-- Propositional tautologies. -/
  | taut {φ : Formula Atom} : Tautology φ → KProves Ax φ
  /-- `□(φ → ψ) → (□φ → □ψ)`. -/
  | axiomK (φ ψ : Formula Atom) : KProves Ax (axiomK φ ψ)
  /-- `◇φ ↔ ¬□¬φ`. -/
  | dual (φ : Formula Atom) : KProves Ax (axiomDual φ)
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom} : KProves Ax (.imp φ ψ) → KProves Ax φ → KProves Ax ψ
  /-- Necessitation. -/
  | nec {φ : Formula Atom} : KProves Ax φ → KProves Ax (.box φ)

namespace KProves

variable {Ax Ax' : Set (Formula Atom)} {φ ψ χ θ : Formula Atom}

/-- **Soundness.** If the additional axioms are valid on a frame, so are all theorems. -/
theorem sound (h : KProves Ax φ) {F : Frame World} (hF : ∀ ψ ∈ Ax, Valid F ψ) : Valid F φ := by
  induction h with
  | ax h => exact hF _ h
  | taut h => exact fun V w => h _ (boolVal_holds F V w)
  | axiomK φ ψ => exact valid_axiomK F φ ψ
  | dual φ => exact valid_axiomDual F φ
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

/-- If the axioms `Ax` are theorems of another logic, so is everything that `Ax` proves. -/
theorem mono (h : KProves Ax φ) (hAx : ∀ ψ ∈ Ax, KProves Ax' ψ) : KProves Ax' φ := by
  induction h with
  | ax h => exact hAx _ h
  | taut h => exact .taut h
  | axiomK φ ψ => exact .axiomK φ ψ
  | dual φ => exact .dual φ
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.nec

/-- A substitution instance of a theorem is a theorem, if this is so for the axioms. -/
theorem subst {Atom' : Type w} {Ax' : Set (Formula Atom')} (h : KProves Ax φ)
    (σ : Atom → Formula Atom') (hAx : ∀ ψ ∈ Ax, KProves Ax' (ψ.subst σ)) :
    KProves Ax' (φ.subst σ) := by
  induction h with
  | ax h => exact hAx _ h
  | taut h => exact .taut (h.map (Formula.subst σ) rfl fun _ _ => rfl)
  | axiomK φ ψ => exact .axiomK _ _
  | dual φ => exact .dual _
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.nec

/-! ### Derived rules -/

/-- What follows propositionally from a theorem is a theorem. -/
theorem of₁ (h₁ : KProves Ax φ) (h : ∀ v, BoolVal v → v φ → v ψ) : KProves Ax ψ :=
  .mp (.taut fun v hv => (hv.imp_iff _ _).mpr (h v hv)) h₁

/-- What follows propositionally from two theorems is a theorem. -/
theorem of₂ (h₁ : KProves Ax φ) (h₂ : KProves Ax ψ) (h : ∀ v, BoolVal v → v φ → v ψ → v χ) :
    KProves Ax χ :=
  .mp (h₁.of₁ fun v hv hφ => (hv.imp_iff _ _).mpr (h v hv hφ)) h₂

/-- What follows propositionally from three theorems is a theorem. -/
theorem of₃ (h₁ : KProves Ax φ) (h₂ : KProves Ax ψ) (h₃ : KProves Ax χ)
    (h : ∀ v, BoolVal v → v φ → v ψ → v χ → v θ) : KProves Ax θ :=
  .mp (h₁.of₂ h₂ fun v hv hφ hψ => (hv.imp_iff _ _).mpr (h v hv hφ hψ)) h₃

/-- Implications compose. -/
theorem trans (h₁ : KProves Ax (.imp φ ψ)) (h₂ : KProves Ax (.imp ψ χ)) :
    KProves Ax (.imp φ χ) :=
  h₁.of₂ h₂ fun v hv => by simp only [hv.imp_iff]; tauto

/-- Contraposition. -/
theorem contrapose (h : KProves Ax (.imp φ ψ)) : KProves Ax (.imp ψ.neg φ.neg) :=
  h.of₁ fun v hv => by simp only [hv.imp_iff, hv.neg_iff]; tauto

/-- Boxes are monotone. -/
theorem box_mono (h : KProves Ax (.imp φ ψ)) : KProves Ax (.imp (.box φ) (.box ψ)) :=
  .mp (.axiomK φ ψ) (.nec h)

/-- Equivalents may be exchanged under a box. -/
theorem box_congr (h : KProves Ax (biimp φ ψ)) : KProves Ax (biimp (.box φ) (.box ψ)) :=
  have h₁ : KProves Ax (.imp φ ψ) :=
    h.of₁ fun v hv => by simp only [hv.imp_iff, hv.biimp_iff]; tauto
  have h₂ : KProves Ax (.imp ψ φ) :=
    h.of₁ fun v hv => by simp only [hv.imp_iff, hv.biimp_iff]; tauto
  h₁.box_mono.of₂ h₂.box_mono fun v hv => by simp only [hv.imp_iff, hv.biimp_iff]; tauto

/-- Diamonds are monotone. -/
theorem diamond_mono (h : KProves Ax (.imp φ ψ)) :
    KProves Ax (.imp (.diamond φ) (.diamond ψ)) :=
  h.contrapose.box_mono.of₃ (.dual φ) (.dual ψ) fun v hv => by
    simp only [hv.imp_iff, hv.biimp_iff, hv.neg_iff]; tauto

/-- Equivalents may be exchanged under a diamond. -/
theorem diamond_congr (h : KProves Ax (biimp φ ψ)) :
    KProves Ax (biimp (.diamond φ) (.diamond ψ)) :=
  have h₁ : KProves Ax (.imp φ ψ) :=
    h.of₁ fun v hv => by simp only [hv.imp_iff, hv.biimp_iff]; tauto
  have h₂ : KProves Ax (.imp ψ φ) :=
    h.of₁ fun v hv => by simp only [hv.imp_iff, hv.biimp_iff]; tauto
  h₁.diamond_mono.of₂ h₂.diamond_mono fun v hv => by
    simp only [hv.imp_iff, hv.biimp_iff]; tauto

/-- The box in terms of the diamond: `□φ ↔ ¬◇¬φ`. -/
theorem box_iff_neg_diamond_neg (φ : Formula Atom) :
    KProves Ax (biimp (.box φ) (neg (.diamond (neg φ)))) :=
  have h : KProves Ax (biimp φ φ.neg.neg) :=
    .taut fun v hv => by simp only [hv.biimp_iff, hv.neg_iff]; tauto
  h.box_congr.of₂ (.dual φ.neg) fun v hv => by
    simp only [hv.biimp_iff, hv.neg_iff]; tauto

/-- A box distributes over a conjunction: `□(φ ∧ ψ) ↔ □φ ∧ □ψ`. -/
theorem box_conj_iff (φ ψ : Formula Atom) :
    KProves Ax (biimp (.box (conj φ ψ)) (conj (.box φ) (.box ψ))) :=
  have h₁ : KProves Ax (.imp (.box (conj φ ψ)) (.box φ)) :=
    box_mono (.taut fun v hv => by simp only [hv.imp_iff, hv.conj_iff]; tauto)
  have h₂ : KProves Ax (.imp (.box (conj φ ψ)) (.box ψ)) :=
    box_mono (.taut fun v hv => by simp only [hv.imp_iff, hv.conj_iff]; tauto)
  have h₃ : KProves Ax (.imp (.box φ) (.imp (.box ψ) (.box (conj φ ψ)))) :=
    (box_mono (.taut fun v hv => by simp only [hv.imp_iff, hv.conj_iff]; tauto)).trans
      (.axiomK ψ (conj φ ψ))
  h₁.of₃ h₂ h₃ fun v hv => by simp only [hv.imp_iff, hv.biimp_iff, hv.conj_iff]; tauto

/-! ### Schemes that follow from other schemes

A scheme is given by the hypothesis that all its instances are theorems. -/

/-- The dual form of T: `φ → ◇φ`. -/
theorem imp_diamond (hT : ∀ φ, KProves Ax (axiomT φ)) (φ : Formula Atom) :
    KProves Ax (.imp φ (.diamond φ)) :=
  (hT φ.neg).of₂ (.dual φ) fun v hv => by
    simp only [hv.imp_iff, hv.biimp_iff, hv.neg_iff]; tauto

/-- The dual form of B: `◇□φ → φ`. -/
theorem diamond_box_imp (hB : ∀ φ, KProves Ax (axiomB φ)) (φ : Formula Atom) :
    KProves Ax (.imp (.diamond (.box φ)) φ) :=
  have h : KProves Ax (.imp (.diamond φ.neg) (neg (.box φ))) :=
    (box_iff_neg_diamond_neg φ).of₁ fun v hv => by
      simp only [hv.imp_iff, hv.biimp_iff, hv.neg_iff]; tauto
  (hB φ.neg).of₃ h.box_mono (.dual (.box φ)) fun v hv => by
    simp only [hv.imp_iff, hv.biimp_iff, hv.neg_iff]; tauto

/-- The dual form of 4: `◇◇φ → ◇φ`. -/
theorem diamond_diamond_imp (h4 : ∀ φ, KProves Ax (axiom4 φ)) (φ : Formula Atom) :
    KProves Ax (.imp (.diamond (.diamond φ)) (.diamond φ)) :=
  have h : KProves Ax (.imp (.box φ.neg) (neg (.diamond φ))) :=
    (dual φ).of₁ fun v hv => by simp only [hv.imp_iff, hv.biimp_iff, hv.neg_iff]; tauto
  ((h4 φ.neg).trans h.box_mono).of₂ (.of₂ (.dual φ) (.dual (.diamond φ)) fun v hv h₁ h₂ =>
      (hv.conj_iff _ _).mpr ⟨h₁, h₂⟩) fun v hv => by
    simp only [hv.imp_iff, hv.biimp_iff, hv.neg_iff, hv.conj_iff]; tauto

/-- The dual form of 5: `◇□φ → □φ`. -/
theorem diamond_box_imp_box (h5 : ∀ φ, KProves Ax (axiom5 φ)) (φ : Formula Atom) :
    KProves Ax (.imp (.diamond (.box φ)) (.box φ)) :=
  have h : KProves Ax (.imp (.diamond φ.neg) (neg (.box φ))) :=
    (box_iff_neg_diamond_neg φ).of₁ fun v hv => by
      simp only [hv.imp_iff, hv.biimp_iff, hv.neg_iff]; tauto
  ((h5 φ.neg).trans h.box_mono).of₂ (.of₂ (.dual (.box φ)) (box_iff_neg_diamond_neg φ)
      fun v hv h₁ h₂ => (hv.conj_iff _ _).mpr ⟨h₁, h₂⟩) fun v hv => by
    simp only [hv.imp_iff, hv.biimp_iff, hv.neg_iff, hv.conj_iff]; tauto

/-- T proves D. -/
theorem axiomD_of_axiomT (hT : ∀ φ, KProves Ax (axiomT φ)) (φ : Formula Atom) :
    KProves Ax (axiomD φ) :=
  (hT φ).trans (imp_diamond hT φ)

/-- T and 5 prove B. -/
theorem axiomB_of_axiomT_axiom5 (hT : ∀ φ, KProves Ax (axiomT φ))
    (h5 : ∀ φ, KProves Ax (axiom5 φ)) (φ : Formula Atom) : KProves Ax (axiomB φ) :=
  (imp_diamond hT φ).trans (h5 φ)

/-- B and 5 prove 4. -/
theorem axiom4_of_axiomB_axiom5 (hB : ∀ φ, KProves Ax (axiomB φ))
    (h5 : ∀ φ, KProves Ax (axiom5 φ)) (φ : Formula Atom) : KProves Ax (axiom4 φ) :=
  (hB (.box φ)).trans (diamond_box_imp_box h5 φ).box_mono

/-- B and 4 prove 5. So `KB5` can also be axiomatized by B and 4. -/
theorem axiom5_of_axiomB_axiom4 (hB : ∀ φ, KProves Ax (axiomB φ))
    (h4 : ∀ φ, KProves Ax (axiom4 φ)) (φ : Formula Atom) : KProves Ax (axiom5 φ) :=
  (hB (.diamond φ)).trans (diamond_diamond_imp h4 φ).box_mono

/-- D, B and 4 prove T. So `S5` can also be axiomatized by D, B and 4. -/
theorem axiomT_of_axiomD_axiomB_axiom4 (hD : ∀ φ, KProves Ax (axiomD φ))
    (hB : ∀ φ, KProves Ax (axiomB φ)) (h4 : ∀ φ, KProves Ax (axiom4 φ)) (φ : Formula Atom) :
    KProves Ax (axiomT φ) :=
  ((h4 φ).trans (hD (.box φ))).trans (diamond_box_imp hB φ)

end KProves

/-! ### The calculus of K with additional axioms -/

/-- The theorems of K with the additional axioms `Ax`, as a classical calculus. -/
def kCalculus (Ax : Set (Formula Atom)) : Calculus (Formula Atom) where
  bot := .falsum
  imp := .imp
  Thm := KProves Ax
  mp := .mp
  weaken _ _ := .taut fun v hv => by simp only [hv.imp_iff]; tauto
  distrib _ _ _ := .taut fun v hv => by simp only [hv.imp_iff]; tauto
  dne _ := .taut fun v hv => by simp only [hv.imp_iff, hv.falsum_iff]; tauto

namespace KProves

variable {Ax : Set (Formula Atom)} {Γ : Set (Formula Atom)} {φ : Formula Atom}

/-- If `φ` is derivable from `Γ`, then `□φ` is derivable from the boxes of the formulas in `Γ`. -/
theorem derives_box (h : (kCalculus Ax).Derives Γ φ) :
    (kCalculus Ax).Derives (Formula.box '' Γ) (.box φ) := by
  induction h with
  | hyp h => exact .hyp ⟨_, h, rfl⟩
  | thm h => exact .thm (KProves.nec h)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (KProves.axiomK _ _)) ih₁) ih₂

/-- `φ` is derivable from `Γ` if and only if `ψ₁ → … → ψₙ → φ` is a theorem for some
`ψ₁, …, ψₙ ∈ Γ`. -/
theorem derives_iff_list :
    (kCalculus Ax).Derives Γ φ ↔ ∃ L : List (Formula Atom), (∀ ψ ∈ L, ψ ∈ Γ) ∧
      KProves Ax (impList L φ) := by
  constructor
  · intro h
    induction h with
    | @hyp φ h =>
      exact ⟨[φ], by simpa using h, .taut fun v hv => (hv.imp_iff _ _).mpr id⟩
    | thm h => exact ⟨[], by simp, h⟩
    | mp _ _ ih₁ ih₂ =>
      obtain ⟨L₁, h₁, hL₁⟩ := ih₁
      obtain ⟨L₂, h₂, hL₂⟩ := ih₂
      refine ⟨L₁ ++ L₂, fun ψ hψ => (List.mem_append.mp hψ).elim (h₁ ψ) (h₂ ψ), ?_⟩
      refine hL₁.of₂ hL₂ fun v hv => ?_
      simp only [hv.impList_iff, List.mem_append]
      exact fun h h' hL => (hv.imp_iff _ _).mp (h fun ψ hψ => hL ψ (.inl hψ))
        (h' fun ψ hψ => hL ψ (.inr hψ))
  · rintro ⟨L, hL, h⟩
    induction L generalizing φ with
    | nil => exact .thm h
    | cons ψ L ih =>
      refine .mp (ih (φ := .imp ψ φ) (fun χ hχ => hL χ (List.mem_cons_of_mem _ hχ)) ?_)
        (.hyp (hL ψ List.mem_cons_self))
      refine KProves.of₁ h fun v hv => ?_
      simp only [hv.impList_iff, hv.imp_iff, List.forall_mem_cons]
      tauto

end KProves

/-! ### The fifteen systems -/

/-- All instances of the schemes in `A`. -/
def Scheme.instances (A : Set Scheme) : Set (Formula Atom) :=
  {χ | ∃ s ∈ A, ∃ φ, s.form φ = χ}

namespace System

variable {S S' : System} {Γ : Set (Formula Atom)} {φ : Formula Atom}

/-- The axioms of a system besides those of K: the instances of the schemes in its basis. -/
def axioms (S : System) : Set (Formula Atom) :=
  Scheme.instances {s | s ∈ S.basis}

/-- `S.Proves φ`: the formula `φ` is a theorem of the system `S`. The rules of `KProves` apply. -/
abbrev Proves (S : System) (φ : Formula Atom) : Prop := KProves S.axioms φ

/-- `S.Derives Γ φ`: the formula `φ` is derivable in `S` from the premises `Γ`. Necessitation
applies to theorems only, so `□p` is not derivable from `p`. -/
abbrev Derives (S : System) (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  (kCalculus S.axioms).Derives Γ φ

/-- Without premises, derivable formulas are theorems. -/
theorem derives_empty_iff : S.Derives ∅ φ ↔ S.Proves φ := Calculus.derives_empty_iff

/-- `φ` is derivable from `Γ` if and only if `ψ₁ → … → ψₙ → φ` is a theorem for some
`ψ₁, …, ψₙ ∈ Γ`. -/
theorem derives_iff_list : S.Derives Γ φ ↔
    ∃ L : List (Formula Atom), (∀ ψ ∈ L, ψ ∈ Γ) ∧ S.Proves (impList L φ) :=
  KProves.derives_iff_list

/-- The schemes in the basis are theorems. -/
theorem proves_of_mem_basis {s : Scheme} (h : s ∈ S.basis) (φ : Formula Atom) :
    S.Proves (s.form φ) :=
  .ax ⟨s, h, φ, rfl⟩

/-- All those of the schemes D, T, B, 4 and 5 that the system proves, the basis included. That these
are all is `System.proves_atom_iff`. -/
def schemes : System → List Scheme
  | .KT => [.D, .T]
  | .KTB => [.D, .T, .B]
  | .S4 => [.D, .T, .four]
  | .KB5 => [.B, .four, .five]
  | .S5 => [.D, .T, .B, .four, .five]
  | S => S.basis

/-- The schemes in `S.schemes` are theorems of `S`, also those that are not axioms. -/
theorem proves_of_mem_schemes {s : Scheme} (h : s ∈ S.schemes) (φ : Formula Atom) :
    S.Proves (s.form φ) := by
  have ax {S : System} {s : Scheme} (h : s ∈ S.basis) (φ : Formula Atom) : S.Proves (s.form φ) :=
    proves_of_mem_basis h φ
  by_cases hb : s ∈ S.basis
  · exact ax hb φ
  have hT (h : .T ∈ S.basis) (φ : Formula Atom) : S.Proves (axiomT φ) := ax (s := .T) h φ
  have hB (h : .B ∈ S.basis) (φ : Formula Atom) : S.Proves (axiomB φ) := ax (s := .B) h φ
  have h5 (h : .five ∈ S.basis) (φ : Formula Atom) : S.Proves (axiom5 φ) := ax (s := .five) h φ
  cases S <;> cases s <;>
    first
    | exact absurd h (by decide)
    | exact absurd (by decide) hb
    | exact KProves.axiomD_of_axiomT (hT (by decide)) φ
    | exact KProves.axiom4_of_axiomB_axiom5 (hB (by decide)) (h5 (by decide)) φ
    | exact KProves.axiomB_of_axiomT_axiom5 (hT (by decide)) (h5 (by decide)) φ
    | exact KProves.axiom4_of_axiomB_axiom5
        (KProves.axiomB_of_axiomT_axiom5 (hT (by decide)) (h5 (by decide))) (h5 (by decide)) φ

/-- If the axioms of `S` are theorems of `S'`, then so are all theorems of `S`. -/
theorem Proves.of_basis_subset (h : S.Proves φ) (hS : S.basis ⊆ S'.schemes) : S'.Proves φ :=
  h.mono fun _ ⟨_, hs, φ, hχ⟩ => hχ ▸ proves_of_mem_schemes (hS hs) φ

/-- The same for derivability from premises. -/
theorem Derives.of_basis_subset (h : S.Derives Γ φ) (hS : S.basis ⊆ S'.schemes) :
    S'.Derives Γ φ := by
  induction h with
  | hyp h => exact .hyp h
  | thm h => exact .thm (Proves.of_basis_subset h hS)
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- The instance of a scheme is changed by a substitution into another instance. -/
theorem _root_.ModalLogic.Scheme.subst_form {Atom' : Type w} (s : Scheme) (φ : Formula Atom)
    (σ : Atom → Formula Atom') : (s.form φ).subst σ = s.form (φ.subst σ) := by
  cases s <;> rfl

/-- The theorems of a system are closed under substitution. -/
theorem Proves.subst {Atom' : Type w} (h : S.Proves φ) (σ : Atom → Formula Atom') :
    S.Proves (φ.subst σ) :=
  KProves.subst h σ fun _ ⟨s, hs, φ, hχ⟩ =>
    hχ ▸ (s.subst_form φ σ).symm ▸ proves_of_mem_basis hs (φ.subst σ)

end System

end ModalLogic
