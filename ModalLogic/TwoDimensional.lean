/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Formula

/-!
# Two-dimensional validity

A two-dimensional content `F : World → World → Prop` is evaluated at a pair of worlds: the first
is designated as actual and the second is the world of evaluation. A policy `D` says which worlds
may be designated as actual.

Two notions of validity then come apart. A content may hold whenever the world of evaluation is
the designated one (`DiagonalValid`) and still fail to be necessary there (`NecessitatedValid`).
"`P` holds here if and only if it actually holds" is the standard example. This file determines
when the passage from the first to the second, a necessitation rule, is admissible.

## Main statements

* `independentRule_iff`: for contents that ignore the designated world, the rule is admissible
  if and only if the policy is closed under accessibility.
* `unrestrictedRule_iff`, `agreementRule_iff`: for all contents, and already for the contents
  `Agreement P`, it is admissible if and only if admitted worlds access at most themselves.
* `SuccessorClosed.necessitated_holds`: formulas of the ordinary modal language never mention the
  designated world, so for them closure under accessibility is enough.
-/

@[expose] public section

universe u v

namespace ModalLogic.TwoDimensional

variable {World : Type u}

/-- `F` holds at every admitted world when that world is also designated as actual. -/
def DiagonalValid (D : World → Prop) (F : World → World → Prop) : Prop :=
  ∀ a, D a → F a a

/-- `F` is necessary at every admitted world, with that world kept as the actual one. -/
def NecessitatedValid (K : Frame World) (D : World → Prop) (F : World → World → Prop) : Prop :=
  ∀ a, D a → ∀ v, K.access a v → F a v

/-- Every world accessible from an admitted world is admitted. -/
def SuccessorClosed (K : Frame World) (D : World → Prop) : Prop :=
  ∀ a, D a → ∀ v, K.access a v → D v

/-- An admitted world accesses no world other than itself. -/
def IdentitySuccessors (K : Frame World) (D : World → Prop) : Prop :=
  ∀ a, D a → ∀ v, K.access a v → v = a

/-- The content "`P` holds here if and only if it actually holds". -/
def Agreement (P : World → Prop) (a w : World) : Prop :=
  P w ↔ P a

/-- Necessitation is admissible for contents that do not depend on the designated world. -/
def IndependentRule (K : Frame World) (D : World → Prop) : Prop :=
  ∀ P : World → Prop, DiagonalValid D (fun _ => P) → NecessitatedValid K D fun _ => P

/-- Necessitation is admissible for all two-dimensional contents. -/
def UnrestrictedRule (K : Frame World) (D : World → Prop) : Prop :=
  ∀ F, DiagonalValid D F → NecessitatedValid K D F

/-- Necessitation is admissible for the contents `Agreement P`. -/
def AgreementRule (K : Frame World) (D : World → Prop) : Prop :=
  ∀ P, DiagonalValid D (Agreement P) → NecessitatedValid K D (Agreement P)

variable {K : Frame World} {D : World → Prop}

/-- `Agreement P` holds whenever the world of evaluation is the designated one. -/
theorem diagonalValid_agreement (P : World → Prop) : DiagonalValid D (Agreement P) :=
  fun _ _ => Iff.rfl

/-- For contents that ignore the designated world, necessitation is admissible if and only if the
policy is closed under accessibility. -/
theorem independentRule_iff : IndependentRule K D ↔ SuccessorClosed K D :=
  ⟨fun h => h D fun _ ha => ha, fun h _ hP a ha v hav => hP v (h a ha v hav)⟩

/-- For all contents, necessitation is admissible if and only if admitted worlds access at most
themselves. -/
theorem unrestrictedRule_iff : UnrestrictedRule K D ↔ IdentitySuccessors K D :=
  ⟨fun h => h (fun a w => w = a) fun _ _ => rfl,
    fun h _ hF a ha v hav => (h a ha v hav).symm ▸ hF a ha⟩

/-- The same holds already for the contents `Agreement P`. -/
theorem agreementRule_iff : AgreementRule K D ↔ IdentitySuccessors K D :=
  ⟨fun h a ha v hav => (h (fun w => w = a) (diagonalValid_agreement _) a ha v hav).mpr rfl,
    fun h P hP => unrestrictedRule_iff.mpr h (Agreement P) hP⟩

/-- Formulas of the ordinary modal language never mention the designated world, so necessitation
is admissible for them under every policy closed under accessibility. -/
theorem SuccessorClosed.necessitated_holds {Atom : Type v} (hD : SuccessorClosed K D)
    (V : Valuation World Atom) (φ : Formula Atom)
    (h : DiagonalValid D fun _ w => Holds K V w φ) :
    NecessitatedValid K D fun _ w => Holds K V w φ :=
  independentRule_iff.mpr hD _ h

end ModalLogic.TwoDimensional
