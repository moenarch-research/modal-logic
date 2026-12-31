/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Bounds.Defs
public import ModalLogic.Frame

/-!
# Counterfactual conditionals from selection functions

A selection function picks, for a world `w` and an antecedent `A`, the `A`-worlds that matter for
counterfactuals evaluated at `w`. The conditional "if `A` were the case, `Q` would be" holds at
`w` when every selected world is a `Q`-world.

Three selection functions are compared:

* `accessibleSelection`: all accessible antecedent worlds, which gives the strict conditional;
* `singleSelection`: at most one world, as in Stalnaker's semantics;
* `leastSelection`: the closest antecedent worlds under a ranking, as in Lewis's semantics with
  the limit assumption.

Antecedents and consequents are sets of worlds rather than formulas.

## Main statements

* `lewisWould_iff`: Lewis's clause, which makes no limit assumption, agrees with least selection
  whenever a closest antecedent world exists.
* `singleSelection_excluded_middle`: conditional excluded middle for single selections.
-/

@[expose] public section

namespace ModalLogic.Counterfactual

variable {World Rank : Type*}

/-- A selection function: the relevant worlds for each world of evaluation and antecedent. -/
abbrev Selector (World : Type*) := World → Set World → Set World

/-- `Would s w A Q`: every world selected for `A` at `w` is a `Q`-world. When nothing is selected
this holds for every `Q`; `HasSelection` excludes that case. -/
def Would (s : Selector World) (w : World) (A Q : Set World) : Prop :=
  s w A ⊆ Q

/-- Some world is selected for `A` at `w`. -/
def HasSelection (s : Selector World) (w : World) (A : Set World) : Prop :=
  (s w A).Nonempty

/-- Selected worlds satisfy the antecedent. -/
def Success (s : Selector World) : Prop :=
  ∀ w A, s w A ⊆ A

/-- A world that satisfies the antecedent is selected at itself. -/
def Centered (s : Selector World) : Prop :=
  ∀ w A, w ∈ A → w ∈ s w A

section Laws

variable {s : Selector World} {w : World} {A Q R : Set World}

/-- If selected worlds satisfy the antecedent, every antecedent implies itself. -/
theorem would_self (h : Success s) (w : World) (A : Set World) : Would s w A A :=
  h w A

/-- Modus ponens for the counterfactual, from centering. -/
theorem Would.mp (h : Would s w A Q) (hs : Centered s) (hA : w ∈ A) : w ∈ Q :=
  h (hs w A hA)

/-- A conjunction of consequents holds if and only if both hold. -/
theorem would_inter_iff : Would s w A (Q ∩ R) ↔ Would s w A Q ∧ Would s w A R :=
  Set.subset_inter_iff

/-- The consequent can be weakened. -/
theorem Would.mono (h : Would s w A Q) (hQR : Q ⊆ R) : Would s w A R :=
  h.trans hQR

/-- When some world is selected, opposite consequents exclude each other. -/
theorem Would.not_would_compl (h : Would s w A Q) (hA : HasSelection s w A) :
    ¬ Would s w A Qᶜ :=
  fun hn => let ⟨_, hv⟩ := hA; hn hv (h hv)

end Laws

/-! ### Selecting all accessible antecedent worlds -/

/-- All accessible antecedent worlds. -/
def accessibleSelection (F : Frame World) : Selector World :=
  fun w A => {v | F.access w v ∧ v ∈ A}

/-- Accessible antecedent worlds satisfy the antecedent. -/
theorem success_accessibleSelection (F : Frame World) : Success (accessibleSelection F) :=
  fun _ _ _ hv => hv.2

/-- On a reflexive frame, the selection of accessible worlds is centered. -/
theorem centered_accessibleSelection {F : Frame World} (h : F.Reflexive) :
    Centered (accessibleSelection F) :=
  fun w _ hw => ⟨h w, hw⟩

/-- With all accessible antecedent worlds selected, the counterfactual is the strict conditional.
-/
theorem would_accessibleSelection_iff {F : Frame World} {w : World} {A Q : Set World} :
    Would (accessibleSelection F) w A Q ↔ F.Box (fun v => v ∈ A → v ∈ Q) w :=
  ⟨fun h _ hwv hA => h ⟨hwv, hA⟩, fun h _ hv => h _ hv.1 hv.2⟩

/-! ### Selecting at most one world -/

/-- The selection of at most one world, given by a partial choice. -/
def singleSelection (choose : World → Set World → Option World) : Selector World :=
  fun w A => {v | choose w A = some v}

/-- When `v` is the chosen world, the counterfactual says that `v` satisfies the consequent. -/
theorem would_singleSelection_iff {choose : World → Set World → Option World} {w v : World}
    {A Q : Set World} (h : choose w A = some v) :
    Would (singleSelection choose) w A Q ↔ v ∈ Q :=
  ⟨fun hQ => hQ h, fun hQ _ hv => Option.some.inj (hv.symm.trans h) ▸ hQ⟩

/-- **Conditional excluded middle** holds when at most one world is selected. -/
theorem singleSelection_excluded_middle (choose : World → Set World → Option World) (w : World)
    (A Q : Set World) :
    Would (singleSelection choose) w A Q ∨ Would (singleSelection choose) w A Qᶜ := by
  cases h : choose w A with
  | none => exact .inl fun v hv => absurd (h.symm.trans hv) (by simp)
  | some v =>
    rw [would_singleSelection_iff h, would_singleSelection_iff h]
    exact Classical.em (v ∈ Q)

/-! ### Selecting the closest worlds -/

/-- The antecedent worlds of least rank at `w`. A smaller rank means a closer world, and the
selection is empty when no antecedent world has least rank. -/
def leastSelection [Preorder Rank] (rank : World → World → Rank) : Selector World :=
  fun w A => {v | v ∈ A ∧ IsLeast (rank w '' A) (rank w v)}

/-- The closest antecedent worlds satisfy the antecedent. -/
theorem success_leastSelection [Preorder Rank] (rank : World → World → Rank) :
    Success (leastSelection rank) :=
  fun _ _ _ hv => hv.1

/-- Lewis's truth clause: there is no antecedent world, or some antecedent world is strictly
closer than every antecedent world at which the consequent fails. No closest world need exist.

For a total ranking this is Lewis's clause as he states it. For a preorder that is not total,
"strictly closer" is stronger than "not at least as close", so this clause implies Lewis's but
not conversely. -/
def LewisWould [Preorder Rank] (rank : World → World → Rank) (w : World) (A Q : Set World) :
    Prop :=
  (∀ v, v ∉ A) ∨ ∃ v ∈ A, ∀ u ∈ A, u ∉ Q → rank w v < rank w u

/-- When a closest antecedent world exists, Lewis's clause and least selection agree. -/
theorem lewisWould_iff [Preorder Rank] {rank : World → World → Rank} {w : World}
    {A Q : Set World} (h : HasSelection (leastSelection rank) w A) :
    LewisWould rank w A Q ↔ Would (leastSelection rank) w A Q := by
  constructor
  · rintro (hA | ⟨u, hu, hlt⟩) v hv
    · exact absurd hv.1 (hA v)
    · by_contra hQ
      exact not_lt_of_ge (hv.2.2 ⟨u, hu, rfl⟩) (hlt v hv.1 hQ)
  · intro hQ
    obtain ⟨v, hv⟩ := h
    refine .inr ⟨v, hv.1, fun u hu hnQ => ?_⟩
    refine lt_of_le_not_ge (hv.2.2 ⟨u, hu, rfl⟩) fun huv => hnQ ?_
    exact hQ ⟨hu, ⟨u, hu, rfl⟩, fun _ hz => huv.trans (hv.2.2 hz)⟩

end ModalLogic.Counterfactual
