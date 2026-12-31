/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Zorn

/-!
# Classical calculi and maximal consistent sets

This file has the part of a completeness proof that is the same for all logics with a classical
implication and falsity. Nothing in it mentions a modal operator. A `Calculus` is a set of theorems
that is closed under modus ponens and contains the axioms of classical implicational logic.
`Calculus.Derives` is derivability from a set of premises with modus ponens as the only rule, so
that rules like necessitation apply to theorems only.

## Main definitions

* `ModalLogic.IsBoolean`, `ModalLogic.IsTautology`: truth-value assignments that respect falsity and
  implication, and what is true under all of them.
* `ModalLogic.Calculus`, `ModalLogic.Calculus.Derives`: a set of theorems, and derivability from
  premises.
* `ModalLogic.Calculus.IsMaximal`: maximal consistent sets.

## Main statements

* `ModalLogic.Calculus.Derives.deduction`: the deduction theorem.
* `ModalLogic.Calculus.exists_isMaximal`: Lindenbaum's lemma. A set of premises that does
  not derive `φ` is contained in a maximal consistent set without `φ`.
* `ModalLogic.Calculus.IsMaximal.imp_mem_iff`: a maximal consistent set treats implication as
  a truth-value assignment does.

## References

* P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*, 2001
-/

@[expose] public section

namespace ModalLogic

universe u v

/-! ### Tautologies -/

section Tautology

variable {S : Type u}

/-- An assignment of truth values that respects falsity and implication. -/
structure IsBoolean (bot : S) (imp : S → S → S) (v : S → Prop) : Prop where
  /-- Falsity is false. -/
  not_bot : ¬ v bot
  /-- An implication is true when truth passes from the antecedent to the consequent. -/
  imp_iff (A B : S) : v (imp A B) ↔ (v A → v B)

/-- `A` is true under every assignment of truth values that respects falsity and implication. If
sentences are built freely from falsity, implication and other sentences, these are the instances
of propositional tautologies. -/
def IsTautology (bot : S) (imp : S → S → S) (A : S) : Prop :=
  ∀ v, IsBoolean bot imp v → v A

/-- Tautologies are preserved by maps that respect falsity and implication. -/
theorem IsTautology.map {S' : Type v} {bot : S} {imp : S → S → S} {bot' : S'}
    {imp' : S' → S' → S'} {A : S} (h : IsTautology bot imp A) (f : S → S') (hbot : f bot = bot')
    (himp : ∀ A B, f (imp A B) = imp' (f A) (f B)) : IsTautology bot' imp' (f A) :=
  fun v hv => h (fun A => v (f A))
    ⟨hbot ▸ hv.not_bot, fun A B => by rw [himp]; exact hv.imp_iff _ _⟩

end Tautology

/-! ### Derivability from premises -/

/-- A set of theorems that contains classical implicational logic. -/
structure Calculus (F : Type u) where
  /-- Falsity. -/
  bot : F
  /-- Implication. -/
  imp : F → F → F
  /-- `Thm φ` says that `φ` is a theorem. -/
  Thm : F → Prop
  /-- Modus ponens. -/
  mp {φ ψ : F} : Thm (imp φ ψ) → Thm φ → Thm ψ
  /-- Weakening. -/
  weaken (φ ψ : F) : Thm (imp φ (imp ψ φ))
  /-- Distribution of implication over itself. -/
  distrib (φ ψ χ : F) : Thm (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  /-- Double negation elimination. -/
  dne (φ : F) : Thm (imp (imp (imp φ bot) bot) φ)

namespace Calculus

variable {F : Type u} (C : Calculus F)

/-- Derivability from premises: the closure of the premises and the theorems under modus ponens. -/
inductive Derives (Γ : Set F) : F → Prop
  /-- A premise. -/
  | hyp {φ : F} : φ ∈ Γ → Derives Γ φ
  /-- A theorem. -/
  | thm {φ : F} : C.Thm φ → Derives Γ φ
  /-- Modus ponens. -/
  | mp {φ ψ : F} : Derives Γ (C.imp φ ψ) → Derives Γ φ → Derives Γ ψ

variable {C} {Γ Δ T : Set F} {φ ψ : F}

/-- What is derivable from the empty set is a theorem. -/
theorem derives_empty_iff : C.Derives ∅ φ ↔ C.Thm φ := by
  refine ⟨fun h => ?_, .thm⟩
  induction h with
  | hyp h => exact h.elim
  | thm h => exact h
  | mp _ _ ih₁ ih₂ => exact C.mp ih₁ ih₂

/-- More premises derive more. -/
theorem Derives.mono (h : C.Derives Γ φ) (hΓ : Γ ⊆ Δ) : C.Derives Δ φ := by
  induction h with
  | hyp h => exact .hyp (hΓ h)
  | thm h => exact .thm h
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- The deduction theorem. -/
theorem Derives.deduction (h : C.Derives (insert φ Γ) ψ) : C.Derives Γ (C.imp φ ψ) := by
  induction h with
  | hyp h =>
    rcases h with rfl | h
    · exact .thm (C.mp (C.mp (C.distrib _ (C.imp C.bot _) _) (C.weaken _ _)) (C.weaken _ C.bot))
    · exact .mp (.thm (C.weaken _ _)) (.hyp h)
  | thm h => exact .thm (C.mp (C.weaken _ _) h)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (C.distrib _ _ _)) ih₁) ih₂

/-- A derivation uses only finitely many premises. -/
theorem Derives.exists_finite (h : C.Derives Γ φ) : ∃ Δ ⊆ Γ, Δ.Finite ∧ C.Derives Δ φ := by
  induction h with
  | @hyp φ h => exact ⟨{φ}, by simpa using h, Set.finite_singleton φ, .hyp rfl⟩
  | thm h => exact ⟨∅, Set.empty_subset Γ, Set.finite_empty, .thm h⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, hf₁, hd₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, hf₂, hd₂⟩ := ih₂
    exact ⟨Δ₁ ∪ Δ₂, Set.union_subset h₁ h₂, hf₁.union hf₂,
      (hd₁.mono Set.subset_union_left).mp (hd₂.mono Set.subset_union_right)⟩

/-! ### Maximal consistent sets -/

variable (C) in
/-- A maximal consistent set: it does not derive falsity, and it contains each formula or its
negation. -/
structure IsMaximal (T : Set F) : Prop where
  /-- The set is consistent. -/
  consistent : ¬ C.Derives T C.bot
  /-- The set decides every formula. -/
  complete (φ : F) : φ ∈ T ∨ C.imp φ C.bot ∈ T

/-- **Lindenbaum's lemma**: if `Γ` does not derive `φ`, then `Γ` is contained in a maximal
consistent set to which `φ` does not belong. -/
theorem exists_isMaximal (h : ¬ C.Derives Γ φ) : ∃ T, C.IsMaximal T ∧ Γ ⊆ T ∧ φ ∉ T := by
  have hc : ¬ C.Derives (insert (C.imp φ C.bot) Γ) C.bot := fun hd =>
    h (.mp (.thm (C.dne φ)) hd.deduction)
  obtain ⟨M, hΓ, hM⟩ := zorn_subset_nonempty {Δ | ¬ C.Derives Δ C.bot} (fun c hc hchain hne =>
    ⟨⋃₀ c, fun hd => by
      obtain ⟨Δ, hΔ, hf, hd⟩ := hd.exists_finite
      obtain ⟨S, hS, hΔS⟩ :=
        hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hf hΔ
      exact hc hS (hd.mono hΔS), fun S hS => Set.subset_sUnion_of_mem hS⟩) _ hc
  have hM' : ¬ C.Derives M C.bot := hM.prop
  have key {ψ : F} (hψ : ¬ C.Derives (insert ψ M) C.bot) : ψ ∈ M :=
    hM.le_of_ge hψ (Set.subset_insert ψ M) (Set.mem_insert ψ M)
  refine ⟨M, ⟨hM', fun ψ => ?_⟩, (Set.subset_insert _ _).trans hΓ, fun hφ =>
    hM' (.mp (.hyp (hΓ (Set.mem_insert _ _))) (.hyp hφ))⟩
  by_cases hψ : C.Derives (insert ψ M) C.bot
  · exact .inr (key fun hd => hM' (hd.deduction.mp hψ.deduction))
  · exact .inl (key hψ)

namespace IsMaximal

variable (hT : C.IsMaximal T)
include hT

/-- A maximal consistent set contains what it derives. -/
theorem mem_of_derives (h : C.Derives T φ) : φ ∈ T :=
  (hT.complete φ).resolve_right fun hn => hT.consistent (.mp (.hyp hn) h)

/-- A maximal consistent set contains all theorems. -/
theorem mem_of_thm (h : C.Thm φ) : φ ∈ T := hT.mem_of_derives (.thm h)

/-- A maximal consistent set does not contain falsity. -/
theorem bot_notMem : C.bot ∉ T := fun h => hT.consistent (.hyp h)

/-- An implication belongs to the set if the consequent does or the antecedent does not. -/
theorem imp_mem_iff : C.imp φ ψ ∈ T ↔ (φ ∈ T → ψ ∈ T) := by
  refine ⟨fun h hφ => hT.mem_of_derives (.mp (.hyp h) (.hyp hφ)), fun h => ?_⟩
  refine hT.mem_of_derives (Derives.deduction ?_)
  by_cases hφ : φ ∈ T
  · exact .hyp (.inr (h hφ))
  · have hn := (hT.complete φ).resolve_left hφ
    exact .mp (.thm (C.dne ψ)) (Derives.mp (.thm (C.weaken _ _))
      (.mp (.hyp (.inr hn)) (.hyp (.inl rfl))))

/-- A maximal consistent set contains the negation of exactly the formulas it lacks. -/
theorem neg_mem_iff : C.imp φ C.bot ∈ T ↔ φ ∉ T :=
  hT.imp_mem_iff.trans (forall_congr' fun _ => iff_false_intro hT.bot_notMem)

/-- Maximal consistent sets are not contained in one another. -/
theorem eq_of_subset {S : Set F} (hS : C.IsMaximal S) (h : T ⊆ S) : T = S :=
  h.antisymm fun _ hφ => by_contra fun hn => hS.neg_mem_iff.mp (h (hT.neg_mem_iff.mpr hn)) hφ

end IsMaximal

/-- A formula is a theorem if it belongs to every maximal consistent set. -/
theorem thm_iff_forall_mem : C.Thm φ ↔ ∀ T, C.IsMaximal T → φ ∈ T := by
  refine ⟨fun h T hT => hT.mem_of_thm h, fun h => ?_⟩
  by_contra hc
  obtain ⟨T, hT, -, hφ⟩ := exists_isMaximal (mt derives_empty_iff.mp hc)
  exact hφ (h T hT)

end Calculus

end ModalLogic
