/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Relation
public import ModalLogic.Completeness
public import ModalLogic.Decide

/-!
# Finite models and decidability

If a formula `φ` fails in some model on a frame of a system, it fails in one with at most `2ᵏ + 1`
worlds, where `k` is the number of occurrences of subformulas in `φ`. So each of the fifteen systems
is complete for finite frames, and it can be decided whether a formula is a theorem.

Most of the systems need a filtration: worlds at which the same subformulas of `φ` are true are
identified. For the systems without 4 and 5 the smallest filtration is taken, and for `K4`, `KD4`,
`S4`, `KB5` and `S5` its transitive closure. These need not be Euclidean for `K5`, `KD5`, `K45` and
`KD45`. There the frame has a simple shape, seen from one world `w`: the worlds that can be reached
from `w` in one or two steps all see each other. So a finite model consists of a copy of `w` and of
the classes of these worlds. The copy of `w` is kept apart from its class, also if `w` sees itself,
and this is the additional world in the bound. Nagle (1981) proves the finite model property for all
normal logics that contain K and 5.

The decision procedure searches all frames up to the bound. It can find small countermodels, but the
bound is far too large to confirm a theorem in practice.

## Main definitions

* `ModalLogic.Formula.subformulas`, `ModalLogic.Formula.atoms`: subformulas and atoms, as lists.
* `ModalLogic.Frame.filtration`, `ModalLogic.Frame.transClosure`: the smallest filtration and the
  transitive closure.
* `ModalLogic.System.decidableProves`: the decision procedure.

## Main statements

* `ModalLogic.holds_filtration_iff`: the filtration lemma.
* `ModalLogic.System.proves_iff_valid_fin`: the finite model property of the fifteen systems, with a
  bound.
* `ModalLogic.System.proves_iff_valid_type`: completeness for frames in any universe.

## References

* P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*, 2001
* B. F. Chellas, *Modal Logic: An Introduction*, 1980
* M. C. Nagle, *The decidability of normal K5 logics*, Journal of Symbolic Logic 46 (2), 1981,
  319–328
-/

@[expose] public section

universe u u' v

namespace ModalLogic

variable {World : Type u} {World' : Type u'} {Atom : Type v}

/-! ### Subformulas and atoms -/

namespace Formula

/-- The subformulas of a formula, itself included, with one entry for each occurrence. -/
def subformulas : Formula Atom → List (Formula Atom)
  | .atom a => [.atom a]
  | .falsum => [.falsum]
  | .imp φ ψ => .imp φ ψ :: (subformulas φ ++ subformulas ψ)
  | .box φ => .box φ :: subformulas φ
  | .diamond φ => .diamond φ :: subformulas φ

/-- The atoms of a formula, with one entry for each occurrence. -/
def atoms : Formula Atom → List Atom
  | .atom a => [a]
  | .falsum => []
  | .imp φ ψ => atoms φ ++ atoms ψ
  | .box φ => atoms φ
  | .diamond φ => atoms φ

/-- A formula is one of its subformulas. -/
theorem mem_subformulas_self (φ : Formula Atom) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

/-- Subformulas of subformulas are subformulas. -/
theorem subformulas_subset {φ ψ : Formula Atom} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | atom _ | falsum => simp_all [subformulas]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rcases List.mem_cons.mp h with rfl | h
    · exact fun _ => id
    · refine fun χ hχ => List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
      exact (List.mem_append.mp h).imp (fun h => ih₁ h hχ) fun h => ih₂ h hχ
  | box φ ih | diamond φ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact fun _ => id
    · exact fun χ hχ => List.mem_cons_of_mem _ (ih h hχ)

end Formula

/-- The truth of a formula depends only on the values of its atoms. -/
theorem holds_congr {F : Frame World} {V V' : Valuation World Atom} {φ : Formula Atom}
    (h : ∀ w, ∀ a ∈ φ.atoms, V w a ↔ V' w a) (w : World) :
    Holds F V w φ ↔ Holds F V' w φ := by
  induction φ generalizing w with
  | atom a => exact h w a (List.mem_singleton.mpr rfl)
  | falsum => exact Iff.rfl
  | imp φ ψ ih₁ ih₂ =>
    exact imp_congr (ih₁ (fun w a ha => h w a (List.mem_append.mpr (.inl ha))) w)
      (ih₂ (fun w a ha => h w a (List.mem_append.mpr (.inr ha))) w)
  | box φ ih => exact forall₂_congr fun v _ => ih h v
  | diamond φ ih => exact exists_congr fun v => and_congr_right fun _ => ih h v

/-! ### Filtrations -/

/-- The smallest filtration of a frame along a map: `a` accesses `b` if some world over `a` accesses
some world over `b`. -/
def Frame.filtration (F : Frame World) (f : World → World') : Frame World' where
  access := Relation.Map F.access f f

/-- The frame whose accessibility is the transitive closure of that of `F`. -/
def Frame.transClosure (F : Frame World) : Frame World where
  access := Relation.TransGen F.access

/-- **Filtration lemma.** Let `f` map the worlds of a model onto those of another one, and let `L`
be a list of formulas that is closed under subformulas. Suppose that steps are mapped to steps, and
that steps between images preserve the boxes and reflect the diamonds in `L`. Then `f` preserves the
truth of all formulas in `L`. -/
theorem holds_filtration_iff {F : Frame World} {V : Valuation World Atom} {G : Frame World'}
    {V' : Valuation World' Atom} {f : World → World'} (hf : Function.Surjective f)
    {L : List (Formula Atom)} (hL : ∀ φ ∈ L, φ.subformulas ⊆ L)
    (hatom : ∀ w a, .atom a ∈ L → (V' (f w) a ↔ V w a))
    (hmap : ∀ w v, F.access w v → G.access (f w) (f v))
    (hbox : ∀ w v φ, G.access (f w) (f v) → .box φ ∈ L → Holds F V w (.box φ) → Holds F V v φ)
    (hdia : ∀ w v φ, G.access (f w) (f v) → .diamond φ ∈ L → Holds F V v φ →
      Holds F V w (.diamond φ))
    {φ : Formula Atom} (hφ : φ ∈ L) (w : World) : Holds G V' (f w) φ ↔ Holds F V w φ := by
  induction φ generalizing w with
  | atom a => exact hatom w a hφ
  | falsum => exact Iff.rfl
  | imp φ ψ ih₁ ih₂ =>
    have hs := hL _ hφ
    refine imp_congr (ih₁ (hs ?_) w) (ih₂ (hs ?_) w)
    · simp [Formula.subformulas, φ.mem_subformulas_self]
    · simp [Formula.subformulas, ψ.mem_subformulas_self]
  | box φ ih =>
    have hs : φ ∈ L := hL _ hφ (by simp [Formula.subformulas, φ.mem_subformulas_self])
    refine ⟨fun h v hwv => (ih hs v).mp (h _ (hmap w v hwv)), fun h v hwv => ?_⟩
    obtain ⟨v, rfl⟩ := hf v
    exact (ih hs v).mpr (hbox w v φ hwv hφ h)
  | diamond φ ih =>
    have hs : φ ∈ L := hL _ hφ (by simp [Formula.subformulas, φ.mem_subformulas_self])
    refine ⟨fun ⟨v, hwv, h⟩ => ?_, fun ⟨v, hwv, h⟩ => ⟨f v, hmap w v hwv, (ih hs v).mpr h⟩⟩
    obtain ⟨v, rfl⟩ := hf v
    exact hdia w v φ hwv hφ ((ih hs v).mp h)

section Conditions

variable {F : Frame World} {f : World → World'} {s : Scheme}

/-- The smallest filtration along a surjective map preserves seriality, reflexivity and symmetry. -/
theorem Scheme.Condition.filtration (h : s.Condition F) (hf : Function.Surjective f)
    (h4 : s ≠ .four) (h5 : s ≠ .five) : s.Condition (F.filtration f) := by
  cases s with
  | D =>
    intro a
    obtain ⟨w, rfl⟩ := hf a
    obtain ⟨v, hwv⟩ := h w
    exact ⟨f v, w, v, hwv, rfl, rfl⟩
  | T =>
    intro a
    obtain ⟨w, rfl⟩ := hf a
    exact ⟨w, w, h w, rfl, rfl⟩
  | B =>
    rintro _ _ ⟨w, v, hwv, rfl, rfl⟩
    exact ⟨v, w, h w v hwv, rfl, rfl⟩
  | four => exact absurd rfl h4
  | five => exact absurd rfl h5

/-- The transitive closure is transitive, and it preserves seriality, reflexivity and symmetry. -/
theorem Scheme.Condition.transClosure (h : s ≠ .four → s.Condition F) (h5 : s ≠ .five) :
    s.Condition F.transClosure := by
  cases s with
  | D =>
    intro w
    obtain ⟨v, hwv⟩ := h (by decide) w
    exact ⟨v, .single hwv⟩
  | T => exact fun w => .single (h (by decide) w)
  | B =>
    intro w v hwv
    induction hwv with
    | single hwv => exact .single (h (by decide) _ _ hwv)
    | tail _ hvu ih => exact .head (h (by decide) _ _ hvu) ih
  | four => exact fun _ _ _ => .trans
  | five => exact absurd rfl h5

end Conditions

/-! ### Small countermodels -/

section Countermodel

variable {F : Frame World} {V : Valuation World Atom}

open Classical in
/-- Which formulas of a list are true at a world. -/
noncomputable def profile (F : Frame World) (V : Valuation World Atom) (L : List (Formula Atom))
    (w : World) : Fin L.length → Bool :=
  fun i => decide (Holds F V w L[i])

/-- Worlds with the same profile agree on the formulas of the list. -/
theorem holds_iff_of_profile_eq {L : List (Formula Atom)} {w v : World}
    (h : profile F V L w = profile F V L v) {φ : Formula Atom} (hφ : φ ∈ L) :
    Holds F V w φ ↔ Holds F V v φ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hφ
  simpa [profile] using congrFun h ⟨i, hi⟩

/-- `S.Refutes n φ`: the formula `φ` fails at some world of a model on a frame of `S` with `n`
worlds. -/
def System.Refutes (S : System) (n : ℕ) (φ : Formula Atom) : Prop :=
  ∃ F : Frame (Fin n), S.Satisfies F ∧ ∃ V w, ¬ Holds F V w φ

/-- The frame conditions of a system pass to the frame that a surjective map induces. -/
theorem System.Satisfies.comap {S : System} (h : S.Satisfies F) {f : World' → World}
    (hf : Function.Surjective f) : S.Satisfies (F.comap f) :=
  satisfies_iff.mpr fun s hs => (satisfies_iff.mp h s hs).comap hf

/-- A countermodel with finitely many worlds can be numbered. -/
theorem System.refutes_card [Fintype World] {S : System} (hF : S.Satisfies F) {w : World}
    {φ : Formula Atom} (h : ¬ Holds F V w φ) : S.Refutes (Fintype.card World) φ := by
  let e := (Fintype.equivFin World).symm
  refine ⟨F.comap e, hF.comap e.surjective, fun v => V (e v), e.symm w, fun hw => h ?_⟩
  simpa using (holds_comap F V e.surjective (e.symm w) φ).mp hw

/-- A countermodel that arises by identifying worlds with the same profile has at most `2ᵏ` worlds.
-/
theorem System.exists_refutes_of_filtration {S : System} {φ : Formula Atom} {w : World}
    (h : ¬ Holds F V w φ) (G : Frame (Set.range (profile F V φ.subformulas)))
    (hG : S.Satisfies G)
    (hmap : ∀ w v, F.access w v →
      G.access (Set.rangeFactorization _ w) (Set.rangeFactorization _ v))
    (hback : ∀ w v ψ, G.access (Set.rangeFactorization _ w) (Set.rangeFactorization _ v) →
      (.box ψ ∈ φ.subformulas → Holds F V w (.box ψ) → Holds F V v ψ) ∧
      (.diamond ψ ∈ φ.subformulas → Holds F V v ψ → Holds F V w (.diamond ψ))) :
    ∃ n ≤ 2 ^ φ.subformulas.length + 1, S.Refutes n φ := by
  classical
  let f := Set.rangeFactorization (profile F V φ.subformulas)
  have hf : Function.Surjective f := Set.rangeFactorization_surjective
  let V' : Valuation (Set.range (profile F V φ.subformulas)) Atom :=
    fun a b => ∃ v, f v = a ∧ V v b
  have hw : ¬ Holds G V' (f w) φ := by
    refine mt (holds_filtration_iff (V := V) hf (fun ψ hψ => Formula.subformulas_subset hψ)
      (fun w a ha => ⟨?_, fun h => ⟨w, rfl, h⟩⟩) hmap (fun w v ψ hwv => (hback w v ψ hwv).1)
      (fun w v ψ hwv => (hback w v ψ hwv).2) φ.mem_subformulas_self w).mp h
    rintro ⟨v, hv, hva⟩
    exact (holds_iff_of_profile_eq (Subtype.ext_iff.mp hv) ha).mp hva
  refine ⟨_, ?_, refutes_card hG hw⟩
  calc _ ≤ Fintype.card (Fin φ.subformulas.length → Bool) := Fintype.card_subtype_le _
    _ = 2 ^ φ.subformulas.length := by simp
    _ ≤ _ := Nat.le_succ _

/-- In a Euclidean frame, the worlds that can be reached from `w` in one or two steps see exactly
each other. -/
theorem Frame.Euclidean.access_iff (hF : F.Euclidean) {w v : World}
    (hv : F.access w v ∨ ∃ u, F.access w u ∧ F.access u v) (x : World) :
    F.access v x ↔ F.access w x ∨ ∃ u, F.access w u ∧ F.access u x := by
  rcases hv with hv | ⟨u, hu, huv⟩
  · refine ⟨fun h => .inr ⟨v, hv, h⟩, ?_⟩
    rintro (hx | ⟨y, hy, hyx⟩)
    · exact hF w v x hv hx
    · exact hF y v x (hF w y v hy hv) hyx
  · have huu := hF w u u hu hu
    refine ⟨fun h => .inr ⟨u, hu, hF v u x (hF u v u huv huu) h⟩, ?_⟩
    rintro (hx | ⟨y, hy, hyx⟩)
    · exact hF u v x huv (hF w u x hu hx)
    · exact hF u v x huv (hF y u x (hF w y u hy hu) hyx)

/-- The countermodel for the systems with the axiom 5 but without B and T: one world `none`, and
classes of worlds that all see each other. -/
theorem System.exists_refutes_of_euclidean {S : System} {φ : Formula Atom} {w : World}
    (h : ¬ Holds F V w φ) (hF : S.Satisfies F) (hE : F.Euclidean)
    (hT : .T ∉ S.basis) (hB : .B ∉ S.basis) :
    ∃ n ≤ 2 ^ φ.subformulas.length + 1, S.Refutes n φ := by
  classical
  let L := φ.subformulas
  let C : Set World := {v | F.access w v ∨ ∃ u, F.access w u ∧ F.access u v}
  have hC {v : World} (hv : v ∈ C) (x : World) : F.access v x ↔ x ∈ C := hE.access_iff hv x
  let f : C → profile F V L '' C := fun v => ⟨profile F V L v, v, v.2, rfl⟩
  have hf (a : profile F V L '' C) : ∃ v : C, f v = a := by
    obtain ⟨_, v, hv, rfl⟩ := a
    exact ⟨⟨v, hv⟩, rfl⟩
  let G : Frame (Option (profile F V L '' C)) := ⟨fun
    | _, none => False
    | none, some b => ∃ v : C, F.access w v ∧ f v = b
    | some _, some _ => True⟩
  let V' : Valuation (Option (profile F V L '' C)) Atom := fun
    | none, b => V w b
    | some a, b => ∃ v : C, f v = a ∧ V v b
  have key (ψ : Formula Atom) (hψ : ψ ∈ L) :
      (∀ v : C, Holds G V' (some (f v)) ψ ↔ Holds F V v ψ) ∧
        (Holds G V' none ψ ↔ Holds F V w ψ) := by
    induction ψ with
    | atom a =>
      refine ⟨fun v => ⟨?_, fun h => ⟨v, rfl, h⟩⟩, Iff.rfl⟩
      rintro ⟨u, hu, ha⟩
      exact (holds_iff_of_profile_eq (Subtype.ext_iff.mp hu) hψ).mp ha
    | falsum => exact ⟨fun _ => Iff.rfl, Iff.rfl⟩
    | imp φ₁ φ₂ ih₁ ih₂ =>
      have hs := Formula.subformulas_subset hψ
      have h₁ := ih₁ (hs (by simp [Formula.subformulas, φ₁.mem_subformulas_self]))
      have h₂ := ih₂ (hs (by simp [Formula.subformulas, φ₂.mem_subformulas_self]))
      exact ⟨fun v => imp_congr (h₁.1 v) (h₂.1 v), imp_congr h₁.2 h₂.2⟩
    | box ψ ih =>
      have ih := (ih (Formula.subformulas_subset hψ
        (by simp [Formula.subformulas, ψ.mem_subformulas_self]))).1
      refine ⟨fun v => ⟨fun h x hvx => ?_, fun h => ?_⟩, fun h x hwx => ?_, fun h => ?_⟩
      · exact (ih ⟨x, (hC v.2 x).mp hvx⟩).mp (h (some _) trivial)
      · rintro (_ | b) hb
        · exact hb.elim
        · obtain ⟨x, rfl⟩ := hf b
          exact (ih x).mpr (h x ((hC v.2 x).mpr x.2))
      · exact (ih ⟨x, .inl hwx⟩).mp (h (some _) ⟨_, hwx, rfl⟩)
      · rintro (_ | b) hb
        · exact hb.elim
        · obtain ⟨x, hx, rfl⟩ := hb
          exact (ih x).mpr (h x hx)
    | diamond ψ ih =>
      have ih := (ih (Formula.subformulas_subset hψ
        (by simp [Formula.subformulas, ψ.mem_subformulas_self]))).1
      refine ⟨fun v => ⟨?_, fun ⟨x, hvx, h⟩ => ?_⟩, ?_, fun ⟨x, hwx, h⟩ => ?_⟩
      · rintro ⟨_ | b, hb, h⟩
        · exact hb.elim
        · obtain ⟨x, rfl⟩ := hf b
          exact ⟨x, (hC v.2 x).mpr x.2, (ih x).mp h⟩
      · exact ⟨some _, trivial, (ih ⟨x, (hC v.2 x).mp hvx⟩).mpr h⟩
      · rintro ⟨_ | b, hb, h⟩
        · exact hb.elim
        · obtain ⟨x, hx, rfl⟩ := hb
          exact ⟨x, hx, (ih x).mp h⟩
      · exact ⟨some _, ⟨⟨x, .inl hwx⟩, hwx, rfl⟩, (ih ⟨x, .inl hwx⟩).mpr h⟩
  have hG : S.Satisfies G := by
    rw [System.satisfies_iff] at hF ⊢
    intro s hs
    have hFs := hF s hs
    cases s with
    | T => exact absurd hs hT
    | B => exact absurd hs hB
    | D =>
      rintro (_ | a)
      · obtain ⟨v, hv⟩ := hFs w
        exact ⟨some _, ⟨v, .inl hv⟩, hv, rfl⟩
      · exact ⟨some a, trivial⟩
    | four =>
      rintro (_ | a) (_ | b) (_ | c) hab hbc <;> try trivial
      obtain ⟨x, rfl⟩ := hf c
      refine ⟨x, ?_, rfl⟩
      rcases x.2 with hx | ⟨u, hu, hux⟩
      · exact hx
      · exact hFs w u x hu hux
    | five =>
      rintro (_ | a) (_ | b) (_ | c) hab hac <;> trivial
  refine ⟨_, ?_, refutes_card hG (mt (key φ φ.mem_subformulas_self).2.mp h)⟩
  rw [Fintype.card_option]
  refine Nat.succ_le_succ ?_
  calc _ ≤ Fintype.card (Fin L.length → Bool) := Fintype.card_subtype_le _
    _ = 2 ^ L.length := by simp

/-- **Finite model property.** If `φ` fails in a model on a frame of `S`, then it fails in one with
at most `2ᵏ + 1` worlds, where `k` is the number of occurrences of subformulas in `φ`. -/
theorem System.exists_refutes {S : System} {φ : Formula Atom} {w : World} (hF : S.Satisfies F)
    (h : ¬ Holds F V w φ) : ∃ n ≤ 2 ^ φ.subformulas.length + 1, S.Refutes n φ := by
  let f := Set.rangeFactorization (profile F V φ.subformulas)
  have hf : Function.Surjective f := Set.rangeFactorization_surjective
  have same {w v : World} (hwv : f w = f v) {ψ : Formula Atom} (hψ : ψ ∈ φ.subformulas) :
      Holds F V w ψ ↔ Holds F V v ψ := holds_iff_of_profile_eq (Subtype.ext_iff.mp hwv) hψ
  have sub {ψ : Formula Atom} (hψ : .box ψ ∈ φ.subformulas ∨ .diamond ψ ∈ φ.subformulas) :
      ψ ∈ φ.subformulas := by
    rcases hψ with hψ | hψ <;>
      exact Formula.subformulas_subset hψ (by simp [Formula.subformulas, ψ.mem_subformulas_self])
  have hF' := System.satisfies_iff.mp hF
  -- Without 4 and 5: the smallest filtration.
  have plain (h4 : .four ∉ S.basis) (h5 : .five ∉ S.basis) :
      ∃ n ≤ 2 ^ φ.subformulas.length + 1, S.Refutes n φ := by
    refine exists_refutes_of_filtration h (F.filtration f) (System.satisfies_iff.mpr fun s hs =>
      (hF' s hs).filtration hf (fun e => h4 (e ▸ hs)) fun e => h5 (e ▸ hs))
      (fun w v hwv => ⟨w, v, hwv, rfl, rfl⟩) ?_
    rintro w v ψ ⟨w', v', hwv, hw, hv⟩
    exact ⟨fun hψ h => (same hv (sub (.inl hψ))).mp ((same hw hψ).mpr h v' hwv),
      fun hψ h => (same hw hψ).mp ⟨v', hwv, (same hv (sub (.inr hψ))).mpr h⟩⟩
  -- With transitivity: its transitive closure.
  have trans (ht : F.Transitive) (hS : S.Satisfies (F.filtration f).transClosure) :
      ∃ n ≤ 2 ^ φ.subformulas.length + 1, S.Refutes n φ := by
    refine exists_refutes_of_filtration h _ hS (fun w v hwv => .single ⟨w, v, hwv, rfl, rfl⟩) ?_
    intro w v ψ hwv
    change Relation.TransGen _ (f w) (f v) at hwv
    constructor
    · intro hψ hw
      have key : ∀ b, Relation.TransGen (F.filtration f).access (f w) b →
          ∀ v, f v = b → Holds F V v (.box ψ) ∧ Holds F V v ψ := by
        intro b hb
        have step {x y : World} (hx : Holds F V x (.box ψ)) (hxy : F.access x y) {v : World}
            (hv : f y = f v) : Holds F V v (.box ψ) ∧ Holds F V v ψ :=
          ⟨(same hv hψ).mp (ht.valid_axiom4 ψ V x hx y hxy),
            (same hv (sub (.inl hψ))).mp (hx y hxy)⟩
        induction hb with
        | single hb =>
          obtain ⟨x, y, hxy, hx, rfl⟩ := hb
          exact fun v hv => step ((same hx hψ).mpr hw) hxy hv.symm
        | tail _ hbc ih =>
          obtain ⟨x, y, hxy, hx, rfl⟩ := hbc
          exact fun v hv => step (ih x hx).1 hxy hv.symm
      exact (key _ hwv v rfl).2
    · intro hψ hv
      have key : ∀ a, Relation.TransGen (F.filtration f).access a (f v) →
          ∀ w, f w = a → Holds F V w (.diamond ψ) := by
        intro a ha
        induction ha using Relation.TransGen.head_induction_on with
        | single ha =>
          obtain ⟨x, y, hxy, rfl, hy⟩ := ha
          exact fun w hw => (same hw hψ).mpr ⟨y, hxy, (same hy (sub (.inr hψ))).mpr hv⟩
        | head hab _ ih =>
          obtain ⟨x, y, hxy, rfl, hy⟩ := hab
          intro w hw
          obtain ⟨z, hyz, hz⟩ := ih y hy
          exact (same hw hψ).mpr ⟨z, ht x y z hxy hyz, hz⟩
      exact key _ hwv w rfl
  have closure {s : Scheme} (hs : s ≠ .four → s.Condition F) (h5 : s ≠ .five) :
      s.Condition (F.filtration f).transClosure :=
    .transClosure (fun h4 => (hs h4).filtration hf h4 h5) h5
  cases S with
  | K | KB | KD | KDB | KT | KTB => exact plain (by decide) (by decide)
  | K4 | KD4 | S4 =>
    exact trans (hF' .four (by decide)) (System.satisfies_iff.mpr fun s hs =>
      closure (fun _ => hF' s hs) (by rintro rfl; exact absurd hs (by decide)))
  | K5 | KD5 | K45 | KD45 =>
    exact exists_refutes_of_euclidean h hF (hF' .five (by decide)) (by decide) (by decide)
  | KB5 =>
    have hB := closure (s := .B) (fun _ => hF.1) (by decide)
    have h4 := closure (s := .four) (absurd rfl) (by decide)
    exact trans (hF.1.transitive_of_euclidean hF.2)
      ⟨hB, Frame.Symmetric.euclidean_of_transitive hB h4⟩
  | S5 =>
    have hT := closure (s := .T) (fun _ => hF.1) (by decide)
    have hB := closure (s := .B) (fun _ => hF.ktb_of_s5.2) (by decide)
    have h4 := closure (s := .four) (absurd rfl) (by decide)
    exact trans hF.s4_of_s5.2 ⟨hT, Frame.Symmetric.euclidean_of_transitive hB h4⟩

end Countermodel

/-! ### Completeness for finite frames -/

namespace System

variable {S : System} {φ : Formula Atom}

/-- **Completeness for finite frames, with a bound.** A formula is a theorem of `S` if and only if
it is valid on all frames of `S` with at most `2ᵏ + 1` worlds, where `k` is the number of
occurrences of subformulas in it. -/
theorem proves_iff_valid_fin : S.Proves φ ↔ ∀ n ≤ 2 ^ φ.subformulas.length + 1,
    ∀ F : Frame (Fin n), S.Satisfies F → Valid F φ := by
  refine ⟨fun h n _ F hF => h.sound hF, fun h => proves_iff_valid.{0}.mpr ?_⟩
  intro World F hF V w
  by_contra hw
  obtain ⟨n, hn, G, hG, V', w', hw'⟩ := exists_refutes hF hw
  exact hw' (h n hn G hG V' w')

/-- **Completeness for frames in any universe.** The universe of the worlds need not be related to
that of the atoms. -/
theorem proves_iff_valid_type : S.Proves φ ↔
    ∀ (World : Type u) (F : Frame World), S.Satisfies F → Valid F φ := by
  refine ⟨fun h World F hF => h.sound hF, fun h => proves_iff_valid_fin.mpr fun n _ F hF V w => ?_⟩
  have hs : Function.Surjective (ULift.down.{u} (α := Fin n)) := fun w => ⟨⟨w⟩, rfl⟩
  exact (holds_comap F V hs ⟨w⟩ φ).mp (h _ _ (hF.comap hs) _ _)

/-- Theoremhood in terms of frames and valuations with values in `Bool`, of which there are finitely
many for each number of worlds. -/
theorem proves_iff_forall_bool :
    S.Proves φ ↔ ∀ n < 2 ^ φ.subformulas.length + 2, ∀ r : Fin n → Fin n → Bool,
      S.Satisfies (.ofBool r) → ∀ (V : Fin n → {a // a ∈ φ.atoms} → Bool) (w : Fin n),
        Holds (.ofBool r) (fun v a => ∃ h, V v ⟨a, h⟩ = true) w φ := by
  classical
  refine proves_iff_valid_fin.trans ⟨fun h n hn r hr V w =>
    h n (Nat.lt_succ_iff.mp hn) _ hr _ w, fun h n hn F hF V w => ?_⟩
  have hr : F = .ofBool fun w v => decide (F.access w v) := by
    ext
    simp [Frame.ofBool]
  rw [hr] at hF ⊢
  refine (holds_congr (fun v a ha => ?_) w).mp
    (h n (Nat.lt_succ_iff.mpr hn) _ hF (fun v a => decide (V v a)) w)
  simp [ha]

/-- **Decidability of the fifteen systems.** The procedure goes through all frames up to the bound
of `System.proves_iff_valid_fin`, beginning with the small ones. It finds small countermodels. It
does not finish in reasonable time for a formula that is a theorem. -/
instance decidableProves [DecidableEq Atom] (S : System) (φ : Formula Atom) :
    Decidable (S.Proves φ) :=
  have (n : ℕ) (r : Fin n → Fin n → Bool) (V : Fin n → {a // a ∈ φ.atoms} → Bool)
      (w : Fin n) : Decidable (Holds (.ofBool r) (fun v a => ∃ h, V v ⟨a, h⟩ = true) w φ) :=
    have (v : Fin n) (a : Atom) : Decidable (∃ h, V v ⟨a, h⟩ = true) := inferInstance
    decidableHolds _ _ w φ
  have (n : ℕ) (r : Fin n → Fin n → Bool) : Decidable (∀ (V : Fin n → {a // a ∈ φ.atoms} → Bool)
      (w : Fin n), Holds (.ofBool r) (fun v a => ∃ h, V v ⟨a, h⟩ = true) w φ) := inferInstance
  decidable_of_iff _ proves_iff_forall_bool.symm

end System

end ModalLogic
