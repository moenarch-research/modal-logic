/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ModalLogic

/-!
The definitions of the semantic part: for each a case in which it holds and one in which it does
not, and a comparison with an independent formulation where there is one. The proof systems are in
`ModalLogicTest.Proofs`.
-/

namespace ModalLogicTest.Sanity

open ModalLogic Formula

/-- The formula `p` over one atom. -/
abbrev p : Formula Unit := .atom ()

/-- Two worlds, of which the first accesses the second. -/
def step : Frame Bool := .ofBool fun w v => !w && v

/-- Three worlds, each accessing the next one. -/
def path : Frame (Fin 3) := .ofBool fun w v => v.val == w.val + 1

instance : DecidableRel step.access := inferInstanceAs (DecidableRel (Frame.ofBool _).access)

instance : DecidableRel path.access := inferInstanceAs (DecidableRel (Frame.ofBool _).access)

/-! ### Frames -/

example : (Frame.ofBool fun w v : Bool => !w && v).access false true ∧
    ¬ (Frame.ofBool fun w v : Bool => !w && v).access true false := by decide

/-- `Box` and `Dia` look forward along accessibility, not backward: world `true` sees nothing. -/
example : step.Box (· = true) false ∧ step.Dia (· = true) false ∧
    step.Box (fun _ => False) true ∧ ¬ step.Dia (fun _ => True) true ∧
    ¬ step.Box (· = false) false ∧ ¬ step.Dia (· = false) false := by
  simp [step, Frame.Box, Frame.Dia, Frame.ofBool]

section Mathlib

variable {World : Type*} (F : Frame World)

/-! The frame conditions agree with Mathlib's notions for relations. -/

example : F.Serial ↔ Relator.LeftTotal F.access := Iff.rfl

example : F.Reflexive ↔ Std.Refl F.access := ⟨fun h => ⟨h⟩, fun h => h.refl⟩

example : F.Symmetric ↔ Std.Symm F.access := ⟨fun h => ⟨h⟩, fun h => h.symm⟩

example : F.Transitive ↔ IsTrans World F.access := ⟨fun h => ⟨h⟩, fun h => h.trans⟩

/-- Euclidean: one step back and one step forward is a step. -/
example : F.Euclidean ↔ ∀ v u, Relation.Comp (Function.swap F.access) F.access v u → F.access v u :=
  ⟨fun h _ _ ⟨w, hwv, hwu⟩ => h w _ _ hwv hwu, fun h w v u hwv hwu => h v u ⟨w, hwv, hwu⟩⟩

example : System.S5.Satisfies F ↔ Equivalence F.access := by
  rw [System.Satisfies.s5_iff]
  exact ⟨fun ⟨hr, hs, ht⟩ => ⟨hr, hs _ _, ht _ _ _⟩,
    fun h => ⟨h.refl, fun _ _ => h.symm, fun _ _ _ => h.trans⟩⟩

example : System.S4.Satisfies F ↔ IsPreorder World F.access :=
  ⟨fun h => { refl := h.1, trans := h.2 }, fun h => ⟨h.refl, h.trans⟩⟩

end Mathlib

/-- Each of the five conditions holds on some frame with two worlds and fails on some frame with two
or three. -/
example : (¬ step.Serial ∧ ¬ step.Reflexive ∧ ¬ step.Symmetric ∧ step.Transitive ∧
      ¬ step.Euclidean) ∧ ¬ path.Transitive ∧
    let all : Frame Bool := .ofBool fun _ _ => true
    all.Serial ∧ all.Reflexive ∧ all.Symmetric ∧ all.Transitive ∧ all.Euclidean := by
  decide

/-- The conditions are independent as far as they can be: serial without reflexive, reflexive
without Euclidean, symmetric without transitive, Euclidean without symmetric. -/
example : (let F : Frame Bool := .ofBool fun _ v => v; F.Serial ∧ ¬ F.Reflexive ∧ F.Euclidean ∧
      ¬ F.Symmetric) ∧
    (let F : Frame Bool := .ofBool fun w v => !w || v; F.Reflexive ∧ ¬ F.Euclidean) ∧
    (let F : Frame Bool := .ofBool fun w v => w != v; F.Symmetric ∧ ¬ F.Transitive) := by
  decide

/-- `comap` pulls accessibility back along a map. -/
example : (step.comap fun n : Fin 3 => decide (n ≠ 0)).access 0 2 ∧
    ¬ (step.comap fun n : Fin 3 => decide (n ≠ 0)).access 1 2 := by
  simp [Frame.comap, step, Frame.ofBool]

/-- The map in `holds_comap` has to be surjective. The world `false` alone does not see that `true`
is accessible. -/
example : Holds step (fun _ _ => True) false (.diamond p) ∧
    ¬ Holds (step.comap fun _ : Unit => false) (fun _ _ => True) () (.diamond p) :=
  ⟨⟨true, by decide, trivial⟩,
    fun ⟨_, h, _⟩ => absurd h (by simp [Frame.comap, step, Frame.ofBool])⟩

/-! ### Formulas -/

/-- The connectives have their classical truth tables. The four cases are the values of two atoms
at the only world of a frame. -/
example : ∀ a b : Bool, let V : Valuation Unit Bool := fun _ x => (if x then b else a) = true
    let F : Frame Unit := .ofBool fun _ _ => false
    let φ : Formula Bool := .atom false
    let ψ : Formula Bool := .atom true
    ¬ Holds F V () (.falsum : Formula Bool) ∧ Holds F V () (verum : Formula Bool) ∧
      (Holds F V () (.imp φ ψ) ↔ (!a || b) = true) ∧ (Holds F V () φ.neg ↔ (!a) = true) ∧
      (Holds F V () (φ.conj ψ) ↔ (a && b) = true) ∧ (Holds F V () (φ.disj ψ) ↔ (a || b) = true) ∧
      (Holds F V () (φ.biimp ψ) ↔ (a == b) = true) := by
  decide

/-- One valuation: `p` is true at the world `true` only. Truth depends on the world, a box is true
where there is no accessible world, and a diamond is not. -/
example : let V : Valuation Bool Unit := fun w _ => w = true
    ¬ Holds step V false p ∧ Holds step V true p ∧ Holds step V false (.box p) ∧
      Holds step V false (.diamond p) ∧ Holds step V true (.box .falsum) ∧
      ¬ Holds step V true (.diamond verum) := by
  decide

/-- Validity quantifies over all worlds and all valuations: `□□⊥` is valid on `step`, but `□⊥` fails
at one world, and `p` is not valid although it is true under one valuation. -/
example : Valid step (.box (.box .falsum) : Formula Unit) ∧
    ¬ Valid step (.box .falsum : Formula Unit) ∧ ¬ Valid step p ∧
    ∀ w, Holds step (fun _ _ => True) w p :=
  ⟨by decide, by decide, by decide, fun _ => trivial⟩

/-- Boxes and diamonds are dual to each other. -/
example : Valid step (.biimp (.box p) (.neg (.diamond p.neg))) := by decide

/-- Substitution acts on atoms only, and at the same time for all of them. -/
example : (Formula.imp (.box (.atom false)) (.atom true)).subst
      (fun a : Bool => if a then .atom false else .diamond (.atom true)) =
    .imp (.box (.diamond (.atom true))) (.atom false) := rfl

/-- The list form of iterated implications is right-nested. -/
example : impList [p, .box p] .falsum = .imp p (.imp (.box p) .falsum) := rfl

/-! ### Schemes and systems -/

/-- The five schemes, written out. -/
example : Scheme.D.form p = .imp (.box p) (.diamond p) ∧ Scheme.T.form p = .imp (.box p) p ∧
    Scheme.B.form p = .imp p (.box (.diamond p)) ∧
    Scheme.four.form p = .imp (.box p) (.box (.box p)) ∧
    Scheme.five.form p = .imp (.diamond p) (.box (.diamond p)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- K has no axiom besides its own, `KD45` has three, and `KT` proves two of the schemes. -/
example : System.K.basis = [] ∧ System.KD45.basis = [.D, .four, .five] ∧
    System.KT.basis = [.T] ∧ System.KT.schemes = [.D, .T] ∧ System.K.schemes = [] := by
  decide

/-- The frame conditions of the systems on two frames. -/
example : System.K4.Satisfies step ∧ ¬ System.KD4.Satisfies step ∧ ¬ System.K5.Satisfies step ∧
    System.K.Satisfies path ∧ ¬ System.K4.Satisfies path := by
  decide

/-- `S5` can be generated in different ways, and duplicates and order do not matter. -/
example : System.ofSchemes [.T, .five] = .S5 ∧ System.ofSchemes [.four, .D, .B, .B] = .S5 ∧
    System.ofSchemes [.B, .four] = .KB5 ∧ System.ofSchemes [.T, .D] = .KT ∧
    System.ofSchemes [] = .K := by
  decide

/-! ### Paths and convergence -/

example : (p.iterBox 2) = .box (.box p) ∧ (p.iterDiamond 2) = .diamond (.diamond p) ∧
    p.iterBox 0 = p ∧ p.iterDiamond 0 = p := ⟨rfl, rfl, rfl, rfl⟩

/-- In the path of three worlds, the last world lies two steps from the first, and no other number
of steps leads there. -/
example : path.ExactPath 2 0 2 ∧ ¬ path.ExactPath 1 0 2 ∧ ¬ path.ExactPath 2 2 0 := by
  simp only [Frame.exactPath_succ, Frame.exactPath_zero]
  decide

/-- Reachability is a path of some length. -/
example {World : Type*} (F : Frame World) (w v : World) :
    @Quiver.Reachable World F.toQuiver w v ↔ ∃ n, F.ExactPath n w v :=
  ⟨fun ⟨q⟩ => ⟨_, q, rfl⟩, fun ⟨_, q, _⟩ => ⟨q⟩⟩

/-- World 2 can be reached from world 0, but not the other way round. -/
example : @Quiver.Reachable _ path.toQuiver 0 2 ∧ ¬ @Quiver.Reachable _ path.toQuiver 2 0 := by
  simp only [Frame.reachable_iff_reflTransGen]
  refine ⟨.tail (.single (by decide : path.access 0 1)) (by decide), fun h => ?_⟩
  obtain h | ⟨v, h, -⟩ := h.cases_head
  · exact absurd h (by decide)
  · exact absurd h (by revert v; decide)

/-- Convergence for one step each (the scheme G, `◇□p → □◇p`) holds where all pairs of worlds have a
common successor, and fails where a world sees two dead ends. -/
example : (⟨fun _ _ => True⟩ : Frame Bool).Convergent 1 1 1 1 ∧
    ¬ (.ofBool fun w v => w == 0 && v != 0 : Frame (Fin 3)).Convergent 1 1 1 1 := by
  constructor
  · intro w a b _ _
    exact ⟨a, by simp, by simp⟩
  · intro h
    obtain ⟨c, hc, -⟩ := h 0 1 2 (by simp [Frame.ofBool]) (by simp [Frame.ofBool])
    simp [Frame.ofBool] at hc

/-- The scheme written out for four different numbers, so that no two of them can be confused. -/
example : p.convergence 1 2 3 0 =
    .imp (.diamond (.box (.box p))) (.box (.box (.box p))) := rfl

/-! ### Two-dimensional validity -/

section TwoDimensional

open TwoDimensional

/-- The frame on two worlds with universal access. -/
abbrev all : Frame Bool := ⟨fun _ _ => True⟩

/-- `Agreement P a w` compares `w` with the designated world `a`. -/
example : Agreement (· = true) false false ∧ ¬ Agreement (· = true) false true := by
  simp [Agreement]

/-- Diagonal validity looks at admitted worlds only. -/
example : DiagonalValid (· = true) (fun a _ => a = true) ∧
    ¬ DiagonalValid (fun _ => True) (fun a _ => a = true) :=
  ⟨fun _ h => h, fun h => Bool.false_ne_true (h false trivial)⟩

/-- Necessitated validity keeps the first world and moves the second one. -/
example : NecessitatedValid all (· = true) (fun a _ => a = true) ∧
    ¬ NecessitatedValid all (· = true) (fun _ w => w = true) :=
  ⟨fun _ h _ _ => h, fun h => Bool.false_ne_true (h true rfl false trivial)⟩

/-- In `step`, the worlds after the first one are closed under accessibility, and the first world
alone is not. The last world accesses at most itself. -/
example : SuccessorClosed step (· = true) ∧ ¬ SuccessorClosed step (· = false) ∧
    IdentitySuccessors step (· = true) ∧ ¬ IdentitySuccessors step (· = false) := by
  refine ⟨?_, fun h => absurd (h false rfl true (by decide)) (by decide), ?_,
    fun h => absurd (h false rfl true (by decide)) (by decide)⟩ <;>
  · rintro _ rfl v hv
    exact absurd hv (by revert v; decide)

/-- On two worlds that see each other, necessitation is admissible for contents that ignore the
designated world, but not for all contents, and not for the contents `Agreement P`. -/
example : IndependentRule all (fun _ => True) ∧ ¬ UnrestrictedRule all (fun _ => True) ∧
    ¬ AgreementRule all (fun _ => True) := by
  rw [independentRule_iff, unrestrictedRule_iff, agreementRule_iff]
  exact ⟨fun _ _ _ _ => trivial, fun h => Bool.false_ne_true (h true trivial false trivial),
    fun h => Bool.false_ne_true (h true trivial false trivial)⟩

/-- The three rules hold where every world sees only itself. The first one fails if an admitted
world sees one that is not admitted. -/
example : let id : Frame Bool := ⟨fun w v => v = w⟩
    (IndependentRule id fun _ => True) ∧ (UnrestrictedRule id fun _ => True) ∧
      (AgreementRule id fun _ => True) ∧ ¬ IndependentRule all (· = true) := by
  simp only [independentRule_iff, unrestrictedRule_iff, agreementRule_iff]
  exact ⟨fun _ _ _ _ => trivial, fun _ _ _ h => h, fun _ _ _ h => h,
    fun h => Bool.false_ne_true (h true rfl false trivial)⟩

end TwoDimensional

/-! ### Counterfactuals -/

section Counterfactual

open Counterfactual

/-- A selection function that always selects the world `true`, whatever the antecedent. -/
def constant : Selector Bool := fun _ _ => {true}

/-- `Would` says that all selected worlds satisfy the consequent, and nothing about the antecedent.
-/
example : Would constant false ∅ {true} ∧ ¬ Would constant false ∅ {false} ∧
    HasSelection constant false ∅ ∧ ¬ HasSelection (fun _ _ => (∅ : Set Bool)) false Set.univ := by
  simp [Would, constant, HasSelection]

/-- The constant selection has neither property. The selection of the antecedent worlds has both. -/
example : ¬ Success constant ∧ ¬ Centered constant ∧ Success (fun (_ : Bool) A => A) ∧
    Centered (fun (_ : Bool) A => A) := by
  refine ⟨fun h => h false ∅ rfl, fun h => ?_, fun _ _ => subset_rfl, fun _ _ => id⟩
  exact Bool.false_ne_true (h false {false} rfl)

/-- `accessibleSelection` takes the accessible antecedent worlds and no others. -/
example : accessibleSelection step false Set.univ = {true} ∧
    accessibleSelection step false {false} = ∅ ∧ accessibleSelection step true Set.univ = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext v <;> cases v <;> simp [accessibleSelection, step, Frame.ofBool]

/-- `singleSelection` takes the chosen world, or nothing. -/
example : singleSelection (fun _ _ => some true) false ∅ = {true} ∧
    singleSelection (fun _ _ => (none : Option Bool)) false ∅ = ∅ := by
  constructor <;> ext v <;> simp [singleSelection, eq_comm]

/-- `leastSelection` takes the antecedent worlds of least rank, all of them if there is a tie, and
nothing if there is no least rank. -/
example : leastSelection (fun (_ v : ℕ) => v / 2) 0 {2, 3, 4} = {2, 3} ∧
    leastSelection (fun (_ v : ℤ) => v) 0 Set.univ = ∅ := by
  constructor
  · ext v
    simp only [leastSelection, IsLeast, lowerBounds, Set.mem_image, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv, -, h⟩
      have := h ⟨2, by simp, rfl⟩
      omega
    · intro hv
      refine ⟨by omega, ⟨v, by omega, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      omega
  · refine Set.eq_empty_of_forall_notMem fun v ⟨_, _, h⟩ => ?_
    have : v ≤ v - 1 := h ⟨v - 1, trivial, rfl⟩
    omega

/-- Without a closest antecedent world, Lewis's clause and least selection differ. There is no least
integer, so nothing is selected and `Would` holds for every consequent. Lewis's clause does not hold
for the empty consequent, but for "less than zero". -/
example : let rank : ℤ → ℤ → ℤ := fun _ v => v
    Would (leastSelection rank) 0 Set.univ ∅ ∧ ¬ LewisWould rank 0 Set.univ ∅ ∧
      LewisWould rank 0 Set.univ {v | v < 0} ∧ LewisWould rank 0 ∅ ∅ := by
  refine ⟨?_, ?_, .inr ⟨-1, trivial, fun u _ hu => ?_⟩, .inl fun _ => id⟩
  · rintro v ⟨_, _, h⟩
    have : v ≤ v - 1 := h ⟨v - 1, trivial, rfl⟩
    omega
  · rintro (h | ⟨v, _, h⟩)
    · exact h 0 trivial
    · exact lt_irrefl _ (h v trivial id)
  · have : ¬ u < 0 := hu
    change -1 < u
    omega

end Counterfactual

end ModalLogicTest.Sanity
