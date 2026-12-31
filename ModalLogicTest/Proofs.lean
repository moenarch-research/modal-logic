/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ModalLogic

/-!
Calculi, the fifteen proof systems, completeness, and finite models: each definition in a case in
which it holds and in one in which it does not, and the hypotheses of the main theorems in concrete
cases.
-/

namespace ModalLogicTest.Proofs

open ModalLogic Formula

/-- Two atoms. -/
abbrev p : Formula ℕ := .atom 0

/-- The second atom. -/
abbrev q : Formula ℕ := .atom 1

/-! ### Tautologies -/

/-- The truth value of a formula when all atoms, boxes and diamonds are false. -/
def allFalse : Formula ℕ → Prop
  | .imp φ ψ => allFalse φ → allFalse ψ
  | _ => False

theorem boolVal_allFalse : BoolVal allFalse := ⟨id, fun _ _ => Iff.rfl⟩

/-- Not every map to propositions is a truth-value assignment. -/
example : ¬ BoolVal (fun _ : Formula ℕ => True) ∧ ¬ BoolVal (· = p) :=
  ⟨fun h => h.not_bot trivial, fun h => by
    have := (h.imp_iff p q).mpr fun _ => ?_
    · exact absurd this (by decide)
    · exact absurd ((h.imp_iff q q).mpr id) (by decide)⟩

/-- `□p → □p` and Peirce's law are tautologies. `□(p → p)` and `□p → ◇p` are not, although the first
of them is a theorem of K. -/
example : Tautology (.imp (.box p) (.box p)) ∧ Tautology (.imp (.imp (.imp p q) p) p) ∧
    ¬ Tautology (.box (.imp p p)) ∧ ¬ Tautology (axiomD p) ∧ System.K.Proves (.box (.imp p p)) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun h => h allFalse boolVal_allFalse, fun h => ?_,
    .nec (.taut fun v hv => ?_)⟩
  · simp only [hv.imp_iff]; tauto
  · simp only [hv.imp_iff]; tauto
  · -- In a world that sees nothing, `□p` is true and `◇p` is false.
    have := h _ (boolVal_holds (.ofBool fun _ _ => false : Frame Unit) (fun _ _ => True) ())
    exact absurd this (by decide)
  · simp only [hv.imp_iff]; tauto

/-- `IsTautology` works for any type with a falsity and an implication, here for `Bool`. -/
example : IsTautology false (fun a b => !a || b) true ∧
    ¬ IsTautology false (fun a b => !a || b) false :=
  ⟨fun _ hv => (hv.imp_iff false false).mpr id,
    fun h => h (· = true) ⟨by simp, by decide⟩ |> Bool.false_ne_true⟩

/-! ### Calculi -/

/-- The calculus of truth values: only `true` is a theorem. -/
def truthValues : Calculus Bool where
  bot := false
  imp a b := !a || b
  Thm a := a = true
  mp := by decide
  weaken := by decide
  distrib := by decide
  dne := by decide

/-- In it, `Γ` derives `true` always, and `false` only if it contains it. -/
theorem derives_truthValues {Γ : Set Bool} {a : Bool} :
    truthValues.Derives Γ a ↔ a = true ∨ false ∈ Γ := by
  constructor
  · intro h
    induction h with
    | @hyp a h => cases a <;> simp [h]
    | thm h => exact .inl h
    | @mp a b _ _ ih₁ ih₂ =>
      rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂ <;> simp_all [truthValues]
  · rintro (rfl | h)
    · exact .thm rfl
    · exact .mp (φ := false) (.thm rfl) (.hyp h)

/-- The only maximal consistent set of truth values is `{true}`. -/
example (T : Set Bool) : truthValues.IsMaximal T ↔ T = {true} := by
  constructor
  · intro h
    ext a
    cases a
    · exact iff_of_false h.bot_notMem (by simp)
    · simpa using h.mem_of_thm (φ := true) rfl
  · rintro rfl
    refine ⟨fun h => ?_, fun a => ?_⟩
    · simpa [truthValues] using derives_truthValues.mp h
    · cases a <;> simp [truthValues]

/-- The empty set is consistent there, but it does not decide any formula. The set of all truth
values decides them all, but is not consistent. -/
example : ¬ truthValues.IsMaximal ∅ ∧ ¬ truthValues.IsMaximal Set.univ :=
  ⟨fun h => (h.complete true).elim id id, fun h => h.bot_notMem trivial⟩

/-! ### Derivations -/

/-- Not every set of axioms is closed under substitution: with the single axiom `p`, the formula `q`
is not derivable. -/
example : KProves {p} p ∧ KProves {p} (.box p) ∧ ¬ KProves {p} q := by
  refine ⟨.ax rfl, .nec (.ax rfl), fun h => ?_⟩
  -- `p` is not valid on any frame with a world, so this uses truth in one model, not soundness.
  have key {φ : Formula ℕ} (h : KProves {p} φ) :
      Holds (.ofBool fun _ _ => true : Frame Unit) (fun _ a => a = 0) () φ := by
    induction h with
    | ax h => exact h ▸ rfl
    | taut h => exact h _ (boolVal_holds _ _ _)
    | axiomK φ ψ => exact valid_axiomK _ φ ψ _ _
    | dual φ => exact valid_axiomDual _ φ _ _
    | mp _ _ ih₁ ih₂ => exact ih₁ ih₂
    | nec _ ih => exact fun _ _ => ih
  exact absurd (key h) (by decide : ¬ (1 = 0))

/-- `K` proves the axiom K and that diamonds distribute over disjunction. -/
example : System.K.Proves (axiomK p q) ∧
    System.K.Proves (biimp (.diamond (disj p q)) (disj (.diamond p) (.diamond q))) := by
  refine ⟨.axiomK p q, System.proves_iff_valid.{0}.mpr fun World F _ V w => ?_⟩
  simp only [holds_biimp, holds_disj, Holds]
  exact ⟨fun ⟨v, hv, h⟩ => h.imp (fun h => ⟨v, hv, h⟩) fun h => ⟨v, hv, h⟩,
    fun h => h.elim (fun ⟨v, hv, h⟩ => ⟨v, hv, .inl h⟩) fun ⟨v, hv, h⟩ => ⟨v, hv, .inr h⟩⟩

/-- The dual scheme written out, and both directions of it derived from the axiom alone. -/
example : axiomDual p = biimp (.diamond p) (neg (.box (neg p))) ∧
    KProves ∅ (.imp (.diamond p) (neg (.box (neg p)))) ∧
    KProves ∅ (.imp (neg (.box (neg p))) (.diamond p)) := by
  refine ⟨rfl, (KProves.dual p).of₁ fun v hv => ?_, (KProves.dual p).of₁ fun v hv => ?_⟩ <;>
  · simp only [hv.biimp_iff, hv.imp_iff]
    tauto

/-- In `S4`, iterated boxes collapse. -/
example : System.S4.Proves (biimp (.box (.box p)) (.box p)) :=
  (System.proves_of_mem_basis (s := .T) (by decide) (.box p)).of₂
    (System.proves_of_mem_basis (s := .four) (by decide) p) fun v hv => by
      simp only [Scheme.form, hv.imp_iff, hv.biimp_iff]
      tauto

/-- `S5` has the axioms T and 5 and proves D, B and 4. -/
example : System.S5.Proves (axiomD p) ∧ System.S5.Proves (axiomB p) ∧
    System.S5.Proves (axiom4 p) :=
  ⟨System.proves_of_mem_schemes (s := .D) (by decide) p,
    System.proves_of_mem_schemes (s := .B) (by decide) p,
    System.proves_of_mem_schemes (s := .four) (by decide) p⟩

/-- In `S5`, a possible necessity is a necessity. In `S4` it is not. -/
example : System.S5.Proves (.imp (.diamond (.box p)) (.box p)) ∧
    ¬ System.S4.Proves (.imp (.diamond (.box p)) (.box p)) :=
  ⟨KProves.diamond_box_imp_box (System.proves_of_mem_basis (s := .five) (by decide)) p,
    by decide +kernel⟩

/-- **McKinsey's scheme** `□◇p → ◇□p` is not a theorem of `S5`, and so of no system of the cube. -/
example (S : System) : ¬ S.Proves (.imp (.box (.diamond p)) (.diamond (.box p))) := fun h => by
  have h5 : System.S5.Proves (.imp (.box (.diamond p)) (.diamond (.box p))) :=
    h.of_basis_subset (by cases S <;> decide)
  have := h5.sound (F := (⟨fun _ _ => True⟩ : Frame Bool))
    ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩ (fun w _ => w = true) true
    fun _ _ => ⟨true, trivial, rfl⟩
  obtain ⟨_, _, h⟩ := this
  exact Bool.false_ne_true (h false trivial)

/-- A substitution instance of a theorem. -/
example (h : System.KD.Proves (axiomD p)) : System.KD.Proves (axiomD (.box q)) :=
  h.subst fun _ => .box q

/-- What a system proves for atoms is read off from its list of schemes. -/
example : System.KD45.Proves (axiomD p) ∧ ¬ System.KD45.Proves (axiomT p) ∧
    ¬ System.KTB.Proves (axiom4 p) :=
  ⟨(System.proves_atom_iff (s := .D) 0).mpr (by decide),
    mt (System.proves_atom_iff (s := .T) 0).mp (by decide),
    mt (System.proves_atom_iff (s := .four) 0).mp (by decide)⟩

/-- The instances of a set of schemes are the instances of its members. -/
example : axiomT q ∈ Scheme.instances {.T, .B} ∧ axiomD q ∉ Scheme.instances (Atom := ℕ) {.T, .B} ∧
    axiomT q ∈ System.S4.axioms ∧ axiomD q ∉ System.S4.axioms := by
  refine ⟨⟨.T, .inl rfl, q, rfl⟩, ?_, ⟨.T, by decide, q, rfl⟩, ?_⟩
  · rintro ⟨s, rfl | rfl, φ, h⟩ <;> simp only [Scheme.form, Formula.imp.injEq] at h
    · exact absurd (h.2.symm.trans (Formula.box.inj h.1)) (by decide)
    · exact absurd h.2 (by simp)
  · rintro ⟨s, hs, φ, h⟩
    cases s <;>
      first | exact absurd hs (by decide) | simp only [Scheme.form, Formula.imp.injEq] at h
    · exact absurd (h.2.symm.trans (Formula.box.inj h.1)) (by decide)
    · exact absurd h.2 (by simp)

/-- `KD` is contained in `KT`, and `KB` and `K4` are not comparable. -/
example : (∀ φ : Formula ℕ, System.KD.Proves φ → System.KT.Proves φ) ∧
    ¬ (∀ φ : Formula ℕ, System.KB.Proves φ → System.K4.Proves φ) ∧
    ¬ (∀ φ : Formula ℕ, System.K4.Proves φ → System.KB.Proves φ) := by
  simp only [System.proves_imp_proves_iff]
  decide

/-- Formulas without atoms tell `KD` and `KT` not apart, so the theorem on inclusions needs an atom.
Here is one of them: `□⊥ → ⊥`, an instance of T, is a theorem of `KD`. -/
example : System.KD.Proves (axiomT (.falsum : Formula Empty)) ∧
    ¬ System.K.Proves (axiomT (.falsum : Formula Empty)) :=
  ⟨System.proves_iff_valid.{0}.mpr fun _ _ hF _ w h => let ⟨v, hv⟩ := hF w; h v hv,
    by decide +kernel⟩

/-! ### Derivations from premises -/

/-- Modus ponens under the box. -/
example : System.K.Derives {.box p, .box (.imp p q)} (.box q) :=
  .mp (.mp (.thm (.axiomK p q)) (.hyp (.inr rfl))) (.hyp (.inl rfl))

/-- `kCalculus Ax` has the theorems of `KProves Ax`. -/
example : (kCalculus {q}).Thm q ∧ ¬ (kCalculus ∅).Thm q :=
  ⟨.ax rfl, fun h => h.sound (F := (.ofBool fun _ _ => true : Frame Unit)) (by simp)
    (fun _ _ => False) ()⟩

/-- **Necessitation does not apply to premises.** In no system is `□p` derivable from `p`, although
`□p` is a theorem whenever `p` is one. -/
example (S : System) : ¬ S.Derives {p} (.box p) := fun h => by
  have h5 : System.S5.Derives {p} (.box p) :=
    System.Derives.of_basis_subset h (by cases S <;> decide)
  have := System.derives_iff_entails.{0}.mp h5 Bool ⟨fun _ _ => True⟩
    ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩ (fun w _ => w = true) true
    (by rintro _ rfl; rfl) false trivial
  exact Bool.false_ne_true this

/-- **The deduction theorem**, in both directions and for every system. It fails for `KProves`,
where necessitation applies to the additional axioms: `{p}` proves `□p`, but K does not prove
`p → □p`. -/
example : (∀ (S : System) (Γ : Set (Formula ℕ)) (φ ψ : Formula ℕ),
      S.Derives (insert φ Γ) ψ ↔ S.Derives Γ (.imp φ ψ)) ∧
    KProves {p} (.box p) ∧ ¬ KProves ∅ (.imp p (.box p)) := by
  refine ⟨fun S Γ φ ψ => ⟨Calculus.Derives.deduction, fun h =>
    .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩, .nec (.ax rfl), fun h => ?_⟩
  exact Bool.false_ne_true (h.sound (F := (⟨fun _ _ => True⟩ : Frame Bool)) (by simp)
    (fun w _ => w = true) true rfl false trivial)

/-- Local consequence depends on the system. -/
example : System.KT.Entails.{0} {.box p} p ∧ ¬ System.K.Entails.{0} {.box p} p := by
  refine ⟨fun _ _ hF _ w h => h _ rfl w (hF w), fun h => ?_⟩
  exact h Unit (.ofBool fun _ _ => false) trivial (fun _ _ => False) ()
    (by rintro _ rfl v hv; exact absurd hv Bool.false_ne_true)

/-! ### Consistency, satisfiability and compactness -/

/-- `{□p, ¬p}` is consistent in K and not in `KT`. By completeness the same holds for being
satisfiable. -/
example : System.K.Consistent {.box p, neg p} ∧ ¬ System.KT.Consistent {.box p, neg p} ∧
    System.K.Satisfiable.{0} {.box p, neg p} ∧ ¬ System.KT.Satisfiable.{0} {.box p, neg p} := by
  have h : System.K.Satisfiable.{0} {.box p, neg p} :=
    ⟨Unit, .ofBool fun _ _ => false, trivial, fun _ _ => False, (), by
      rintro _ (rfl | rfl)
      exacts [fun v hv => absurd hv Bool.false_ne_true, id]⟩
  have hn : ¬ System.KT.Satisfiable.{0} {.box p, neg p} := fun ⟨_, _, hF, _, w, h⟩ =>
    h _ (.inr rfl) (h _ (.inl rfl) w (hF w))
  exact ⟨System.consistent_iff_satisfiable.{0}.mpr h,
    mt System.consistent_iff_satisfiable.{0}.mp hn, h, hn⟩

/-- Compactness for an infinite set: `◇a` for infinitely many atoms `a`. -/
example : System.K4.Satisfiable.{0} (Set.range fun n => (.diamond (.atom n) : Formula ℕ)) ∧
    (Set.range fun n => (.diamond (.atom n) : Formula ℕ)).Infinite := by
  refine ⟨System.satisfiable_iff_finite.{0}.mpr fun Δ hΔ _ => ?_,
    Set.infinite_range_of_injective fun a b h => by simpa using h⟩
  exact ⟨ℕ, ⟨(· < ·)⟩, fun _ _ _ => lt_trans, fun w a => w = a + 1, 0, fun ψ hψ => by
    obtain ⟨n, rfl⟩ := hΔ hψ
    exact ⟨n + 1, Nat.succ_pos n, rfl⟩⟩

/-! ### The canonical model -/

/-- Its worlds do not agree about `p`, and the canonical frame of K has a world that sees nothing,
while that of `KD` has none. -/
example : (∃ T, canonicalValuation System.K.axioms T 0) ∧
    (∃ T, ¬ canonicalValuation System.K.axioms T 0) ∧
    ¬ (canonicalFrame (Atom := ℕ) System.K.axioms).Serial ∧
    (canonicalFrame (Atom := ℕ) System.KD.axioms).Serial := by
  refine ⟨?_, ?_, fun h => ?_,
    condition_canonicalFrame (s := .D) (System.proves_of_mem_basis (by decide))⟩
  · have h : ¬ System.K.Derives {p} .falsum :=
      System.consistent_iff_satisfiable.{0}.mpr ⟨Unit, .ofBool fun _ _ => false, trivial,
        fun _ _ => True, (), by rintro _ rfl; trivial⟩
    obtain ⟨T, hT, -⟩ := exists_canonicalWorld_not_holds h
    exact ⟨T, hT p rfl⟩
  · obtain ⟨T, -, hT⟩ := exists_canonicalWorld_not_holds (Γ := ∅) (φ := p)
      (mt System.derives_empty_iff.mp (by decide +kernel : ¬ System.K.Proves p))
    exact ⟨T, hT⟩
  · obtain ⟨T, -, hT⟩ := exists_canonicalWorld_not_holds (Γ := ∅) (φ := .diamond verum)
      (mt System.derives_empty_iff.mp
        (by decide +kernel : ¬ System.K.Proves (.diamond verum : Formula ℕ)))
    obtain ⟨U, hU⟩ := h T
    exact hT ⟨U, hU, id⟩

/-! ### Finite models -/

/-- Occurrences are counted, so `p` appears twice. -/
example : (axiomT p).subformulas = [axiomT p, .box p, p, p] ∧ (axiomT p).atoms = [0, 0] ∧
    (Formula.imp (.diamond q) .falsum).atoms = [1] := by
  decide

/-- Truth does not depend on atoms that do not occur in the formula, and does on those that do. -/
example : let F : Frame Unit := .ofBool fun _ _ => true
    (Holds F (fun _ a => a = 0) () (.box p) ↔ Holds F (fun _ _ => True) () (.box p)) ∧
      ¬ (Holds F (fun _ a => a = 0) () (.box q) ↔ Holds F (fun _ _ => True) () (.box q)) := by
  decide

/-- The smallest filtration need not be Euclidean, and neither need its transitive closure be. The
frame is `0 → 1 ⟲`, `2 → 3 ⟲`, a frame for `KD45`. Identifying the worlds 0, 1 and 2 gives one that
sees itself and 3, but 3 does not see it. This is why `K5`, `KD5`, `K45` and `KD45` have a
construction of their own. -/
example : let F : Frame (Fin 4) := .ofBool fun w v => (w ≤ 1 && v == 1) || (2 ≤ w && v == 3)
    let f : Fin 4 → Bool := fun w => decide (w = 3)
    System.KD45.Satisfies F ∧ ¬ (F.filtration f).Euclidean ∧
      ¬ (F.filtration f).transClosure.Euclidean := by
  intro F f
  have h₁ : (F.filtration f).access false false := ⟨0, 1, by decide, by decide, by decide⟩
  have h₂ : (F.filtration f).access false true := ⟨2, 3, by decide, by decide, by decide⟩
  have h₃ {b : Bool} (h : (F.filtration f).transClosure.access true b) : b = true := by
    have step : ∀ w v, F.access w v → f w = true → f v = true := by decide
    induction h with
    | single h => obtain ⟨w, v, hwv, hw, rfl⟩ := h; exact step w v hwv hw
    | tail _ h ih => obtain ⟨w, v, hwv, hw, rfl⟩ := h; exact step w v hwv (hw.trans ih)
  exact ⟨by decide, fun h => Bool.false_ne_true (h₃ (.single (h _ _ _ h₂ h₁))),
    fun h => Bool.false_ne_true (h₃ (h _ _ _ (.single h₂) (.single h₁)))⟩

/-- Three worlds, each accessing the next one. -/
def path : Frame (Fin 3) := .ofBool fun w v => v.val == w.val + 1

instance : DecidableRel path.access := inferInstanceAs (DecidableRel (Frame.ofBool _).access)

/-- Identifying the ends of the path gives two worlds that see each other, but not themselves. -/
example : (path.filtration fun w => decide (w = 1)).access true false ∧
    (path.filtration fun w => decide (w = 1)).access false true ∧
    ¬ (path.filtration fun w => decide (w = 1)).access true true := by
  refine ⟨⟨1, 2, by decide, by decide, by decide⟩, ⟨0, 1, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨w, v, h, hw, hv⟩
  exact absurd (⟨h, hw, hv⟩ : path.access w v ∧ decide (w = 1) = true ∧ decide (v = 1) = true)
    (by clear h hw hv; revert w v; decide)

/-- The transitive closure adds the step from the first world to the last one, and nothing back. -/
example : path.transClosure.access 0 2 ∧ ¬ path.access 0 2 ∧ ¬ path.transClosure.access 2 0 := by
  refine ⟨.tail (.single (by decide : path.access 0 1)) (by decide), by decide, fun h => ?_⟩
  obtain ⟨v, h, -⟩ := Relation.TransGen.head'_iff.mp h
  exact absurd h (by clear h; revert v; decide)

/-- The profile of a world lists the truth values of the formulas. -/
example : let V : Valuation (Fin 3) ℕ := fun w a => w.val = a
    let L : List (Formula ℕ) := [p, .diamond q, .falsum]
    profile path V L 0 = (fun i : Fin 3 => i ≠ 2 : Fin 3 → Bool) ∧
      profile path V L 2 = (fun _ : Fin 3 => false) := by
  constructor <;> refine funext fun i : Fin 3 => ?_ <;> simp only [profile]
  · exact decide_eq_decide.mpr (by revert i; decide)
  · have : ¬ Holds path (fun w a => w.val = a) 2
        ([p, .diamond q, .falsum] : List (Formula ℕ))[i] := by
      revert i; decide
    simpa using this

/-- T can be refuted in K with one world, 4 needs three worlds in `KTB`, and in `S5` neither can be
refuted. There is no countermodel without worlds. -/
example : System.K.Refutes 1 (axiomT p) ∧ System.KTB.Refutes 3 (axiom4 p) ∧
    (∀ n, ¬ System.S5.Refutes n (axiom4 p)) ∧ ¬ System.K.Refutes 0 p := by
  refine ⟨⟨.ofBool fun _ _ => false, trivial, fun _ _ => False, 0, by decide⟩,
    ⟨.ofBool fun w v => decide (w.val ≤ v.val + 1 ∧ v.val ≤ w.val + 1), by decide,
      fun w _ => w ≠ 2, 0, by decide⟩, ?_, fun ⟨_, _, _, w, _⟩ => w.elim0⟩
  rintro n ⟨F, hF, V, w, h⟩
  exact h (hF.s4_of_s5.2.valid_axiom4 p V w)

/-- One needs three worlds for this: on the reflexive symmetric frames with two worlds, 4 is
valid. -/
example : ∀ r : Fin 2 → Fin 2 → Bool, System.KTB.Satisfies (.ofBool r) →
    Valid (.ofBool r) (axiom4 (.atom ())) := by
  decide

/-- The universe of the worlds does not matter. -/
example (h : ∀ (World : Type 5) (F : Frame World), Valid F (axiomT p)) : False :=
  absurd (System.proves_iff_valid_type (S := .K).mpr fun World F _ => h World F)
    (by decide +kernel)

end ModalLogicTest.Proofs
