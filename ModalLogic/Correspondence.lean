/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Graph

/-!
# Frame correspondence

A modal scheme corresponds to a condition on frames when it is valid on exactly the frames that
satisfy the condition. This file proves the correspondences for T, D, B, 4 and 5, and the general
Lemmon–Scott correspondence for the schemes `◇ʰ □ⁱ φ → □ʲ ◇ᵏ φ`, of which T, D, B, 4 and 5 are
instances.

In each case the scheme for a single atom already suffices, so the statements use formulas over
`Unit`. These are statements about frames. Completeness of the proof systems is in
`ModalLogic.Completeness`.

## Main statements

* `ModalLogic.convergent_iff_valid`: `◇ʰ □ⁱ p → □ʲ ◇ᵏ p` is valid on `F` if and only if every
  fork of `h` and `j` steps can be closed by `i` and `k` steps.
* `ModalLogic.Frame.reflexive_iff_valid_axiomT` and its neighbours: the five standard cases.
-/

@[expose] public section

universe u v

namespace ModalLogic

variable {World : Type u} {Atom : Type v}

/-! ### The standard schemes -/

namespace Frame

variable (F : Frame World)

/-- T corresponds to reflexivity. -/
theorem reflexive_iff_valid_axiomT :
    F.Reflexive ↔ Valid F (.imp (.box (.atom ())) (.atom ())) :=
  ⟨fun h => h.valid_axiomT _, fun h w => h (fun v _ => F.access w v) w fun _ hv => hv⟩

/-- D corresponds to seriality. -/
theorem serial_iff_valid_axiomD :
    F.Serial ↔ Valid F (.imp (.box (.atom ())) (.diamond (.atom ()))) :=
  ⟨fun h => h.valid_axiomD _, fun h w =>
    let ⟨v, hwv, _⟩ := h (fun _ _ => True) w fun _ _ => trivial
    ⟨v, hwv⟩⟩

/-- B corresponds to symmetry. -/
theorem symmetric_iff_valid_axiomB :
    F.Symmetric ↔ Valid F (.imp (.atom ()) (.box (.diamond (.atom ())))) :=
  ⟨fun h => h.valid_axiomB _, fun h w v hwv =>
    let ⟨_, hvu, hu⟩ := h (fun u _ => u = w) w rfl v hwv
    hu ▸ hvu⟩

/-- 4 corresponds to transitivity. -/
theorem transitive_iff_valid_axiom4 :
    F.Transitive ↔ Valid F (.imp (.box (.atom ())) (.box (.box (.atom ())))) :=
  ⟨fun h => h.valid_axiom4 _, fun h w v u hwv hvu =>
    h (fun x _ => F.access w x) w (fun _ hx => hx) v hwv u hvu⟩

/-- 5 corresponds to Euclideanness. -/
theorem euclidean_iff_valid_axiom5 :
    F.Euclidean ↔ Valid F (.imp (.diamond (.atom ())) (.box (.diamond (.atom ())))) :=
  ⟨fun h => h.valid_axiom5 _, fun h w v u hwv hwu =>
    let ⟨_, hvx, hx⟩ := h (fun x _ => x = u) w ⟨u, hwu, rfl⟩ v hwv
    hx ▸ hvx⟩

end Frame

/-! ### Iterated modalities and exact path length -/

namespace Formula

/-- `n` nested boxes. -/
def iterBox : ℕ → Formula Atom → Formula Atom
  | 0, φ => φ
  | n + 1, φ => .box (iterBox n φ)

/-- `n` nested diamonds. -/
def iterDiamond : ℕ → Formula Atom → Formula Atom
  | 0, φ => φ
  | n + 1, φ => .diamond (iterDiamond n φ)

end Formula

namespace Frame

variable (F : Frame World)

/-- `F.ExactPath n w v`: some path of exactly `n` accessibility steps leads from `w` to `v`. -/
def ExactPath (n : ℕ) (w v : World) : Prop :=
  ∃ p : @Quiver.Path World F.toQuiver w v, @Quiver.Path.length World F.toQuiver w v p = n

/-- A path of length zero stays where it is. -/
@[simp]
theorem exactPath_zero {w v : World} : F.ExactPath 0 w v ↔ w = v := by
  let := F.toQuiver
  constructor
  · rintro ⟨p, hp⟩
    exact p.eq_of_length_zero hp
  · rintro rfl
    exact ⟨.nil, rfl⟩

/-- A path of length `n + 1` is a step followed by a path of length `n`. -/
theorem exactPath_succ {n : ℕ} {w v : World} :
    F.ExactPath (n + 1) w v ↔ ∃ u, F.access w u ∧ F.ExactPath n u v := by
  let := F.toQuiver
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨u, e, q, hq, _⟩ := p.eq_toPath_comp_of_length_eq_succ hp
    exact ⟨u, e.down, q, hq⟩
  · rintro ⟨u, e, q, hq⟩
    refine ⟨(@Quiver.Hom.toPath World F.toQuiver w u ⟨e⟩).comp q, ?_⟩
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, hq, Nat.add_comm]

/-- A path of length one is a step. -/
@[simp]
theorem exactPath_one {w v : World} : F.ExactPath 1 w v ↔ F.access w v := by
  simp [exactPath_succ]

/-- `F.Convergent h i j k`: whenever `a` lies `h` steps and `b` lies `j` steps from a common
world, some world lies `i` steps from `a` and `k` steps from `b`. -/
def Convergent (h i j k : ℕ) : Prop :=
  ∀ w a b, F.ExactPath h w a → F.ExactPath j w b → ∃ c, F.ExactPath i a c ∧ F.ExactPath k b c

end Frame

section Iterated

variable {F : Frame World} {V : Valuation World Atom} {φ : Formula Atom} {n : ℕ} {w : World}

/-- `n` boxes speak about the worlds that lie exactly `n` steps away. -/
theorem holds_iterBox_iff :
    Holds F V w (φ.iterBox n) ↔ ∀ v, F.ExactPath n w v → Holds F V v φ := by
  induction n generalizing w with
  | zero => simp [Formula.iterBox]
  | succ n ih =>
    change (∀ u, F.access w u → Holds F V u (φ.iterBox n)) ↔ _
    simp only [ih, Frame.exactPath_succ]
    exact ⟨fun h v ⟨u, hwu, huv⟩ => h u hwu v huv, fun h u hwu v huv => h v ⟨u, hwu, huv⟩⟩

/-- `n` diamonds speak about the worlds that lie exactly `n` steps away. -/
theorem holds_iterDiamond_iff :
    Holds F V w (φ.iterDiamond n) ↔ ∃ v, F.ExactPath n w v ∧ Holds F V v φ := by
  induction n generalizing w with
  | zero => simp [Formula.iterDiamond]
  | succ n ih =>
    change (∃ u, F.access w u ∧ Holds F V u (φ.iterDiamond n)) ↔ _
    simp only [ih, Frame.exactPath_succ]
    exact ⟨fun ⟨u, hwu, v, huv, hv⟩ => ⟨v, ⟨u, hwu, huv⟩, hv⟩,
      fun ⟨v, ⟨u, hwu, huv⟩, hv⟩ => ⟨u, hwu, v, huv, hv⟩⟩

end Iterated

/-! ### The Lemmon–Scott correspondence -/

/-- The scheme `◇ʰ □ⁱ φ → □ʲ ◇ᵏ φ`. -/
def Formula.convergence (h i j k : ℕ) (φ : Formula Atom) : Formula Atom :=
  .imp ((φ.iterBox i).iterDiamond h) ((φ.iterDiamond k).iterBox j)

/-- On a convergent frame, the convergence scheme is valid for every formula. -/
theorem Frame.Convergent.valid {F : Frame World} {h i j k : ℕ} (hF : F.Convergent h i j k)
    (φ : Formula Atom) : Valid F (φ.convergence h i j k) := by
  intro V w hw
  obtain ⟨a, hwa, ha⟩ := holds_iterDiamond_iff.mp hw
  refine holds_iterBox_iff.mpr fun b hwb => ?_
  obtain ⟨c, hac, hbc⟩ := hF w a b hwa hwb
  exact holds_iterDiamond_iff.mpr ⟨c, hbc, holds_iterBox_iff.mp ha c hac⟩

/-- **Lemmon–Scott correspondence.** The scheme `◇ʰ □ⁱ p → □ʲ ◇ᵏ p` for one atom is valid on a
frame if and only if the frame is `h`, `i`, `j`, `k`-convergent. -/
theorem convergent_iff_valid (F : Frame World) (h i j k : ℕ) :
    F.Convergent h i j k ↔ Valid F ((Formula.atom ()).convergence h i j k) := by
  refine ⟨fun hF => hF.valid _, fun hv w a b hwa hwb => ?_⟩
  let V : Valuation World Unit := fun z _ => F.ExactPath i a z
  have ha : Holds F V a ((Formula.atom ()).iterBox i) := holds_iterBox_iff.mpr fun _ hc => hc
  have hw := hv V w (holds_iterDiamond_iff.mpr ⟨a, hwa, ha⟩)
  obtain ⟨c, hbc, hac⟩ := holds_iterDiamond_iff.mp (holds_iterBox_iff.mp hw b hwb)
  exact ⟨c, hac, hbc⟩

end ModalLogic
