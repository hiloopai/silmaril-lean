module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign

/-! # Proofs for spines of different lengths and arguments -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open Spine.Example

theorem pureSum : PureSum (α := Unit) (Φ := RelayOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | _ => cases hf

theorem input_separated : ∃ ρ : BoundEnv (CVal Unit RelayOp) oneAtom, Separated ρ :=
  ⟨BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit RelayOp (.base ())),
    fun i j _ _ _ _ _ => Subsingleton.elim i j⟩

theorem atom_inhabited : Nonempty (CVal Unit RelayOp (.base ())) :=
  ⟨(Code.input 0 : Code RelayOp)⟩

theorem ask_inhabited : askSpine.ReplyInhabited := ⟨atom_inhabited, trivial⟩

theorem spine_inhabited : spine.ReplyInhabited := ⟨atom_inhabited, atom_inhabited, trivial⟩

theorem askSpine_effectful : askSpine.Effectful (false : Bool) := by
  show ¬ IsPure (false : Bool) RelayOp.ask ∧ True
  exact ⟨(fun h => by cases h), trivial⟩

theorem spine_effectful : spine.Effectful (false : Bool) := by
  show ¬ IsPure (false : Bool) RelayOp.ask ∧ ¬ IsPure (false : Bool) RelayOp.relay ∧ True
  exact ⟨(fun h => by cases h), (fun h => by cases h), trivial⟩

theorem relayInputSpine_effectful : relayInputSpine.Effectful (false : Bool) := by
  show ¬ IsPure (false : Bool) RelayOp.ask ∧ ¬ IsPure (false : Bool) RelayOp.relay ∧ True
  exact ⟨(fun h => by cases h), (fun h => by cases h), trivial⟩

theorem leaf_pure {n : Nat} : Pure (false : Bool) (.bv 0 : Tm Empty RelayOp (n + 1)) := .bv

theorem leaf_prodCalls {n : Nat} : ProdCalls (α := Unit) (false : Bool)
    (.bv 0 : Tm Empty RelayOp (n + 1)) := trivial

/-- One request and two requests are separated: the longer program issues a
second request where the shorter one returns. -/
theorem length_ne :
    ¬ ValidAt false (askOnly.derivation oneAtom (.id _) (lastReply (Δ := oneAtom.snoc (.base ())) rfl))
      (relayReply.derivation oneAtom (.id _)
        (lastReply (Δ := (oneAtom.snoc (.base ())).snoc (.base ())) rfl)) := by
  intro h
  have := SpineAlignProofs.spine_align pureSum input_separated ask_inhabited askSpine_effectful
    spine_effectful askOnly relayReply (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    _ _ leaf_pure leaf_prodCalls leaf_pure leaf_prodCalls h
  injection this with _ _ _ _ hrest
  cases hrest

/-- Relaying the reply and relaying the input are separated: the second
requests differ in their argument. -/
theorem arg_ne :
    ¬ ValidAt false
      (relayReply.derivation oneAtom (.id _)
        (lastReply (Δ := (oneAtom.snoc (.base ())).snoc (.base ())) rfl))
      (relayInput.derivation oneAtom (.id _)
        (lastReply (Δ := (oneAtom.snoc (.base ())).snoc (.base ())) rfl)) := by
  intro h
  have := SpineAlignProofs.spine_align pureSum input_separated spine_inhabited spine_effectful
    relayInputSpine_effectful relayReply relayInput (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    _ _ leaf_pure leaf_prodCalls leaf_pure leaf_prodCalls h
  injection this with _ _ _ _ hrest
  injection hrest with _ _ _ harg _
  cases harg

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example.ExampleProofs
