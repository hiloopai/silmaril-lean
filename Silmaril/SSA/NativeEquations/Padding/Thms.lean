module

public import Silmaril.SSA.NativeEquations.Padding.Defs
import Silmaril.Proofs.SSA.NativeEquations.Padding

/-! # Removing redundant state from the same request on both sides -/

public section

namespace SSA.NativeEquations.Padding

variable {B E : Type} (X Y : E → Ty B) {Γ L : Ctx (sig X Y)} (f : E)

/-- Pure pairing commutes with each request after projection and repacking. -/
theorem square :
    Eqv (.case (step (Γ := Γ) X Y f) (.inl (.var .z)) (.inr (pad X Y f).up.wk₁))
      ((paddedStep X Y f).substTop (pad X Y f)) :=
  Proofs.square X Y f

/-- The initializer may have effects and the request may choose a new state. -/
theorem remove_unit (x : Var L (Y f)) (a : Tm (sig X Y) .imp Γ (X f)) :
    Rgn.Eqv (loopCFG x (.let_ a (pad X Y f).up) (paddedStep X Y f))
      (loopCFG x a (step X Y f)) :=
  (loopCFG_iff x).mpr (Eqv.unif a (pad X Y f) (step X Y f)
    (paddedStep X Y f) (square X Y f)).symm

open Silmaril.Isotope.LetIter.LocallyNameless

/-- One state input, one result exit, identical type codes and instructions.
Both theories identify the padded and unpadded feedback loops. -/
theorem native_agreement :
    letI := formers B
    letI := types X Y
    letI := effects E
    Rgn.Eqv (loopCFG (L := [Y f]) .z (.let_ (.var .z) (pad (Γ := [X f]) X Y f).up)
      (paddedStep X Y f)) (loopCFG .z (.var .z) (step X Y f)) ∧
    Equiv false (Silmaril.Isotope.Ctx.nil : Silmaril.Isotope.Ctx Empty (Ty B)) (.snoc .nil (X f))
      (RequestFeedback.padded f (.bv 0)) (RequestFeedback.loop f (.bv 0)) (Y f) :=
  letI := formers B
  letI := types X Y
  letI := effects E
  ⟨remove_unit X Y f .z (.var .z), RequestFeedback.remove_unit rfl .bv⟩

end SSA.NativeEquations.Padding
