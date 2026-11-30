module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Thms

open Silmaril Isotope
open BrookesLetParIter BrookesLetParIter.Divergence
open LetIter.ProofRelevant.Semantics
open LetParIter

private abbrev U : SCType := .unit
private abbrev Γ : Ctx Unit SCType := .nil
private abbrev β : BoundCtx SCType 1 := .snoc .nil word
private abbrev δ : BoundCtx SCType 2 := .snoc β word

-- Both old slots can refer to one new slot.
private def contract : BoundCtx.Renaming δ β :=
  ⟨fun _ => 0, Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))⟩

private def older : Parallel.Derivation Instr Γ δ (.bv 1 : LetParIter.Tm Unit Instr 2) word :=
  .bv

example (x : Nat) : lower (Typing.rename contract older) PUnit.unit (PUnit.unit, x) =
    Lowered.returning x := by
  refine (lower_rename older contract PUnit.unit (PUnit.unit, x)).trans ?_
  exact congrArg Lowered.returning (get_pullBound contract (PUnit.unit, x) 1)

-- The feedback state is distinct from the captured word read by the case branches.
private def loop : LetParIter.Tm Unit Instr 1 :=
  .iter rfl (.bv 0)
    (.case LetParIter.hasCase
      (.inl LetParIter.hasCase (.op (.load true) .unit))
      (.inr LetParIter.hasCase (.bv 0))
      (.inl LetParIter.hasCase (.bv 2)))

private def concurrent : Parallel.Derivation Instr Γ β
    (.par (.op (.store false) (.bv 0)) loop) (product .unit word) :=
  .par (.op .bv)
    (.iter .bv (.case (A := word) (B := U) (.inl (.op .unit)) (.inr .bv) (.inl .bv)))

example (ρ : BoundDen β) (extra : Unit) :
    lower (Typing.lift (B := U) concurrent) PUnit.unit (ρ, extra) =
      lower concurrent PUnit.unit ρ :=
  lower_lift (X := U) concurrent PUnit.unit ρ extra

example (ρ : BoundDen β) (extra : Unit) (newest : Nat) :
    lower (Typing.underBinder (X := U) older) PUnit.unit ((ρ, extra), newest) =
      Lowered.returning (BoundDen.get ρ 0) :=
  lower_underBinder (X := U) older PUnit.unit ρ extra newest

private def twoSlots : Parallel.Derivation Instr Γ (.snoc (.snoc β .unit) word)
    (.pair (.bv 1) (.bv 0) : LetParIter.Tm Unit Instr 3) (product .unit word) :=
  .pair .bv .bv

example (ρ : BoundDen β) (extra : Nat) (middle : Unit) (newest : Nat) :
    lower (Typing.underTwoBinders (X := word) twoSlots) PUnit.unit (((ρ, extra), middle), newest) =
      lower twoSlots PUnit.unit ((ρ, middle), newest) :=
  lower_underTwoBinders (X := word) twoSlots PUnit.unit ρ extra middle newest
