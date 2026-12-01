module

public import Silmaril.Semantics.FunctionBag.Operations.Defs
public import Silmaril.Semantics.Tokens.Driver.Defs

/-! The typed export boundary used by a source or parser bag. -/

@[expose] public section
namespace Silmaril.Tokens.Driver

open Silmaril.Semantics.TrackA.Interaction (Signature)
open Silmaril.Semantics.FunctionBag

inductive Request (T : Type) where
  | next
  | push (token : Option (Located T))

def signature (T E F R : Type) : Signature.{0, 0} where
  Request := Request T
  Response
    | .next => PullResult T E R
    | .push _ => PushResult F R

variable {C T E F R SO PO Call : Type}

/-- The source and parser can expose different observations. Internal import
receipts are supplied independently by the runner. -/
def observation (SO PO : Type) : Request T → Type
  | .next => SO
  | .push _ => PO

abbrev BagRunner (C T E F R SO PO Call : Type) :=
  Operations.Runner (signature T E F R) C (observation SO PO) Call

/-- Project a source export to the existing C1 return relation.
The C1 source contract checks the represented cursor and read observations. -/
def BagRunner.next (run : BagRunner C T E F R SO PO Call) : Next C T E R SO :=
  Operations.Runner.project run .next

/-- Project a parser export to the existing C1 return relation.
The C1 parser contract checks the token grant, parser state and observations. -/
def BagRunner.push (run : BagRunner C T E F R SO PO Call) : Push C T F R PO :=
  fun token => Operations.Runner.project run (.push token)

/-- Lift a pair of call relations to a runner with no internal import calls.
An open bag instead supplies its own runner and retains call receipts there. -/
def BagRunner.ofReturns (next : Next C T E R SO) (push : Push C T F R PO) :
    BagRunner C T E F R SO PO Empty
  | .next => fun before reply after events calls => next before reply after events ∧ calls = []
  | .push token =>
    fun before reply after events calls => push token before reply after events ∧ calls = []

end Silmaril.Tokens.Driver
