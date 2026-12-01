module

public import Silmaril.Semantics.FunctionBag.Operations.Defs
public import Silmaril.Formats.Lemon.Runtime.Defs

/-! The fixed-capacity Lemon lifecycle's typed action imports. -/

@[expose] public section
namespace Silmaril.Formats.Lemon.Runtime.Actions

open Silmaril.Semantics.TrackA.Interaction (Signature)
open Silmaril.Semantics.FunctionBag

inductive Request (C A K S R T V : Type) where
  | reduce (context : C) (extra : A) (rule : R) (rhs : List (Entry K S V)) (lookahead : Input S T)
  | accept (context : C) (extra : A)
  | syntaxError (context : C) (extra : A) (lookahead : Input S T)
  | discardInput (context : C) (extra : A) (lookahead : Input S T)
  | overflow (context : C) (extra : A)
  | discard (context : C) (extra : Option A) (entry : Entry K S V)

def signature (C A K S R T V : Type) : Signature.{0, 0} where
  Request := Request C A K S R T V
  Response
    | .reduce .. => V
    | _ => Unit

abbrev Contract (C A K S R T V W O : Type) :=
  Operations.Contract (signature C A K S R T V) W (fun _ => O)

abbrev Receipt (C A K S R T V W O : Type) :=
  Operations.Receipt (signature C A K S R T V) W (fun _ => O)

variable {C A K S R T V W O : Type}

/-- Reuse the existing lifecycle's hook interface. At the contract level pass
`spec.allows`; at the execution level pass an action runner's public projection.
Local preconditions and progress remain obligations of the calling parser. -/
def handler (returns : Operations.Returns (signature C A K S R T V) W (fun _ => O)) :
    Handler C A K S R T V W O where
  reduce c a rule rhs look w value w' events := returns (.reduce c a rule rhs look) w value w' events
  accept c a w w' events := returns (.accept c a) w () w' events
  syntaxError c a look w w' events := returns (.syntaxError c a look) w () w' events
  discardInput c a look w w' events := returns (.discardInput c a look) w () w' events
  overflow c a w w' events := returns (.overflow c a) w () w' events
  discard c a entry w w' events := returns (.discard c a entry) w () w' events

end Silmaril.Formats.Lemon.Runtime.Actions
