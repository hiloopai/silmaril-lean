module

public import Silmaril.Calculi.ForspMetaTree.Defs
public import Silmaril.Calculi.ForspMeta.Examples
public import Silmaril.Calculi.ForspMeta.Choice

/-! # Finite host observations of the unbounded interpreter -/

@[expose] public section
namespace Silmaril.Calculi.ForspMetaTree.Demo
open Forsp

/-- A completed guest result, or `none` if the host has not yet returned. -/
def reference (fuel : Nat) (text : String) :
    Except ForspSyntax.ReadError (Option ForspSyntax.FileResult) :=
  ForspSyntax.evalFile {} ForspSyntax.reference (fun body input =>
    ForspMeta.decode (runHost Reference.rules Reference.handler fuel
      (Reference.start body input))) text

/-- Enumerate replies from the guest relation. An unanswered request has
no successors. A path still running at the host limit contributes `none`. -/
def choices (fuel : Nat) (enabled : Bool) : List (Option (ListResult String Nat Unit Nat)) :=
  let t := interact ForspMeta.rules fuel (.more (start ForspMeta.Choice.program))
  (ForspMeta.collect ForspMeta.Choice.lang (ForspMeta.Choice.replies enabled) t).map ForspMeta.decode

end Silmaril.Calculi.ForspMetaTree.Demo
