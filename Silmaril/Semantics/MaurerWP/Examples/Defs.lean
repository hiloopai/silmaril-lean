module

public import Silmaril.Semantics.MaurerWP.Footprint.Defs

@[expose] public section

namespace Silmaril.Semantics.MaurerWP.Examples

/-- Increment or reset a counter. -/
inductive Op where
  | inc
  | reset
  deriving DecidableEq, Repr

def counter : Model Op Nat
  | .inc, n => some (n + 1)
  | .reset, _ => some 0

/-- Two required runs share the transition at counter value one. -/
def twice (high : Bool) : Request Op Nat :=
  let n := if high then 1 else 0
  ⟨[.inc, .inc], n, fun x => x = n + 2⟩

def smallCounter : Model Op Nat := finiteLeast counter twice [false, true]

/-- Even an exact endpoint can be reached by incompatible paths. -/
def roundTrip (_ : Unit) : Request Unit Bool := ⟨[(), ()], false, (· = false)⟩

def stay : Model Unit Bool := total (fun _ b => b)
def flip : Model Unit Bool := total (fun _ b => !b)

end Silmaril.Semantics.MaurerWP.Examples
