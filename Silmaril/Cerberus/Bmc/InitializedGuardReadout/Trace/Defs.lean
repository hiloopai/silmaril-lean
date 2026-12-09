module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Defs
public import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedGuardReadout

open Core Core.Dynamics CoreVariadic

variable {a : Type}

/-- The actual polarized occurrence and its environment before the action. -/
abbrev Visit (a : Type) := Occurrence Codec.wireModel a × Env

/-- Ordered selected occurrences with their lexical environments. -/
abbrev Trace (file : Program) (fuel : Nat) (results : ReadCells) :=
  CollectsWith (a := a) file fuel results (fun env o => (o, env))

/-- The actual pointer expression of a Core load/store, before erasing its type. -/
def pointerExpr {a : Type} (act : PolarizedAction Codec.wireModel a BaseType Sym) : Option ConcreteSelection.TypedPure :=
  match act with
  | .mk _ (.mk _ _ (.load _ pe _)) | .mk _ (.mk _ _ (.store _ _ pe _ _)) => some pe
  | _ => none

end Silmaril.Cerberus.Bmc.InitializedGuardReadout
