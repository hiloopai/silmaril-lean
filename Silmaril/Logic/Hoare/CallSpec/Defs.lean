module

public import Silmaril.Semantics.CallSpec.Defs
public import Silmaril.Logic.Hoare.Implementation.Defs
public import Silmaril.Logic.Hoare.Implementation.Selection

/-! # Total functions as typed Hoare programs -/

@[expose] public section

namespace Silmaril.Logic.Hoare.CallSpec

open Typed Implementation

universe u v

/-- Arguments and results can include snapshots, traces or status codes. -/
abbrev functions := Program.of (fun (A : Type u) (B : Type v) => A → B)

/-- Exactly one returning observation. Reindex with `Selection.logic`
when a language is defined by evaluation into total functions. -/
abbrev execution : Execution functions.{u, v} where
  Input A := A
  Exit _ B := B
  eval f a := Fragment.Behavior.done (f a)

end Silmaril.Logic.Hoare.CallSpec
