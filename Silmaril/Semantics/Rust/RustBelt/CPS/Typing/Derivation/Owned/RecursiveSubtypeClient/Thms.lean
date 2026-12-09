module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.RecursiveSubtypeClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationRecursiveSubtypeClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient

open Iris Lifetime Packed

theorem dataSubtype :
    CoreSubtype [(short, [static])] []
      (.recursive (dataBody static) (dataGuard static)) (.recursive (dataBody short) (dataGuard short)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient.dataSubtype

theorem dataBodiesDistinct : dataBody static ≠ dataBody short :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient.dataBodiesDistinct

theorem uniqueSelfRejected (κ κ' : Lft) :
    ¬ RecursiveBody.Subtype [] [] .positive (.unique κ .self) (.unique κ' .self) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient.uniqueSelfRejected κ κ'

theorem callableSubtype :
    FunctionSubtype [] [] (.recursiveCallable sourceSignature) (.recursiveCallable targetSignature) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient.callableSubtype

theorem callableContext (p : Expr) (frame : Context) :
    ContextIncl [] [] ((p, .function (.recursiveCallable sourceSignature)) :: frame)
      ((p, .function (.recursiveCallable targetSignature)) :: frame) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient.callableContext p frame

variable {GF : BundledGFunctors} [TypeG GF]

theorem dataPackedSubtype :
    subtype [] [(short, [static])] ((dataBody static).fixed (GF := GF) (dataGuard static))
      ((dataBody short).fixed (dataGuard short)) :=
  core_subtype_interp (GF := GF) [] [(short, [static])] (fun _ mem => mem)
    (a := .recursive (dataBody static) (dataGuard static))
    (b := .recursive (dataBody short) (dataGuard short)) dataSubtype

theorem callablePackedSubtype :
    subtype [] [] (sourceSignature.interp (GF := GF)) targetSignature.interp :=
  recursive_callable_subtype_interp (n := 1) [] [] (fun _ mem => mem) callableSubtype

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient
