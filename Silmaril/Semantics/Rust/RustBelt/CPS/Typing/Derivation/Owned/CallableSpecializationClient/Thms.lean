module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallableSpecializationClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationCallableSpecializationClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallableSpecializationClient

open Iris Lifetime Packed

/-- One bound argument from the caller and one from its captured environment. -/
theorem chosen_source (chosen : Vector Lft 1) :
    selection.environment (target.ambient ++ chosen) = #v[chosen[0], static] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallableSpecializationClient.chosen_source chosen

theorem binder_counts_differ : source.binders ≠ target.binders := by decide

theorem specialized : RecursiveCallable.Specializes [] [] source target :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallableSpecializationClient.specialized

theorem converted (p : Expr) (frame : Context) :
    ContextIncl [] [] ((p, .function (.recursiveCallable source)) :: frame)
      ((p, .function (.recursiveCallable target)) :: frame) :=
  .frame frame (.slot p (.function (.specializeRecursiveCallable specialized)))

variable {GF : BundledGFunctors} [TypeG GF]

theorem converted_interp (env : Environment) (p : Expr) (frame : Context) :
    TypeCtxIncl [] [] (Context.interp (GF := GF) env ((p, .function (.recursiveCallable source)) :: frame))
      (Context.interp env ((p, .function (.recursiveCallable target)) :: frame)) :=
  context_incl_interp [] [] env (fun _ mem => mem) (converted p frame)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallableSpecializationClient
