module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Example.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortCallExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample

open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem call_valid : callBody.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample.call_valid

/-- The continuation receives the box at the actual result path. Its
ordered context keeps the callable and a separate caller-owned frame. -/
theorem return_transfer (env : Env GF Scope) (r : Value) :
    TypeCtxIncl (external.interp env) (locals.interp env)
      (.hasty r.toExpr (packedBox ((signature.specializeResult site.selected).interp env).ty) ::
        residual.interp env)
      (demand.interp (env.extend (s := .val) r)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample.return_transfer env r

/-- The open caller supplies the argument box and separate frame. The
actual identity closure's ownership is derived from its jump body. -/
theorem identity_call_valid : identityCallBody.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample.identity_call_valid

theorem instantiated_call (k : Value) (p q : Location) (ambient selected : Lft) :
    (identityCallBody.subst (closing k p q ambient selected)).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample.instantiated_call k p q ambient selected

theorem offset_evaluates (k : Value) (p q : Location) (ambient selected : Lft) :
    let env : Env GF Scope := Substitution.environment (closing k p q ambient selected) Env.empty
    evalPath (site.args[0].interp env) = some (.lit (.loc (p.shift 2))) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample.offset_evaluates (GF := GF)
    k p q ambient selected

theorem identity_returns (k r : Value) :
    ControlStep (Expr.app identity.toExpr [(endCallCont k).toExpr, r.toExpr])
      (Expr.app (endCallCont k).toExpr [r.toExpr]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample.identity_returns k r

theorem end_call_before_target (k r : Value) :
    ControlStep (Expr.app (endCallCont k).toExpr [r.toExpr])
      (Expr.letIn .anon endLifetimeExpr (.app k.toExpr [r.toExpr])) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample.end_call_before_target k r

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample
