module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.FuncOwner

@[expose] public section

/-! # Owner scopes on a function with no statement-level conditional

In the second pass (`globalsOnly = false`), production `Lower.lowerField` on a `.func` field
equals `funcStep`, a single symbolic `Elab.run` of the body:

* `lowerField_func_owner`: with owner scopes (`C.opts.owners = some os`), when
  `body.flatMap Conditions.instrItems = []`. The `items.isEmpty` branch is taken, so there is
  no per-run replay. `runRemaps` stays empty, so `sideRemap` is constantly `none`;
* `lowerField_func_noOwner`: without owner scopes, for every body.

**What still differs by owner mode**, for the same `FieldCtx`:
1. the globals the body is elaborated in. With owner scopes they are
   `rollingGlobals C.scopeImports C.selection C.allDefined`; without them, `st.env.globals`
   followed by the later `C.allGlobals`. So the symbolic `Elab.run` result can differ;
2. the provenance piece `.func C.run (stmtNodes ownerRun …)`: `os.ownerRun` against
   `fun _ _ => none`. `stmtNodes` is `partial`, so the two are not related here.

`funcStep_dropProv` and `lowerField_func_owner_dropProv` show these are the only differences:
when the globals agree, the results are equal once `prov` is cleared.

**Not covered:** the `FieldCtx` itself, which `lowerModuleAll` builds differently by owner mode
(`cfg`, `selection`, `scopeImports`, `run`, the primary run's environment); other fields (global
initializers, conditional fields' `ownerGlobals`); and whether `Elab.run`, `lowerFuncWith` or
`guardedExportFields` succeed. -/

namespace Silmaril.Wasm.Wax.Full.Lower.FuncOwner

open Silmaril.Wasm.Wax.Full

theorem lowerField_func_owner (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Label)
    (body : List (Instr Loc)) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (os : OwnerScopes) (hown : C.opts.owners = some os) (hg : C.globalsOnly = false)
    (hi : body.flatMap Conditions.instrItems = []) :
    lowerField f l (.func n typ sign (label, body) attrs) st C =
      funcStep f n typ sign label body attrs st C
        (rollingGlobals C.scopeImports C.selection C.allDefined) os.ownerRun :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FuncOwner.lowerField_func_owner
    f l n typ sign label body attrs st C os hown hg hi

theorem lowerField_func_noOwner (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Label)
    (body : List (Instr Loc)) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false) :
    lowerField f l (.func n typ sign (label, body) attrs) st C =
      funcStep f n typ sign label body attrs st C
        (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
        (fun _ _ => none) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FuncOwner.lowerField_func_noOwner
    f l n typ sign label body attrs st C hown hg

/-- Clearing the provenance, `funcStep` does not depend on `ownerRun`. -/
theorem funcStep_dropProv (f : Located (ModuleField Loc)) (n : Ident) (typ : Option Ident)
    (sign : Option FuncType) (label : Option Label) (body : List (Instr Loc))
    (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (globals : List (String × Bool × ValType)) (r r' : Loc → Bool → Option Nat) :
    (funcStep f n typ sign label body attrs st C globals r).map ({ · with prov := [] }) =
      (funcStep f n typ sign label body attrs st C globals r').map ({ · with prov := [] }) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FuncOwner.funcStep_dropProv
    f n typ sign label body attrs st C globals r r'

theorem lowerField_func_owner_dropProv (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Label)
    (body : List (Instr Loc)) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (os : OwnerScopes) (hown : C.opts.owners = some os) (hg : C.globalsOnly = false)
    (hi : body.flatMap Conditions.instrItems = [])
    (hglob : rollingGlobals C.scopeImports C.selection C.allDefined =
      st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g))) :
    (lowerField f l (.func n typ sign (label, body) attrs) st C).map ({ · with prov := [] }) =
      (lowerField f l (.func n typ sign (label, body) attrs) st
        { C with opts := { C.opts with owners := none } }).map ({ · with prov := [] }) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FuncOwner.lowerField_func_owner_dropProv
    f l n typ sign label body attrs st C os hown hg hi hglob

end Silmaril.Wasm.Wax.Full.Lower.FuncOwner
