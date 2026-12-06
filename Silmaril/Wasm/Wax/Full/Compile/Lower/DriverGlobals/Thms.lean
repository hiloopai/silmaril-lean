module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.DriverGlobals.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.DriverGlobals

@[expose] public section

/-! # Owner and non-owner elaboration globals agree on modules of inert fields

`Lower.lowerModuleAll m opts` builds one `FieldCtx` `C` with `scopeImports := envOut.globals`,
runs the globals pass `pre ← lowerFields { C with globalsOnly := true } m { env := envOut }`,
then runs the second pass in `{ C with allDefined := pre.defined, allGlobals := pre.env.globals }`
from `{ env := envOut }`. A field is `Inert` when it is a type or function field.

* `lowerField_inert` and `lowerFieldsRec_inert`: for every `C` with `globalsOnly = true`, a
  successful globals pass over inert fields leaves `env` and `defined` unchanged;
* `rollingGlobals_driver_of_inert`: so, in the driver context, the owner-mode elaboration
  globals `rollingGlobals C.scopeImports C.selection pre.defined`
  (`FuncOwner.lowerField_func_owner`) equal the non-owner ones, `envOut.globals ++ later
  pre.env.globals` (`FuncOwner.lowerField_func_noOwner`). This discharges the `hglob` premise
  of `FuncOwner.lowerField_func_owner_dropProv` on the driver path.

**Claimed: the globals equality only.** `C` and `envOut` are parameters; the only assumption
is `C.scopeImports = envOut.globals`, which holds by construction. The driver still builds a
different `C` with owner scopes: `cfg := cfgOf (flattenSelected os.primary m)` against
`cfgOf flat`, `selection := os.primary` against `fun _ => none`, `run := os.topRun` against `0`,
and `envOut` from the primary run with `selection := os.primary` against `env0`. Those inputs
reach `Elab.run`, so nothing here says the elaborations agree. -/

namespace Silmaril.Wasm.Wax.Full.Lower.DriverGlobals

open Silmaril.Wasm.Wax.Full

theorem lowerField_inert (f : Located (ModuleField Loc)) (l : Loc) (d : ModuleField Loc)
    (hd : Inert d) (st st' : FieldState) (C : FieldCtx) (hg : C.globalsOnly = true)
    (h : lowerField f l d st C = .ok st') : st'.env = st.env ∧ st'.defined = st.defined :=
  Proofs.Wasm.Wax.Full.Compile.Lower.DriverGlobals.lowerField_inert
    f l d hd st st' C hg h

theorem lowerFieldsRec_inert (fs : List (Located (ModuleField Loc)))
    (hfs : ∀ f ∈ fs, Inert f.desc)
    (st st' : FieldState) (C : FieldCtx) (hg : C.globalsOnly = true)
    (h : lowerFieldsRec fs st C = .ok st') : st'.env = st.env ∧ st'.defined = st.defined :=
  Proofs.Wasm.Wax.Full.Compile.Lower.DriverGlobals.lowerFieldsRec_inert
    fs hfs st st' C hg h

theorem rollingGlobals_driver_of_inert (m : List (Located (ModuleField Loc)))
    (hm : ∀ f ∈ m, Inert f.desc) (C : FieldCtx) (E : Elab.ModuleEnv) (pre : FieldState)
    (hpre : lowerFields { C with globalsOnly := true } m { env := E } = .ok pre)
    (hscope : C.scopeImports = E.globals) :
    rollingGlobals C.scopeImports C.selection pre.defined =
      E.globals ++ pre.env.globals.filter fun (g, _, _) => !(E.globals.any (·.1 == g)) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.DriverGlobals.rollingGlobals_driver_of_inert
    m hm C E pre hpre hscope

end Silmaril.Wasm.Wax.Full.Lower.DriverGlobals
