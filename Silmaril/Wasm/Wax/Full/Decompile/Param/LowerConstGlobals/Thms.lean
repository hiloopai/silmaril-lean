module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.DriverGlobals.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs

@[expose] public section

/-! # Same-input driver globals formulas on the decompiler templates

`constAst b` and `treeAst t e` consist of a type field and a function field, so both are
inert (`constAst_inert`, `treeAst_inert`). Instances of the generic
`Lower.DriverGlobals` theorems, in any `FieldCtx`:
* `lowerFields_globals_treeAst`: a successful globals pass on `treeAst t e` from
  `{ env := E }` leaves `defined = []` and the environment `E`;
* `constAst_driver_globals` and `treeAst_driver_globals`: given a successful globals pass
  `pre` from `{ env := E }` and `C.scopeImports = E.globals`, the owner-mode and non-owner
  elaboration globals formulas agree on that same `E`.

As in `Lower.DriverGlobals`, these compare the two formulas on one shared input environment.
They do not compare separately collected `envOut` values, and they do not show that the pass
succeeds. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Lower.DriverGlobals

theorem constAst_inert (b : BitVec 32) : ∀ f ∈ constAst b, Inert f.desc := by
  simp [constAst, Convert.L, Located.noLoc, Inert]
theorem constAst_driver_globals (b : BitVec 32) (C : Lower.FieldCtx) (E : Elab.ModuleEnv)
    (pre : Lower.FieldState)
    (hpre : Lower.lowerFields { C with globalsOnly := true } (constAst b) { env := E } = .ok pre)
    (hscope : C.scopeImports = E.globals) :
    Lower.rollingGlobals C.scopeImports C.selection pre.defined =
      E.globals ++ pre.env.globals.filter fun (g, _, _) => !(E.globals.any (·.1 == g)) :=
  rollingGlobals_driver_of_inert _ (constAst_inert b) C E pre hpre hscope
theorem treeAst_inert (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∀ f ∈ treeAst t e, Inert f.desc := by
  simp [treeAst, treeField, Convert.L, Located.noLoc, Inert]


theorem lowerFields_globals_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) (C : Lower.FieldCtx)
    (E : Elab.ModuleEnv) (pre : Lower.FieldState) (hg : C.globalsOnly = true)
    (h : Lower.lowerFields C (treeAst t e) { env := E } = .ok pre) :
    pre.defined = [] ∧ pre.env = E :=
  (lowerFieldsRec_inert _ (treeAst_inert t e) _ pre C hg h).symm

theorem treeAst_driver_globals (t : Silmaril.Wasm.IntType) (e : OpTree) (C : Lower.FieldCtx)
    (E : Elab.ModuleEnv) (pre : Lower.FieldState)
    (hpre : Lower.lowerFields { C with globalsOnly := true } (treeAst t e) { env := E } = .ok pre)
    (hscope : C.scopeImports = E.globals) :
    Lower.rollingGlobals C.scopeImports C.selection pre.defined =
      E.globals ++ pre.env.globals.filter fun (g, _, _) => !(E.globals.any (·.1 == g)) :=
  rollingGlobals_driver_of_inert _ (treeAst_inert t e) C E pre hpre hscope

end Silmaril.Wasm.Wax.Full.Decompile.Param
