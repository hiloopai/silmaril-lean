module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerDriver

@[expose] public section

/-! # Body-independent lowering-driver stages on the two-parameter `run` module

For every integer type `t` and **every** body `ws`, these stages of production
`Lower.lowerModuleAll` on `boundModuleAst t ws` either succeed outright or give the same result as
for the empty body. None of them inspects the function body:
* `expandSplices`, `Check.checkTypeNames`, `Check.checkModule`;
* `hasConditionalField`, `flattenConditionals`, `flattenSelected`;
* `collectEnv`, which gives the empty-body module's result;
* the custom-descriptor and compact-import checks, `checkFeatures`;
* `Reuse.sigsOf`, `funcRefsOf`, `Reuse.top`, `featureAnnotations`;
* the globals-only `lowerFields` pass (`lowerFields_globals_bound`). Production skips a function
  body when `globalsOnly` is set (`lowerField_func_globalsOnly`).

`boundModuleAst t ws` is the module shape of the parameter-write (`XTreeSource`/`PwResolve`) and
declared-local (`DFn`) subprofiles, and of the operator-tree template
(`treeAst t e = boundModuleAst t [e.wax]`).

**Not here.** These are driver stage facts only. The second field pass (elaboration and lowering
of the body), the post-pass scans of the lowered code, relocation and any `lowerModule` result
are not covered. They are the subject of a later reduction. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

variable (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))

theorem expandSplices_bound : expandSplices (boundModuleAst t ws) = .ok (boundModuleAst t ws) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.expandSplices_bound t ws

theorem checkTypeNames_bound : Check.checkTypeNames (boundModuleAst t ws) = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.checkTypeNames_bound t ws

theorem checkModule_bound : Check.checkModule (boundModuleAst t ws) = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.checkModule_bound t ws

theorem hasConditionalField_bound : hasConditionalField (boundModuleAst t ws) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.hasConditionalField_bound t ws

theorem flattenConditionals_bound :
    flattenConditionals (boundModuleAst t ws) = boundModuleAst t ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.flattenConditionals_bound t ws

theorem flattenSelected_bound (sel : Selection) :
    flattenSelected sel (boundModuleAst t ws) = boundModuleAst t ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.flattenSelected_bound t ws sel

theorem collectEnv_bound : collectEnv (boundModuleAst t ws) = collectEnv (boundModuleAst t []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.collectEnv_bound t ws

theorem declaresCustomDescriptors_bound : declaresCustomDescriptors (boundModuleAst t ws) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.declaresCustomDescriptors_bound t ws

theorem usesCustomDescriptors_bound : Check.usesCustomDescriptors (boundModuleAst t ws) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.usesCustomDescriptors_bound t ws

theorem checkFeatures_bound (cliOff enabled : Bool) :
    Check.checkFeatures (boundModuleAst t ws) (declaresCustomDescriptors (boundModuleAst t ws))
      cliOff enabled = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.checkFeatures_bound t ws cliOff enabled

theorem checkCompactImports_bound (features : List (Feature × Bool)) :
    DeclaredFeatures.checkCompactImports (boundModuleAst t ws) features = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.checkCompactImports_bound t ws features

theorem compactImportsOn_bound (c : Bool) :
    DeclaredFeatures.compactImportsOn (boundModuleAst t ws) c = c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.compactImportsOn_bound t ws c

theorem sigsOf_bound : Reuse.sigsOf (boundModuleAst t ws) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.sigsOf_bound t ws

theorem funcRefsOf_bound (cd : Bool) : funcRefsOf (boundModuleAst t ws) cd = [("f_0", "t_0", cd)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.funcRefsOf_bound t ws cd

theorem reuseTop_bound :
    Reuse.top (boundModuleAst t ws) [] = Reuse.top (boundModuleAst t []) [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.reuseTop_bound t ws

theorem featureAnnotations_bound :
    featureAnnotations (boundModuleAst t ws) = featureAnnotations (boundModuleAst t []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.featureAnnotations_bound t ws

theorem lowerField_func_globalsOnly (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Ident)
    (body body' : List (Instr Loc)) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (hg : C.globalsOnly = true) :
    lowerField f l (.func n typ sign (label, body) attrs) st C =
      lowerField f l (.func n typ sign (label, body') attrs) st C :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.lowerField_func_globalsOnly
    f l n typ sign label body body' attrs st C hg

theorem lowerFields_globals_bound (C : FieldCtx) (st : FieldState) :
    lowerFields { C with globalsOnly := true } (boundModuleAst t ws) st =
      lowerFields { C with globalsOnly := true } (boundModuleAst t []) st :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP.lowerFields_globals_bound t ws C st

end Silmaril.Wasm.Wax.Full.Decompile.Param
