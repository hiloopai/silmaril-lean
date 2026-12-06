module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms

@[expose] public section

/-! # Proofs: body-independent lowering-driver stages on the two-parameter `run` module

Every stage below holds for `boundModuleAst t ws` with the body `ws` arbitrary. The proofs reduce
production definitions with `ws` left abstract, so none of these stages inspects the body.

* `expandSplices_bound`, `checkTypeNames_bound`, `checkModule_bound`.
* `hasConditionalField_bound`, `flattenConditionals_bound`, `flattenSelected_bound`.
* `collectEnv_bound`: the result equals the empty-body module's.
* `declaresCustomDescriptors_bound`, `usesCustomDescriptors_bound`, `checkFeatures_bound`,
  `checkCompactImports_bound`, `compactImportsOn_bound`.
* `sigsOf_bound`, `funcRefsOf_bound`, `reuseTop_bound`, `featureAnnotations_bound`.
* `lowerField_func_globalsOnly` and `lowerFields_globals_bound`: in the globals-only pass, a
  function field's lowering does not depend on its body.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower

theorem localName_zero' : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one' : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

variable (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))

theorem expandSplices_bound : expandSplices (boundModuleAst t ws) = .ok (boundModuleAst t ws) := by
  cases t <;> with_unfolding_all rfl

theorem checkTypeNames_bound : Check.checkTypeNames (boundModuleAst t ws) = .ok () := by
  cases t <;>
  simp [Check.checkTypeNames, boundModuleAst, typeName_zero, funcName_zero, localName_zero',
    localName_one', Check.reservedTypeNames, Convert.L, Convert.ident, Convert.stringAttr,
    Located.noLoc] <;>
  with_unfolding_all rfl

theorem checkModule_bound : Check.checkModule (boundModuleAst t ws) = .ok () := by
  unfold Check.checkModule
  rw [checkTypeNames_bound]
  cases t <;> simp only [boundModuleAst, typeName_zero, funcName_zero, localName_zero',
    localName_one'] <;> with_unfolding_all rfl

theorem hasConditionalField_bound : hasConditionalField (boundModuleAst t ws) = false := rfl

theorem flattenConditionals_bound :
    flattenConditionals (boundModuleAst t ws) = boundModuleAst t ws :=
  flattenConditionals_of_hasConditionalField (hasConditionalField_bound t ws)

theorem flattenSelected_bound (sel : Selection) :
    flattenSelected sel (boundModuleAst t ws) = boundModuleAst t ws :=
  flattenSelected_of_hasConditionalField sel (hasConditionalField_bound t ws)

theorem collectEnv_bound : collectEnv (boundModuleAst t ws) = collectEnv (boundModuleAst t []) := by
  cases t <;> simp only [boundModuleAst, typeName_zero, funcName_zero, localName_zero',
    localName_one'] <;> with_unfolding_all rfl

theorem declaresCustomDescriptors_bound :
    declaresCustomDescriptors (boundModuleAst t ws) = false := by
  cases t <;> with_unfolding_all rfl

theorem usesCustomDescriptors_bound :
    Check.usesCustomDescriptors (boundModuleAst t ws) = false := by
  cases t <;> with_unfolding_all rfl

theorem checkFeatures_bound (cliOff enabled : Bool) :
    Check.checkFeatures (boundModuleAst t ws) (declaresCustomDescriptors (boundModuleAst t ws))
      cliOff enabled = .ok () := by
  cases t <;> simp [Check.checkFeatures] <;> with_unfolding_all rfl

theorem checkCompactImports_bound (features : List (Feature × Bool)) :
    DeclaredFeatures.checkCompactImports (boundModuleAst t ws) features = .ok () := by
  cases t <;> with_unfolding_all rfl

theorem compactImportsOn_bound (c : Bool) :
    DeclaredFeatures.compactImportsOn (boundModuleAst t ws) c = c := by
  cases t <;> with_unfolding_all cases c <;> rfl

theorem sigsOf_bound : Reuse.sigsOf (boundModuleAst t ws) = [] := by
  cases t <;> with_unfolding_all rfl

theorem funcRefsOf_bound (cd : Bool) :
    funcRefsOf (boundModuleAst t ws) cd = [("f_0", "t_0", cd)] := by
  cases t <;> simp only [boundModuleAst, typeName_zero, funcName_zero] <;> with_unfolding_all rfl

theorem reuseTop_bound :
    Reuse.top (boundModuleAst t ws) [] = Reuse.top (boundModuleAst t []) [] := by
  cases t <;> with_unfolding_all rfl

theorem featureAnnotations_bound :
    featureAnnotations (boundModuleAst t ws) = featureAnnotations (boundModuleAst t []) := by
  cases t <;> with_unfolding_all rfl

theorem lowerField_func_globalsOnly (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Ident)
    (body body' : List (Instr Loc)) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (hg : C.globalsOnly = true) :
    lowerField f l (.func n typ sign (label, body) attrs) st C =
      lowerField f l (.func n typ sign (label, body') attrs) st C := by
  rw [lowerField, lowerField]
  rw [hg]
  dsimp only
  simp

theorem lowerFields_globals_bound (C : FieldCtx) (st : FieldState) :
    lowerFields { C with globalsOnly := true } (boundModuleAst t ws) st =
      lowerFields { C with globalsOnly := true } (boundModuleAst t []) st := by
  simp only [lowerFields, boundModuleAst, lowerFieldsRec, bind_pure]
  congr 1
  funext st1
  rw [Convert.L, Convert.L, Located.noLoc, Located.noLoc, lowerLocatedRec, lowerLocatedRec]
  exact lowerField_func_globalsOnly _ _ _ _ _ _ _ _ _ _ _ rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP
