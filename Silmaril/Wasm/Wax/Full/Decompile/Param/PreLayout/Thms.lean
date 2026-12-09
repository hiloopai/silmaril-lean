module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPreLayout

/-! # The native printer's pre-layout passes are the identity, body by body

Before layout, `Wat.renderModule .plain m` refuses any `(@if …)`, then runs
`SugarExpand.expandChecked`, `Resolve.declareRefs` and `Aliases.expand`. This file shows those
passes leave a module unchanged. Facts about the body are kept apart from obligations on the
module header.

**Body facts** (`BodyFixed`, about the body alone):
* `bodyFixed_nil` and `bodyFixed_append`: `BodyFixed` holds for `[]` and is closed under `++`.
  The proof reuses the generic append lemmas for preorder, sugar expansion, the sugar check and
  alias expansion.
* `bodyFixed_of_forall`: so `BodyFixed` holds for any body whose instructions each satisfy it as
  singletons.
* It holds as a singleton for `local.get`, `local.set`, `local.tee`, `global.get`, every
  constant and every numeric binary operator.

**Header obligations** (about the shared single-function header alone, independent of the body):
* the type field has no `(@if …)`, passes the sugar check, is fixed by sugar expansion, has no
  imports, and is fixed by alias expansion under any alias definitions;
* the function's type use is fixed by alias expansion.

**Module** (`oneFuncLowered t body`, from the two parts): given `BodyFixed body`, the `(@if …)`
refusal does not fire (`noIf_oneFunc`), and each of the three passes returns the module
unchanged. `preLayout_oneFunc` composes the three.

**Two families.** `treeLowered t e` and `ctreeLowered t c` are `oneFuncLowered` at their bodies,
by `rfl`. Their bodies are `BodyFixed` for every operator tree and every constant tree
(`bodyFixed_tcode`, `bodyFixed_ctcode`), so the pre-layout stage is the identity on both.

**Scope.** This is the pre-layout seam only. It does not claim that the native printer's output
reads back (layout, lexing or `Source.module?`), and it says nothing about modules of other
shapes.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target

/-! ## Body facts -/

theorem bodyFixed_nil : BodyFixed [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_nil

theorem bodyFixed_append {a b : List TInstr} (ha : BodyFixed a) (hb : BodyFixed b) :
    BodyFixed (a ++ b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_append ha hb

theorem bodyFixed_of_forall (is : List TInstr) (h : ∀ i ∈ is, BodyFixed [i]) : BodyFixed is :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_of_forall is h

theorem bodyFixed_localGet (x : TIdx) : BodyFixed [.localGet x] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_localGet x

theorem bodyFixed_localSet (x : TIdx) : BodyFixed [.localSet x] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_localSet x

theorem bodyFixed_localTee (x : TIdx) : BodyFixed [.localTee x] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_localTee x

theorem bodyFixed_globalGet (x : TIdx) : BodyFixed [.globalGet x] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_globalGet x

theorem bodyFixed_const (k : TConst) : BodyFixed [.const k] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_const k

theorem bodyFixed_binOp (op : NumOp Target.IntBinOp Target.FloatBinOp) : BodyFixed [.binOp op] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_binOp op

/-! ## Header obligations -/

theorem typesField_noIf (t : Silmaril.Wasm.IntType) : Wat.hasIfAnnotation (typesField t) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.typesField_noIf t

theorem typesField_check (t : Silmaril.Wasm.IntType) :
    SugarExpand.check.checkField (typesField t) = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.typesField_check t

theorem typesField_sugar (t : Silmaril.Wasm.IntType) :
    SugarExpand.field (typesField t) = typesField t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.typesField_sugar t

theorem typesField_imports (t : Silmaril.Wasm.IntType) : Resolve.fieldImports (typesField t) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.typesField_imports t

theorem typesField_aliases (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    Aliases.field ds (typesField t) = .ok [typesField t] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.typesField_aliases t ds

theorem funcTypeUse_aliases (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    Aliases.typeUse ds (funcTypeUse t) = .ok (funcTypeUse t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.funcTypeUse_aliases t ds

/-! ## The module -/

theorem noIf_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr} (h : BodyFixed body) :
    (oneFuncLowered t body).fields.any Wat.hasIfAnnotation = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.noIf_oneFunc t h

theorem expandChecked_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : BodyFixed body) :
    SugarExpand.expandChecked (oneFuncLowered t body) = .ok (oneFuncLowered t body) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.expandChecked_oneFunc t h

theorem declareRefs_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : BodyFixed body) :
    Resolve.declareRefs (oneFuncLowered t body) = oneFuncLowered t body :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.declareRefs_oneFunc t h

theorem aliases_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr} (h : BodyFixed body) :
    Aliases.expand (oneFuncLowered t body) = .ok (oneFuncLowered t body) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.aliases_oneFunc t h

/-- The whole pre-layout stage of `renderModule .plain` is the identity. -/
theorem preLayout_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr} (h : BodyFixed body) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (oneFuncLowered t body)))) = .ok (oneFuncLowered t body) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.preLayout_oneFunc t h

/-! ## Two families -/

theorem treeLowered_eq_oneFunc (t : Silmaril.Wasm.IntType) (e : OpTree) :
    treeLowered t e = oneFuncLowered t (e.tcode t) := rfl

theorem ctreeLowered_eq_oneFunc (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ctreeLowered t c = oneFuncLowered t c.tcode := rfl

theorem bodyFixed_tcode (t : Silmaril.Wasm.IntType) (e : OpTree) : BodyFixed (e.tcode t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_tcode t e

theorem bodyFixed_ctcode {t : Silmaril.Wasm.IntType} (c : CTree t) : BodyFixed c.tcode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout.bodyFixed_ctcode c

theorem preLayout_treeLowered (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (do Aliases.expand (Resolve.declareRefs (← SugarExpand.expandChecked (treeLowered t e))))
      = .ok (treeLowered t e) :=
  preLayout_oneFunc t (bodyFixed_tcode t e)

theorem preLayout_ctreeLowered (t : Silmaril.Wasm.IntType) (c : CTree t) :
    (do Aliases.expand (Resolve.declareRefs (← SugarExpand.expandChecked (ctreeLowered t c))))
      = .ok (ctreeLowered t c) :=
  preLayout_oneFunc t (bodyFixed_ctcode c)

theorem noIf_treeLowered (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (treeLowered t e).fields.any Wat.hasIfAnnotation = false :=
  noIf_oneFunc t (bodyFixed_tcode t e)

theorem noIf_ctreeLowered (t : Silmaril.Wasm.IntType) (c : CTree t) :
    (ctreeLowered t c).fields.any Wat.hasIfAnnotation = false :=
  noIf_oneFunc t (bodyFixed_ctcode c)

end Silmaril.Wasm.Wax.Full.Decompile.Param
