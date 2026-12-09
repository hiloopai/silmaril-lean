module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclSection.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclSection

public section

/-! # The declaration check decides `DeclsOk`

* `checkConst_ok_iff`: in a context satisfying `Ctx.SubLaws`, `Ctx.RefUp`, `Ctx.NullLaws`
  and `Ctx.DescLaws`, the constant-expression check accepts exactly the `ConstOk`
  expressions. Constant instructions are in `fragF3` (`fragF3L_of_const`), where the body
  verdict is `BodyB` (`CompleteTry`'s `checkBody_ok_iff_bodyB`).
* `checkImport_ok_iff`: the import check decides `ImportOk`.
* `checkDecls_ok_iff_of_laws`: in a lawful context, `checkDecls` decides `DeclsOk`. A
  global initializer is checked in the context restricted to the globals before it; that
  record update keeps the laws (`subLaws_globals` and the three siblings).
* `checkDecls_ok_iff`: in a module context whose type section passes `checkTypes`,
  `checkDecls` decides `DeclsOk`. The laws are discharged from `checkTypes`.

The Bool leaves of `DeclsOk` are listed in `Defs`. This characterizes the declaration
check only: the module theorems (`checkModule_ok_iff_bodyB_noHint` and its siblings) are
unchanged and still state `checkDecls` as an executable condition. There is no fuel and no
size bound.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Restricting a context's globals keeps the subtyping laws. -/
theorem subLaws_globals {C : Ctx} (L : C.SubLaws) (gs : Array BGlobalType) :
    ({ C with globals := gs } : Ctx).SubLaws :=
  Proofs.Wasm.Wax.Full.Compile.Validate.subLaws_globals L gs

theorem refUp_globals {C : Ctx} (R : C.RefUp) (gs : Array BGlobalType) :
    ({ C with globals := gs } : Ctx).RefUp :=
  Proofs.Wasm.Wax.Full.Compile.Validate.refUp_globals R gs

theorem nullLaws_globals {C : Ctx} (N : C.NullLaws) (gs : Array BGlobalType) :
    ({ C with globals := gs } : Ctx).NullLaws :=
  Proofs.Wasm.Wax.Full.Compile.Validate.nullLaws_globals N gs

theorem descLaws_globals {C : Ctx} (D : C.DescLaws) (gs : Array BGlobalType) :
    ({ C with globals := gs } : Ctx).DescLaws :=
  Proofs.Wasm.Wax.Full.Compile.Validate.descLaws_globals D gs

/-- Constant expressions are in the soundness fragment `fragF3`. -/
theorem fragF3L_of_const {e : List BInstr} (h : e.all constInstr = true) : fragF3L e = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_const h

/-- **The constant-expression check decides `ConstOk`** in lawful contexts. -/
theorem checkConst_ok_iff {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    (D : C.DescLaws) {rs : List BValType} {e : List BInstr} :
    checkConst C rs e = .ok () ↔ ConstOk C rs e :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkConst_ok_iff L R N D

/-- The import check decides `ImportOk`. -/
theorem checkImport_ok_iff {C : Ctx} {d : ImportDesc} :
    checkImport C d = .ok () ↔ ImportOk C d :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkImport_ok_iff

/-- **The declaration check decides `DeclsOk`** in lawful contexts. -/
theorem checkDecls_ok_iff_of_laws {m : Module} {C : Ctx} (L : C.SubLaws) (R : C.RefUp)
    (N : C.NullLaws) (D : C.DescLaws) : checkDecls m C = .ok () ↔ DeclsOk m C :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkDecls_ok_iff_of_laws L R N D

/-- **The declaration check decides `DeclsOk`** in a module context, once the type
section is accepted. -/
theorem checkDecls_ok_iff {m : Module} {cd : Bool} (ht : checkTypes m.types = .ok ()) :
    checkDecls m (moduleCtx m cd) = .ok () ↔ DeclsOk m (moduleCtx m cd) :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkDecls_ok_iff ht

end Silmaril.Wasm.Wax.Full.Validate
