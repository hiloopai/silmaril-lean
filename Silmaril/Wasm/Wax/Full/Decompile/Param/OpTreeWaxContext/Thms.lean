module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext

/-! # The field passes and contexts of `Source.module?` on Wax's rendering of an operator tree

Each step of the production `Source.module?` on the identifier-form document `waxTree t e`,
stated on its own:
* **Fields** (`moduleFields_waxTree`): `moduleFields?` returns the two bare fields
  `waxFields t e`: the type field, then the function field.
* **The type field** (`field_type`): under any context, `Source.field?` reads
  `(type $t_0 (func (param T T) (result T)))` as the type `funcRec (treeFT t)`, with context
  `typeCtx t` and no uses.
* **The provisional context** (`provisional_eq`): the context `module?` assembles from the field
  hints and the implicit types they require is `passCtx t`. The function field's hint is the
  name `f_0`, with no signature hints.
* **The function field in that context** (`field_func_passCtx`): the four context premises of
  `field_waxField` hold for `passCtx t`.
* **Both passes** (`fields_passCtx`): `mapCertified (field? (passCtx t))` on the two fields
  gives `passOuts t e`.
* **The refined context** (`refined_eq`): the context `module?` assembles from those outputs and
  their uses is `passCtx t` again. So the second pass is the first, and `module?`'s fixed-point
  equation holds.
* **The final checks** (`passCtx_ok`, `ordered_passOuts`, `startCount_passOuts`): `passCtx t` is
  well formed, and the declarations are in import order with at most one start.

This file states no `module?`, `parseSupported?` or text read-back result. Identifier-form text,
not canonical Core WAT; text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding

/-- `moduleFields?` returns the two bare fields. -/
theorem moduleFields_waxTree (t : IntType) (e : OpTree) :
    (Source.moduleFields? (waxTree t e)).map Subtype.val = some (waxFields t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.moduleFields_waxTree t e

/-- **The type field**, under any context. -/
theorem field_type (I : IdCtx) (t : IntType) :
    (Source.field? I (waxTypeTree t)).map Subtype.val =
      some ([.type (funcRec (treeFT t))], typeCtx t, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.field_type I t

/-- **The provisional context** `module?` assembles from the field hints is `passCtx t`. -/
theorem provisional_eq (t : IntType) (e : OpTree) :
    IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (waxFields t e).flatMap Source.rawTypeNames }) (waxFields t e)).map
          Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (waxFields t e).flatMap Source.rawTypeNames }) (waxFields t e)).map
          Prod.fst)).typedefs
        ((List.map (Source.fieldHintAt
          { types := (waxFields t e).flatMap Source.rawTypeNames }) (waxFields t e)).flatMap
            Prod.snd)) = passCtx t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.provisional_eq t e

/-- **The function field** in `passCtx t`: the premises of `field_waxField` hold there. -/
theorem field_func_passCtx (t : IntType) (e : OpTree) :
    (Source.field? (passCtx t) (listOf (waxFuncHead t ++ waxBody t e))).map Subtype.val =
      some (funcDecls t e, { funcs := [some "f_0"] }, []) :=
  field_waxField (passCtx t) [] t e rfl rfl rfl
    (Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.passCtx_locals_ok t)

/-- **Both passes**: `field?` in `passCtx t` on the two fields gives `passOuts t e`. -/
theorem fields_passCtx (t : IntType) (e : OpTree) :
    (Source.mapCertified (Source.field? (passCtx t)) (waxFields t e)).map Subtype.val =
      some (passOuts t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.fields_val _ t e rfl

/-- **The refined context** assembled from the outputs is `passCtx t` again. -/
theorem refined_eq (t : IntType) (e : OpTree) :
    IdCtx.concat ((passOuts t e).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((passOuts t e).map (·.2.1))).typedefs
        ((passOuts t e).flatMap (·.2.2))) = passCtx t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.refined_eq t e

/-- `passCtx t` is well formed. -/
theorem passCtx_ok (t : IntType) : (passCtx t).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.passCtx_ok t

/-- The declarations are in import order. -/
theorem ordered_passOuts (t : IntType) (e : OpTree) :
    Source.orderedAfter false ((passOuts t e).flatMap (·.1)) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.ordered_passOuts t e

/-- At most one start declaration (there is none). -/
theorem startCount_passOuts (t : IntType) (e : OpTree) :
    startCount ((passOuts t e).flatMap (·.1)) ≤ 1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.startCount_passOuts t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
