module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeValid

@[expose] public section

/-! # Wax's validator accepts the nested `STree` payload (V for `STree`)

This is about **Wax's own target validator** `Validate.checkModule` (rule T5), the check that
production `Pipeline.toOutput` runs on the resolved payload before writing bytes. It is not about
Core validity.

The payload is the resolved output's: `(STreeWriter.stOut e).payload`, which is
`OneFuncWriter.oneFuncPayload (stBcode e)` (`STreeResolve`, #9782, gives that `Resolve.module_`
produces exactly `stOut e`). The tree model is the shared `Param/STree/Defs`. Each statement
holds for **every** `STree` (nested value blocks and value `if`s, rotations included), for both
values of `cd` (custom descriptors on or off), with **no fuel, depth bound or premise**:
* `checkSeq_stBcode`: **the step of a tree**. From any checker state, a tree's code pushes one
  `i32`. The context needs only `i32` locals `0` and `1`, and `i32` matching itself. It holds
  under any label stack, which is what covers nested blocks and `if` branches. It generalizes
  #9560's `checkSeq_bcode32`/`checkInstr_if` by structural induction on `STree`.
* `checkBody_stBcode`: the function body is accepted.
* `checkModule_stPayload`: **the module verdict is `ok`**.
* `validate_stOut`: production `Pipeline.validate` succeeds on `stOut e`.
* `resolve_validate_stLowered`: production resolution of `oneFuncLowered .i32 (stTcode e)`
  returns `stOut e`, and the validator accepts it.
* `toOutput_of_lower_st`: production `Pipeline.toOutput` returns `stOut e` on any module that
  lowers to `oneFuncLowered .i32 (stTcode e)`. Lowering is the premise.

The declarations and the type section do not depend on the body; they are decided once, in the
kernel, on a fixed instance. **Not here:** lowering and the writer. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate
open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter

/-- **The step of a tree**: from any state, a tree's code pushes one `i32`. -/
theorem checkSeq_stBcode (e : STree) {C : Ctx} (s : St) (h0 : C.locals[0]? = some .i32)
    (h1 : C.locals[1]? = some .i32) (hs : C.sub .i32 .i32 = true) :
    checkSeq C s (stBcode e) = .ok (s.push [.i32]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeValidP.checkSeq_st e s ⟨h0, h1, hs⟩

/-- **The body is accepted** with the two `i32` parameters as locals and result `i32`. -/
theorem checkBody_stBcode {C : Ctx} (hl : C.locals = #[.i32, .i32]) (hr : C.returns = [.i32])
    (hs : C.sub .i32 .i32 = true) (e : STree) : checkBody C 2 (stBcode e) = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeValidP.checkBody_st hl hr hs e

/-- **Wax's validator accepts the payload**, with or without custom descriptors. -/
theorem checkModule_stPayload (e : STree) (cd : Bool) :
    checkModule (stOut e).payload cd = .ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeValidP.checkModule_st e cd

/-- **Production validation succeeds** on the resolved output. -/
theorem validate_stOut (cd : Bool) (e : STree) : Pipeline.validate cd (stOut e) = .ok () := by
  simp [Pipeline.validate, checkModule_stPayload]

/-- **Resolve, then validate**: production resolution returns `stOut e`, and Wax's validator
accepts it. -/
theorem resolve_validate_stLowered (po : Options) (cd : Bool) (e : STree) :
    Resolve.module_ (Pipeline.resolveOptions po) (oneFuncLowered .i32 (stTcode e)) =
      .ok (stOut e) ∧ Pipeline.validate cd (stOut e) = .ok () :=
  ⟨resolve_stLowered _ e, validate_stOut cd e⟩

/-- **Production `toOutput`** on any module that lowers to the lowered `STree` module. -/
theorem toOutput_of_lower_st (po : Options) {m : Module Loc} {e : STree}
    (h : Lower.lowerModule m (Pipeline.moduleOptions po) = .ok (oneFuncLowered .i32 (stTcode e))) :
    Pipeline.toOutput po m = .ok (stOut e) := by
  simp [Pipeline.toOutput, h, resolve_stLowered, validate_stOut, Except.mapError, bind,
    Except.bind, pure, Except.pure]

end Silmaril.Wasm.Wax.Full.Decompile.Param
