module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTargetValid

/-! # Wax's validator accepts the all-`i32` `if` model (gap V)

This is about **Wax's own target validator** `Validate.checkModule` (rule T5), the check that
production `Pipeline.toOutput` runs on the resolved payload before writing bytes. It is not
about Core validity: `iMod_valid` (`IteCompileWat`) is Core validity of the decompiler's
**input** model and does not imply this. The proof does not use it.

The payload, body and tree code are R's (`IteResolve.Defs`, #9558): `itPayload`, `itBcode`
and `BTree.bcode32`. These hold for every tree triple (rotations included), with no depth
bound, and for both values of `cd` (custom descriptors on or off):
* `checkSeq_bcode32`: **the step of a tree**. From any checker state, a tree's code pushes one
  `i32`. The context only needs `i32` locals `0` and `1`, and `i32` matching itself. That
  makes it compositional: it holds under any label stack, so it covers blocks and branches.
* `checkInstr_if`: **the step of the `if`**. With the condition's `i32` on top, both branches
  are checked under the label `[i32]`, and the `if` leaves one `i32`.
* `checkBody_itBcode`: the function body is accepted.
* `checkModule_itPayload`: **the module verdict is `ok`** (V).
* `validate_itOutput`: production `Pipeline.validate` succeeds on R's output `itOutput c a b`,
  with no premise.
* `resolve_validate_itLowered`: production resolution of `itLowered c a b` (R's
  `resolve_itLowered_pipeline`) followed by validation succeeds, with output `itOutput c a b`.
* `toOutput_of_lower`: so production `Pipeline.toOutput` returns `itOutput c a b` on any module
  that lowers to `itLowered c a b`. Lowering itself is the premise (`Task.lowerIT`, I4).

**Not proved here:** the lowering premise, the writer and its Core read-back (W).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate

/-- **The step of a tree**: from any state, a tree's code pushes one `i32`. -/
theorem checkSeq_bcode32 (e : BTree) {C : Ctx} (s : St) (h0 : C.locals[0]? = some .i32)
    (h1 : C.locals[1]? = some .i32) (hs : C.sub .i32 .i32 = true) :
    checkSeq C s e.bcode32 = .ok (s.push [.i32]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTargetValid.checkSeq_bcode32 e s ⟨h0, h1, hs⟩

/-- **The step of the `if`**, from a state with the condition's `i32` on top. -/
theorem checkInstr_if {C : Ctx} (h0 : C.locals[0]? = some .i32)
    (h1 : C.locals[1]? = some .i32) (hs : C.sub .i32 .i32 = true) (a b : BTree) (s : St) :
    checkInstr C (s.push [.i32]) (.if () (some (.valType .i32)) a.bcode32 b.bcode32) =
      .ok (s.push [.i32]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTargetValid.checkInstr_if ⟨h0, h1, hs⟩ a b s

/-- **The body is accepted** with the two `i32` parameters as locals and result `i32`. -/
theorem checkBody_itBcode {C : Ctx} (hl : C.locals = #[.i32, .i32])
    (hr : C.returns = [.i32]) (hs : C.sub .i32 .i32 = true) (c a b : BTree) :
    checkBody C 2 (itBcode c a b) = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTargetValid.checkBody_itBcode hl hr hs c a b

/-- **Wax's validator accepts the payload**, with or without custom descriptors. -/
theorem checkModule_itPayload (c a b : BTree) (cd : Bool) :
    checkModule (itPayload c a b) cd = .ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTargetValid.checkModule_itPayload c a b cd

/-- **Production validation succeeds** on R's resolved output. -/
theorem validate_itOutput (cd : Bool) (c a b : BTree) :
    Pipeline.validate cd (itOutput c a b) = .ok () := by
  simp [Pipeline.validate, itOutput, checkModule_itPayload]

/-- **Resolve, then validate**: production resolution of the lowered model returns
`itOutput c a b`, and Wax's validator accepts it. -/
theorem resolve_validate_itLowered (po : Options) (cd : Bool) (c a b : BTree) :
    Resolve.module_ (Pipeline.resolveOptions po) (itLowered c a b) = .ok (itOutput c a b) ∧
      Pipeline.validate cd (itOutput c a b) = .ok () :=
  ⟨resolve_itLowered_pipeline po c a b, validate_itOutput cd c a b⟩

/-- **Production `toOutput`** on any module that lowers to the lowered model. -/
theorem toOutput_of_lower (po : Options) {m : Module Loc} {c a b : BTree}
    (h : Lower.lowerModule m (Pipeline.moduleOptions po) = .ok (itLowered c a b)) :
    Pipeline.toOutput po m = .ok (itOutput c a b) := by
  simp [Pipeline.toOutput, h, resolve_itLowered_pipeline, validate_itOutput, Except.mapError,
    bind, Except.bind, pure, Except.pure]

end Silmaril.Wasm.Wax.Full.Decompile.Param
