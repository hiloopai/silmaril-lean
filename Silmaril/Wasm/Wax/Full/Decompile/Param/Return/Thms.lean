module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Return.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamReturn

@[expose] public section

/-! # A trailing `return` of a value: validation, fold and conversion

* `check_return_end`: production validation of a trailing `return`, from any stack ending in the
  returned value. With the function result `[nt]` as goal, it returns that goal, writes nothing
  and consumes no `BOT`s. That holds because the polymorphic state after `return`, on an empty
  stack, closes the goal with one `BOT` pad.
* `reifiesR_return`: a value `ReifiesW C ca nt ws xa pa wa` followed by `return`, in a function
  whose result is `[nt]`, decompiles as the statement `return wa` after the value's prefix `pa`.

**Scope.** The body ends at the `return`: no dead code follows it, and the body does not fall
through. These are decompiler claims about production validation, the fold and conversion. They
are not semantic, text or byte claims. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile

/-- **Validation of a trailing `return`.** -/
theorem check_return_end (C : Context) (S : List CValType) (nt : Silmaril.Wasm.NumType)
    (hr : C.return_ = some [Ty.num nt]) :
    checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false (some [Ty.num nt]) [.return_] =
      some ([Ty.num nt], [], 0) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReturnP.check_return_end C S nt hr

/-- **A trailing `return` of a value decompiles as `return w`.** -/
theorem reifiesR_return {C : Context} {ca : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Loc)}
    {wa : Wax.Full.Instr Loc}
    (hr : C.return_ = some [Ty.num nt]) (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesR C (ca ++ [.return_]) nt ws (.node (Fold.head .return_) 0 [xa] []) pa
      (returnWax wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReturnP.reifiesR_return hr ha

end Silmaril.Wasm.Wax.Full.Decompile.Param
