module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallWat

@[expose] public section

/-! # WAT read-back of a typed multi-function family that reads and writes declared locals

`LCFn` functions read and write their declared locals (and parameters) and call other
functions, all at one integer width per function. This is an instance of #9928's `MultiFnWat`
seam that actually accesses declared locals. #9928's `KTree` instance only allows them.

**Results:**
* **The interface** (`mBody_lcfn`). `f.toM` satisfies `MBody nf` with Core code `lcCode f`
  whenever its calls are below `nf ≤ 2 ^ 32` (`2 + nl < 2 ^ 32` is the field `LCFn.bounded`).
  No width premise remains:
  * every line fits the printer's margin;
  * the read is a structural cursor on `Source.expr?`'s own budget, with no caller fuel.
* **The read-back** (`textCore_renderModule_lcFns`). Production `Wat.renderModule .plain`
  succeeds on `multiLowered (lcFns fs)`, and production `CoreWat.textCore` reads its text as
  exactly `lcMod fs`. That module has the two types, function `i` with `nl` locals of its width
  and body `lcCode f`, and the exports in order.
* **Typed form** (`textCore_renderModule_lcFns_typed`). The premise is `lcCallsOk fs`: every
  call targets an existing function of the caller's width. Local reads and writes are same-width
  by construction. This premise is stronger than the read-back needs (`callsBelow_of_lcCallsOk`).

**Premises:**
* `fs.length < 2 ^ 32`;
* every export name under `2 ^ 32` UTF-8 bytes;
* calls below `fs.length`.

**Not claimed:**
* the resolver invariant and production resolution of this family (92b95e05's
  `Param/LCallResolve` / `LCallValid`, which import the shared `LCall/Defs`);
* that `lcMod fs` validates (the validator lane);
* elaboration, or production lowering to `multiLowered (lcFns fs)`;
* `compileWat`, the binary/name writer, structured (`block`/`if`) bodies, and arbitrary text.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallWat

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **`LCFn` bodies satisfy the `MultiFnWat` interface**, with Core code `lcCode f`. -/
theorem mBody_lcfn (nf : Nat) (f : LCFn) (hnf : nf ≤ 2 ^ 32) (hc : f.callsBelow nf = true) :
    MBody nf f.toM (lcCode f) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallWat.mBody_lcfn nf f hnf hc

/-- **The read-back**: Wax's native printer succeeds on `multiLowered (lcFns fs)`, and production
`CoreWat.textCore` reads its text as exactly `lcMod fs`. -/
theorem textCore_renderModule_lcFns (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) :
    ∃ txt, Wat.renderModule .plain (multiLowered (lcFns fs)) = .ok txt ∧
      CoreWat.textCore txt = some (lcMod fs) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallWat.textCore_renderModule_lc fs hlen hn hc

/-- Typed calls imply that every call is below the number of functions. -/
theorem callsBelow_of_lcCallsOk (fs : List (String × LCFn)) (h : lcCallsOk fs = true) :
    ∀ p ∈ fs, p.2.callsBelow fs.length = true :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallWat.callsBelow_of_lcCallsOk fs h

/-- **The read-back, typed form**: under `lcCallsOk fs`. -/
theorem textCore_renderModule_lcFns_typed (fs : List (String × LCFn))
    (hlen : fs.length < 2 ^ 32) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hok : lcCallsOk fs = true) :
    ∃ txt, Wat.renderModule .plain (multiLowered (lcFns fs)) = .ok txt ∧
      CoreWat.textCore txt = some (lcMod fs) :=
  textCore_renderModule_lcFns fs hlen hn (callsBelow_of_lcCallsOk fs hok)

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallWat
