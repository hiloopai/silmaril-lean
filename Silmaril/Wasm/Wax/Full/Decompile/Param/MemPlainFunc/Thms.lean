module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemPlainFunc

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc

open Silmaril.Wasm.Wax.Full

/-- Project the plain payload once the function body projects to Core. -/
theorem project (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (body : List Target.BInstr)
    (code : Wasm.Expr) (h : Bridge.toCoreInstrs body = .ok code) :
    Bridge.toCoreModule (payload ms a body) =
      .ok (core ms a code, Bridge.Layout.plain (core ms a code)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFunc.project ms a body code h

/-- Recover and preserve the ordered memories while compiling the actual located function.
The premises describe only memory validity, the location-erased shape and the body stages. -/
theorem located (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (wax : Instr Loc)
    (symbolic : List Target.TInstr) (body : List Target.BInstr) (code : Wasm.Expr)
    (hv : ∀ mt ∈ ms, mt.Valid) (hl : Lowers ms a wax symbolic)
    (hr : Resolves ms symbolic body) (hb : Bridge.toCoreInstrs body = .ok code)
    (p : Module Loc) (hp : relocModule Loc.dummy p = ast ms a wax) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      o.payload = payload ms a body ∧ RoundTrip.compileCore p = .ok (core ms a code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFunc.located ms a wax symbolic body code hv hl hr hb p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc
