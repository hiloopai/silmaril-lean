module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Validation.Types
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemPlainLower

@[expose] public section

/-! # One plain memory field: production lowering, resolve and Core projection

The compile side of the round trip for a plain defined memory. It continues `MemPlain`, which
proves the source side (render, lex, parse).

* **Lowering** (`lowerModule_memAstAt`): production `Lower.lowerModule` of the located module
  `memAstAt x a lo hi l0 l1` returns `memLowered x a lo hi`, for every name, address type, limits
  and pair of locations. The premise is that production's own limits check `Check.checkMemory`
  accepts the limits. That is a property of the limits, not fuel.
* **Compile** (`compileCore_memAstAt`): lowering, then `Resolve.module_ {}` and the Core
  projection `Bridge.toCoreModule` (production `RoundTrip.compileCore`), return the Core module
  with the one memory `memCore a lo hi`.
* **Locations** (`memAstAt_of_reloc`): every module equal to `[memTarget x a lo hi]` up to
  locations is `memAstAt x a lo hi l0 l1` for some `l0`, `l1`.
* **Validity** (`checkMemory_of_valid`): the limits check accepts the limits `Convert` writes for
  every valid Core memory type, i.e. `MemoryType.Valid` (Core's `Mem_ok`).
* **For `memPlainMod mt`** (`compileCore_memPlain`): under `mt.Valid`, every module equal to
  `[memPlainTarget mt]` up to locations compiles to `memPlainMod mt`. Composed with
  `MemPlain.parseString_render_memPlain`, render, then `parseString`, then `compileCore` return
  `memPlainMod mt` (`render_parse_compile_memPlain`).

The only premise is `mt.Valid`. No result here has a fuel argument or premise, and none goes
through the `Elab`/`Lower` instruction dispatchers: the module has no instructions.

**Not covered here.** Each of the following stays open; none is claimed:
* the decompile equation `Convert.decompile (memPlainMod mt) = .ok [memPlainTarget mt]`, which
  runs input validation;
* the composed `RoundTrip.pipeline` fixed point, `BytesClosed` and the byte round trip;
* the converse, that production rejects invalid limits (only evaluated in the tests);
* exported or imported memories, data segments, memory instructions, shared memories and
  custom page sizes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm.Wax.Full

/-- **Production lowering** of the located one-memory module. -/
theorem lowerModule_memAstAt (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (l0 l1 : Loc) (h : Lower.Check.checkMemory a (some (lo, hi)) none false = .ok ()) :
    Lower.lowerModule (memAstAt x a lo hi l0 l1) = .ok (memLowered x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower.lowerModule_eq x a lo hi l0 l1 h

/-- **Production compile** (lower, resolve, Core projection) of the located module. -/
theorem compileCore_memAstAt (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (l0 l1 : Loc) (h : Lower.Check.checkMemory a (some (lo, hi)) none false = .ok ()) :
    RoundTrip.compileCore (memAstAt x a lo hi l0 l1) = .ok { memories := [memCore a lo hi] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower.compileCore_eq x a lo hi l0 l1 h

/-- Every module equal to the memory field up to locations is located `memAstAt`. -/
theorem memAstAt_of_reloc {l : Loc} {p : Module Loc} {x : String} {a : AddrType} {lo : UInt64}
    {hi : Option UInt64} (h : relocModule l p = [memTarget x a lo hi]) :
    ∃ l0 l1, p = memAstAt x a lo hi l0 l1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower.memAstAt_of_reloc h

/-- Production's limits check accepts every valid Core memory type's limits. -/
theorem checkMemory_of_valid (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    Lower.Check.checkMemory (waxAddr mt.address) (some (UInt64.ofNat mt.limits.min.val,
      mt.limits.max.map fun x => UInt64.ofNat x.val)) none false = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower.checkMemory_of_valid mt hv

/-- The Core projection gives back the memory type. -/
theorem memCore_memPlain (mt : Silmaril.Wasm.MemoryType) :
    memCore (waxAddr mt.address) (UInt64.ofNat mt.limits.min.val)
      (mt.limits.max.map fun x => UInt64.ofNat x.val) = mt :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower.memCore_memPlain mt

/-- **`memPlainMod mt`, compile side**: under `mt.Valid`, every parse of the field compiles back. -/
theorem compileCore_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) {p : Module Loc}
    (hp : relocModule Loc.dummy p = [memPlainTarget mt]) :
    RoundTrip.compileCore p = .ok (memPlainMod mt) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower.compileCore_memPlain mt hv hp

/-- **Render, parse and compile** of `memPlainMod mt`'s field return `memPlainMod mt`. -/
theorem render_parse_compile_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    ∃ s p, Render.render [memPlainTarget mt] = .ok s ∧ parseString s = .ok p ∧
      RoundTrip.compileCore p = .ok (memPlainMod mt) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower.render_parse_compile_memPlain mt hv

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
