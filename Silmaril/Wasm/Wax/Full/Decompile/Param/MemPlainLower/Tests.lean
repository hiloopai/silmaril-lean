module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs

/-! # Statement checks and samples for the plain memory's compile side

* The headline statements at symbolic arguments.
* Their instances at the boundary memory types `i32 [65536, 65536]` and `i64 [0, 2^48]`, with
  `mt.Valid` decided.
* Evaluated checks (`#guard`): production `RoundTrip.compileCore` rejects the memory field with
  limits outside `MemoryType.Valid` (`i32` 65537 pages as minimum or maximum, `i64` `2^48 + 1`,
  and a maximum below the minimum), and accepts the boundary limits; on valid samples the result
  is `memPlainMod mt` by `Bridge.moduleEq`. These are evaluated, not
  proved: the converse of `compileCore_memPlain` is not claimed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLowerTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

/-! ## Statement checks -/

example (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    ∃ s p, Render.render [memPlainTarget mt] = .ok s ∧ parseString s = .ok p ∧
      RoundTrip.compileCore p = .ok (memPlainMod mt) :=
  render_parse_compile_memPlain mt hv

example (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) (p : Module Loc)
    (hp : relocModule Loc.dummy p = [memPlainTarget mt]) :
    RoundTrip.compileCore p = .ok (memPlainMod mt) :=
  compileCore_memPlain mt hv hp

/-! ## Boundary instances -/

def i32Max : Silmaril.Wasm.MemoryType := ⟨.i32, ⟨65536, some 65536⟩⟩
def i64Max : Silmaril.Wasm.MemoryType := ⟨.i64, ⟨0, some ⟨2 ^ 48, by decide⟩⟩⟩

example := render_parse_compile_memPlain i32Max (by decide)
example := render_parse_compile_memPlain i64Max (by decide)
example := render_parse_compile_memPlain ⟨.i32, ⟨0, none⟩⟩ (by decide)

/-! ## Evaluated checks -/

/-- Whether production `compileCore` accepts the one-memory module. -/
meta def compiles (a : AddrType) (lo : UInt64) (hi : Option UInt64) : Bool :=
  match RoundTrip.compileCore [memTarget "m_0" a lo hi] with
  | .ok _ => true
  | .error _ => false

#guard compiles .i32 65536 (some 65536)
#guard compiles .i64 0 (some (2 ^ 48))
#guard compiles .i32 3 none
#guard !compiles .i32 65537 none
#guard !compiles .i32 0 (some 65537)
#guard !compiles .i64 (2 ^ 48 + 1) none
#guard !compiles .i32 5 (some 4)

/-- On a valid sample, production `compileCore` of the field returns `memPlainMod mt`, compared
by `Bridge.moduleEq` on every module field (`Bridge.moduleEq_iff`: it holds iff the modules are
equal). -/
meta def compilesTo (mt : Silmaril.Wasm.MemoryType) : Bool :=
  match RoundTrip.compileCore [memPlainTarget mt] with
  | .ok m => Bridge.moduleEq m (memPlainMod mt)
  | .error _ => false

#guard compilesTo i32Max
#guard compilesTo i64Max

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLowerTests
