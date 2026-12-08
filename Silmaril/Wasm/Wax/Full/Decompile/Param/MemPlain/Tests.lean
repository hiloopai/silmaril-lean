module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Statement checks and samples for one plain memory field

* The headline statements at symbolic names, address types and limits.
* Their instances at the boundary memory types `i32 [65536, 65536]` and `i64 [0, 2^48]`, and
  at `u64` limits `[2^64 - 1]` (accepted by the parser, though not valid Core input).
* Evaluated checks (`#guard`):
  - the production text agrees with `memText`;
  - on valid samples, production `Convert.decompile (memPlainMod mt)` returns a field list equal
    to `[memPlainTarget mt]` under the derived structural `BEq` of `Located (ModuleField Loc)`.
    That comparison checks every constructor argument, locations included.

  These are evaluated comparisons, not proofs of `=`. The decompile equation, which runs input
  validation, is not proved here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

/-! ## Statement checks -/

example (v : UInt64) : Parse.u64OfIntLiteral? (toString v.toNat) = some v :=
  u64OfIntLiteral_toString v

example (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : FieldRT (memSeg x a lo hi) (memText x a lo hi) :=
  fieldRT_mem x a lo hi hx

example (mt : Silmaril.Wasm.MemoryType) :
    ∃ s p, Render.render [memPlainTarget mt] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memPlainTarget mt] :=
  parseString_render_memPlain mt

/-! ## Boundary instances -/

def i32Max : Silmaril.Wasm.MemoryType := ⟨.i32, ⟨65536, some 65536⟩⟩
def i64Max : Silmaril.Wasm.MemoryType := ⟨.i64, ⟨0, some ⟨2 ^ 48, by decide⟩⟩⟩

example := parseString_render_memPlain i32Max
example := parseString_render_memPlain i64Max

/-- The largest `u64` literal: the source side holds at the type's bound. -/
example := parseString_render_mem "m_0" .i64 (2 ^ 64 - 1) none (by decide)

/-! ## Evaluated checks -/

meta def renderText (fs : Module Loc) : String :=
  match Render.render fs with
  | .ok s => s
  | .error _ => "render error"

#guard renderText [memPlainTarget i32Max] == memText "m_0" .i32 65536 (some 65536)
#guard renderText [memPlainTarget i32Max] == "memory m_0: i32 [65536, 65536];\n"
#guard renderText [memPlainTarget i64Max] == "memory m_0: i64 [0, 281474976710656];\n"
#guard renderText [memTarget "m_0" .i32 3 none] == "memory m_0: i32 [3];\n"

/-- Production `Convert.decompile (memPlainMod mt)` returns a field list structurally equal
(derived `BEq`, every constructor argument and location) to `[memPlainTarget mt]`. -/
meta def decompilesTo (mt : Silmaril.Wasm.MemoryType) : Bool :=
  match Convert.decompile (memPlainMod mt) with
  | .ok fs => fs == [memPlainTarget mt]
  | .error _ => false

#guard decompilesTo i32Max
#guard decompilesTo i64Max
#guard decompilesTo ⟨.i32, ⟨0, none⟩⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainTests
