module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp.Thms
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Statement checks and samples for one exported plain memory field

* The headline statements at symbolic names, address types and limits.
* Instances at the boundary memory types `i32 [65536, 65536]` and `i64 [0, 2^48]`, with an empty
  export name and with one that needs escapes (quote, newline, non-ASCII).
* Evaluated checks (`#guard`):
  - the production text agrees with `memExpText`;
  - on valid samples, production `Convert.decompile (memExpMod mt name)` returns a field list
    equal to `[memExpModTarget mt name]` under the derived structural `BEq` of
    `Located (ModuleField Loc)`, which checks every constructor argument, locations included.

  These are evaluated comparisons, not proofs of `=`. The decompile equation, which runs input
  validation, is not proved here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemExpTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp

/-! ## Statement checks -/

example (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : FieldRT (memExpSeg name x a lo hi) (memExpText name x a lo hi) :=
  fieldRT_memExp name x a lo hi hx

example (mt : Silmaril.Wasm.MemoryType) (name : String) :
    ∃ s p, Render.render [memExpModTarget mt name] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memExpModTarget mt name] :=
  parseString_render_memExpMod mt name

/-! ## Boundary instances -/

def i32Max : Silmaril.Wasm.MemoryType := ⟨.i32, ⟨65536, some 65536⟩⟩
def i64Max : Silmaril.Wasm.MemoryType := ⟨.i64, ⟨0, some ⟨2 ^ 48, by decide⟩⟩⟩

example := parseString_render_memExpMod i32Max ""
example := parseString_render_memExpMod i64Max "mem\n\"é"

/-! ## Evaluated checks -/

meta def renderText (fs : Module Loc) : String :=
  match Render.render fs with
  | .ok s => s
  | .error _ => "render error"

#guard renderText [memExpModTarget i32Max "memory"] == memExpText "memory" "m_0" .i32 65536 (some 65536)
#guard renderText [memExpModTarget i32Max "memory"] ==
  "#[export = \"memory\"]\nmemory m_0: i32 [65536, 65536];\n"
#guard renderText [memExpModTarget i64Max "mem\n\"é"] ==
  "#[export = \"mem\\x0a\\x22\\xc3\\xa9\"]\nmemory m_0: i64 [0, 281474976710656];\n"
#guard renderText [memExpModTarget ⟨.i32, ⟨0, none⟩⟩ ""] == "#[export = \"\"]\nmemory m_0: i32 [0];\n"

/-- Production `Convert.decompile (memExpMod mt name)` returns a field list structurally equal
(derived `BEq`, every constructor argument and location) to `[memExpModTarget mt name]`. -/
meta def decompilesTo (mt : Silmaril.Wasm.MemoryType) (name : String) : Bool :=
  match Convert.decompile (memExpMod mt name) with
  | .ok fs => fs == [memExpModTarget mt name]
  | .error _ => false

#guard decompilesTo i32Max "memory"
#guard decompilesTo i64Max "mem\n\"é"
#guard decompilesTo ⟨.i32, ⟨0, none⟩⟩ ""

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemExpTests
