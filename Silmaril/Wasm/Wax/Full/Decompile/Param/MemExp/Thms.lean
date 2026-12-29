module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemExp

@[expose] public section

/-! # One exported plain memory field: render, lex and parse

The source side of the round trip for a plain defined memory with exactly one export: the
attribute line `#[export = "name"]`, then the memory line of `MemPlain`.

* **Render** (`render_memExp`): production `Render.field` prints the field as `memExpText`.
* **Lex** (`textSeg_memExp`): that text is a context-free lexer segment, for **any** export
  name. The renderer's string literal escapes every byte that needs it, so there is no premise on
  the name: empty names, quotes, newlines and non-ASCII bytes are all covered.
* **Parse, one field** (`fieldCursor_memExp`): production `moduleField` reads those tokens back
  to the field, up to locations, at every fuel of at least `5` and whatever follows. This is an
  internal cursor lemma about `moduleField`'s own fuel argument, not a premise of any result
  below.
* **The module** (`parseString_render_memExp`): for a module consisting of this one field,
  production `Render.render` then production `parseString` give the module back, up to
  locations. `parseString` supplies its own fuel; the statement has no fuel argument or premise.

**Production link.** `memField_memExpMod`: production `Convert.memField` writes the memory of
`memExpMod mt name` (one defined memory, exported once as `name` at memory index `0`) as
`memExpModTarget mt name`, carrying `name` verbatim. So `parseString_render_memExpMod` covers
that field for every Core memory type `mt` and every export name.

**Not covered here.** Each of the following stays open; none is claimed:
* `Convert.decompile (memExpMod mt name)`, which first validates the input;
* lowering, resolution and the Core bridge, the `RoundTrip.pipeline` fixed point and the bytes;
* several exports of one memory, imported memories, memory instructions and data segments.

The only premise is `IdentOk x ':'` for the memory's name, which `m_0` satisfies. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

theorem render_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    Render.field (memExpTarget name x a lo hi).desc = .ok (memExpText name x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemExp.render_memExp name x a lo hi

/-- **The exported memory text** is a context-free lexer segment, for any export name. -/
theorem textSeg_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) :
    TextSeg (memExpText name x a lo hi) (memExpToks name x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemExp.textSeg_memExp name x a lo hi hx

/-- **The exported memory**, read by production `moduleField`. -/
theorem fieldCursor_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    FieldCursor (memExpToks name x a lo hi) 5 (memExpTarget name x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemExp.fieldCursor_memExp name x a lo hi

theorem memExpSeg_ok (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    (memExpSeg name x a lo hi).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemExp.memExpSeg_ok name x a lo hi

/-- **The field round-trip contract of the exported memory.** -/
theorem fieldRT_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) :
    FieldRT (memExpSeg name x a lo hi) (memExpText name x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemExp.fieldRT_memExp name x a lo hi hx

/-- **A one-field module, source side.** -/
theorem parseString_render_memExp (name x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) (hx : IdentOk x ':' = true) :
    ∃ s p, Render.render [memExpTarget name x a lo hi] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memExpTarget name x a lo hi] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemExp.parseString_render_memExp name x a lo hi hx

/-- Production `Convert.memField` writes `memExpMod mt name`'s memory as
`memExpModTarget mt name`. -/
theorem memField_memExpMod (mt : Silmaril.Wasm.MemoryType) (name : String) :
    Convert.memField (memExpMod mt name) 0 mt = memExpModTarget mt name :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemExp.memField_memExpMod mt name

/-- **`memExpMod mt name`'s field, source side**, for every Core memory type and export name. -/
theorem parseString_render_memExpMod (mt : Silmaril.Wasm.MemoryType) (name : String) :
    ∃ s p, Render.render [memExpModTarget mt name] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memExpModTarget mt name] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemExp.parseString_render_memExpMod mt name

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp
