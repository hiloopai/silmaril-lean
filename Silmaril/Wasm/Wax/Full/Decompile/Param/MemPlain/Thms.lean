module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemPlain

@[expose] public section

/-! # One plain memory field: render, lex and parse

The source side of the round trip for a plain defined memory: no page size, not shared, no data
and no attributes.

* **Render** (`render_mem`): production `Render.field` prints the field as
  `memory x: at [lo];` or `memory x: at [lo, hi];`, with the limits in decimal.
* **Lex** (`textSeg_mem`): that line is a context-free lexer segment. Its tokens are
  `memory`, `x`, `:`, the address type, then `[`, `INT lo`, optionally `,` and `INT hi`, then
  `]` and `;`.
* **Parse, one field** (`fieldCursor_mem`): production `moduleField` reads those tokens back to
  the field, up to locations, at every fuel of at least `2` and whatever follows. This is an
  internal cursor lemma about `moduleField`'s own fuel argument, not a premise of any result
  below.
* **The literal reader** (`u64OfIntLiteral_toString`): the parser's `u64OfIntLiteral?` reads
  the decimal spelling of every `u64` back exactly. This has no range premise: the limits are
  `UInt64` by type.
* **The module** (`parseString_render_mem`): for a module consisting of this one field,
  production `Render.render` then production `parseString` give the module back, up to
  locations. `parseString` supplies its own fuel internally; the statement has no fuel argument
  or premise for the caller.

**Production link.** `memField_memPlainMod`: production `Convert.memField` writes the memory of
`memPlainMod mt` (one defined memory, nothing else) as `memPlainTarget mt`, the field above for
`m_0` and `mt`'s limits. So `parseString_render_memPlain` covers that field for every Core memory
type `mt`.

**Not covered here.** Each of the following stays open; none is claimed:
* `Convert.decompile (memPlainMod mt)`, which first validates the input;
* lowering, resolution and the Core bridge;
* the composed `RoundTrip.pipeline` fixed point and `BytesClosed`;
* exported memories.

The only premise is `IdentOk x ':'` for the memory's name, which `m_0` satisfies. No result here
has a caller fuel premise. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-- **The parser reads the decimal spelling of a `u64` back.** -/
theorem u64OfIntLiteral_toString (v : UInt64) :
    Parse.u64OfIntLiteral? (toString v.toNat) = some v :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.u64OfIntLiteral_toString v

theorem render_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    Render.field (memTarget x a lo hi).desc = .ok (memText x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.render_mem x a lo hi

/-- **The memory line** is a context-free lexer segment. -/
theorem textSeg_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : TextSeg (memText x a lo hi) (memToks x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.textSeg_mem x a lo hi hx

/-- **The memory line**, read by production `moduleField`. -/
theorem fieldCursor_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    FieldCursor (memToks x a lo hi) 2 (memTarget x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.fieldCursor_mem x a lo hi

theorem memSeg_ok (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    (memSeg x a lo hi).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.memSeg_ok x a lo hi

/-- **The field round-trip contract of the memory line.** -/
theorem fieldRT_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : FieldRT (memSeg x a lo hi) (memText x a lo hi) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.fieldRT_mem x a lo hi hx

/-- **A one-memory module, source side.** -/
theorem parseString_render_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) :
    ∃ s p, Render.render [memTarget x a lo hi] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memTarget x a lo hi] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.parseString_render_mem x a lo hi hx

/-- Production `Convert.memField` writes `memPlainMod mt`'s memory as `memPlainTarget mt`. -/
theorem memField_memPlainMod (mt : Silmaril.Wasm.MemoryType) :
    Convert.memField (memPlainMod mt) 0 mt = memPlainTarget mt :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.memField_memPlainMod mt

/-- **`memPlainMod mt`'s field, source side**, for every Core memory type `mt`. -/
theorem parseString_render_memPlain (mt : Silmaril.Wasm.MemoryType) :
    ∃ s p, Render.render [memPlainTarget mt] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memPlainTarget mt] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.parseString_render_memPlain mt

/-- The generated identifier used by both kinds of singleton memory field. -/
theorem memName_zero : Convert.memName 0 = "m_0" :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.memName_zero

open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- The limit reader shared by defined and imported memories. -/
theorem frun_memLimits {ts : Array LToken} {i : Nat} {lo : UInt64} {hi : Option UInt64}
    {r : List Token} (h : (KL ts).drop i = limToks lo hi ++ r) :
    frun (Parse.memLimits ts) i = .ok ((lo, hi), i + (limToks lo hi).length) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.frun_memLimits h

theorem frun_addressType {ts : Array LToken} {i : Nat} {a : AddrType} {r : List Token}
    (h : (KL ts).drop i = .ident (atName a) :: r) :
    frun (Parse.addressType ts) i = .ok (a, i + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain.frun_addressType h

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
