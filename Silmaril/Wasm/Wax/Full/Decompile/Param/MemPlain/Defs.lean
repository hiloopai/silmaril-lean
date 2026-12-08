module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # One plain memory field: text, tokens and target

The production renderer prints a plain defined memory (no page size, not shared, no data) as
`memory x: at [lo];` or `memory x: at [lo, hi];`, with the limits in decimal. These definitions
name that line, its token kinds and the field it parses to, as a `FieldSeg` for the field
round-trip contract (`FieldRoundTrip.FieldRT`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- The spelling of an address type. -/
def atName : AddrType → String
  | .i32 => "i32"
  | .i64 => "i64"

/-- The limits text: `[lo]` or `[lo, hi]`, in decimal. -/
def limText (lo : UInt64) : Option UInt64 → String
  | none => "[" ++ toString lo.toNat ++ "]"
  | some h => "[" ++ toString lo.toNat ++ ", " ++ toString h.toNat ++ "]"

/-- The rendered memory line and its newline. -/
def memText (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) : String :=
  "memory " ++ x ++ ": " ++ atName a ++ " " ++ limText lo hi ++ ";\n"

/-- The token kinds of the limits. -/
def limToks (lo : UInt64) : Option UInt64 → List Token
  | none => [.lbracket, .int (toString lo.toNat), .rbracket]
  | some h => [.lbracket, .int (toString lo.toNat), .comma, .int (toString h.toNat), .rbracket]

/-- The token kinds of the memory line. -/
def memToks (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) : List Token :=
  [.memory, .ident x, .colon, .ident (atName a)] ++ limToks lo hi ++ [.semi]

/-- The plain memory field, at `Loc.dummy`, with no attributes. -/
def memTarget (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    Located (ModuleField Loc) :=
  ⟨.memory ⟨x, Loc.dummy⟩ a (some (lo, hi)) none false [] [], Loc.dummy⟩

/-- The memory line as a field segment. -/
def memSeg (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) : FieldSeg :=
  ⟨memToks x a lo hi, 2, memTarget x a lo hi⟩

/-- The Wax address type of a Core address type. -/
def waxAddr : Silmaril.Wasm.AddrType → AddrType
  | .i32 => .i32
  | .i64 => .i64

/-- The Core module with exactly one defined memory, of type `mt`, and nothing else: no types,
functions, imports, exports or data. -/
def memPlainMod (mt : Silmaril.Wasm.MemoryType) : Silmaril.Wasm.Module := { memories := [mt] }

/-- The Wax field production `Convert` writes for that memory: `m_0`, with `mt`'s limits. -/
def memPlainTarget (mt : Silmaril.Wasm.MemoryType) : Located (ModuleField Loc) :=
  memTarget "m_0" (waxAddr mt.address) (UInt64.ofNat mt.limits.min.val)
    (mt.limits.max.map fun x => UInt64.ofNat x.val)

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
