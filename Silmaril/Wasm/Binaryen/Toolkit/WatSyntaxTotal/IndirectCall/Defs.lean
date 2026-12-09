module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs

@[expose] public section

/-! # Explicit-index indirect and tail calls: witness modules and index scope

`IndirectIndicesInScope m` holds when every `call_indirect t (type y)` and
`return_call_indirect t (type y)` in a function body names an existing table
(`t < m.tables.length`) and a declared function type (`FuncTypeAt m y`). It is a scope condition,
not validation (operand and result types are not checked), and no read-back theorem assumes it.

* **Syntax-only case** (`indirectModule`, `indirectTree`): a **table-free** module with one type
  `(i32) → i32` and two functions ending in `call_indirect 0 (type 0)` and
  `return_call_indirect 0 (type 0)`. Table index 0 names no table, so this is **not a valid Wasm
  module** and fails `IndirectIndicesInScope`. It exercises the canonical extended arms on
  explicit indices, the only form the canonical builder prints.
* **In-scope case** (`tableModule`, `tableTree`): the same functions with one `funcref` table, so
  both indices are in scope. The canonical parser has no `table` field case under any policy, so
  its read-back goes through the `Source.module?` fallback, not through the new arms.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.IndirectCall

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

def i32T : ValType := .num (.int .i32)

/-- Type index 0, the declared `(i32) → i32` function type. -/
abbrev ty0 : TypeIdx := ⟨⟨0, by decide⟩⟩

/-- The body `i32.const 7 local.get 0 c`. -/
def indirectBody (c : Instr) : List Instr := [.intConst .i32 7, .localGet ⟨⟨0, by decide⟩⟩, c]

def indirectModule : Wasm.Module :=
  { types := [⟨[⟨true, [], .func { params := [i32T], results := [i32T] }⟩]⟩],
    funcs :=
      [⟨ty0, [], indirectBody (.callIndirect ⟨⟨0, by decide⟩⟩ ty0)⟩,
       ⟨ty0, [], indirectBody (.returnCallIndirect ⟨⟨0, by decide⟩⟩ ty0)⟩] }

/-- A canonical function field `(func (type 0) (local) i32.const 7 local.get 0 op 0 (type 0))`. -/
def indirectFunc (op : String) : Text.SExp :=
  L [K "func", L [K "type", K "0"], L [K "local"], K "i32.const", K "7", K "local.get", K "0",
    K op, K "0", L [K "type", K "0"]]

/-- The canonical type field. -/
def indirectType : Text.SExp :=
  L [K "type", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]]

/-- The canonical tree of `indirectModule`. -/
def indirectTree : Text.SExp :=
  doc [L [K "module", indirectType, indirectFunc "call_indirect",
    indirectFunc "return_call_indirect"]]

/-- Every indirect or tail-indirect call names an existing table and a declared function type. -/
def IndirectIndicesInScope (m : Wasm.Module) : Prop :=
  ∀ f ∈ m.funcs, ∀ i ∈ f.body,
    (∀ t y, i = .callIndirect t y → t.toNat < m.tables.length ∧ FuncTypeAt m y) ∧
    (∀ t y, i = .returnCallIndirect t y → t.toNat < m.tables.length ∧ FuncTypeAt m y)

/-- `indirectModule` with one `funcref` table (default `ref.null func` initialiser). -/
def tableModule : Wasm.Module :=
  { indirectModule with
    tables := [⟨⟨.i32, ⟨1, none⟩, ⟨true, .abstract .func⟩⟩, [.refNull (.abstract .func)]⟩] }

/-- The canonical table field `(table 1 (ref null func))`. -/
def tableField : Text.SExp := L [K "table", K "1", L [K "ref", K "null", K "func"]]

/-- The canonical fields of `tableModule` after its table. -/
def tableRest : List Text.SExp :=
  [indirectFunc "call_indirect", indirectFunc "return_call_indirect"]

/-- The canonical tree of `tableModule`. -/
def tableTree : Text.SExp :=
  doc [L (K "module" :: indirectType :: tableField :: tableRest)]

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.IndirectCall
