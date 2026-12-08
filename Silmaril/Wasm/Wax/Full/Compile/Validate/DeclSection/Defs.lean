module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Defs

@[expose] public section

/-! # Declarations, declaratively

Judgements for the declaration check `checkDecls` (`Module.Defs`): imports, function and
tag types, tables, memories, globals, element and data segments, exports and the start
function. `Thms` proves that the checker decides them in lawful contexts.

* `ConstOk C rs e`: `e` is a constant expression of result type `rs`. Every instruction
  is a constant instruction, every `global.get` names an immutable global of `C`, and the
  expression is typed by the declarative judgement with bottom types (`BodyB`), with no
  locals and result type `rs`.
* `ImportOk C d`: an import description is valid.
* `TableOk`, `GlobalOk`, `ElemOk`, `DataOk`: one definition each.
* `DeclsOk m C`: one field per loop of `checkDecls`.

The limits leaves are the judgements `TableLimitsOk` and `MemLimitsOk` (`Limits.Defs`).
These leaves are stated here as Boolean functions of the context, as their definitions
give them: `constInstr` (a syntactic instruction class), `C.valOk` and `C.heapOk`
(type indices in range), `(C.funcType? t).isSome` (`t` defines a function type) and
`C.sub` (subtyping). No propositional counterpart is given for them in this module.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- A constant expression of result type `rs` over the globals `C.globals`. -/
structure ConstOk (C : Ctx) (rs : List BValType) (e : List BInstr) : Prop where
  const : ∀ i ∈ e, constInstr i = true
  globals : ∀ x, (.globalGet x : BInstr) ∈ e →
    ∃ g, C.globals[x]? = some g ∧ g.mutable = false
  typed : BodyB { C with locals := #[], returns := rs } 0 e

/-- A valid import description. -/
def ImportOk (C : Ctx) : ImportDesc → Prop
  | .func _ t => (C.funcType? t).isSome = true
  | .table t => TableLimitsOk t.limits ∧ C.heapOk t.reftype.typ = true
  | .memory l => MemLimitsOk l
  | .global g => C.valOk g.typ = true
  | .tag t => (C.funcType? t).isSome = true

/-- A valid table definition: a table without an initializer is nullable. -/
structure TableOk (C : Ctx) (t : Table) : Prop where
  limits : TableLimitsOk t.type.limits
  heap : C.heapOk t.type.reftype.typ = true
  init : ∀ e, t.init = some e → ConstOk C [.ref t.type.reftype] e
  noInit : t.init = none → t.type.reftype.nullable = true

/-- A valid global definition whose initializer sees the first `n` globals. -/
structure GlobalOk (C : Ctx) (n : Nat) (g : Global) : Prop where
  type : C.valOk g.type.typ = true
  init : ConstOk { C with globals := C.globals.extract 0 n } [g.type.typ] g.init

/-- A valid element segment. -/
structure ElemOk (C : Ctx) (e : Elem) : Prop where
  heap : C.heapOk e.type.typ = true
  init : ∀ x ∈ e.init, ConstOk C [.ref e.type] x
  active : ∀ t off, e.mode = .active t off → ∃ tt, C.tables[t]? = some tt ∧
    C.sub (.ref e.type) (.ref tt.reftype) = true ∧ ConstOk C [addrVal tt.limits.addressType] off

/-- A valid data segment: passive, or active with a constant offset into a memory. -/
structure DataOk (C : Ctx) (d : Data) : Prop where
  notDeclare : d.mode ≠ .declare
  active : ∀ mem off, d.mode = .active mem off →
    ∃ a, C.memAt mem = some a ∧ ConstOk C [addrVal a] off

/-- The declarations of `m` are valid in `C`: one field per loop of `checkDecls`. -/
structure DeclsOk (m : Module) (C : Ctx) : Prop where
  imports : ∀ i ∈ m.flatImports, ImportOk C i.desc
  functions : ∀ t ∈ m.functions, (C.funcType? t).isSome = true
  codeCount : m.code.length = m.functions.length
  tables : ∀ t ∈ m.tables, TableOk C t
  memories : ∀ l ∈ m.memories, MemLimitsOk l
  tags : ∀ t ∈ m.tags, (C.funcType? t).isSome = true
  /-- The initializer of the `k`-th defined global sees the imported globals and the
  defined globals before it. -/
  globals : ∀ k (g : Global), m.globals[k]? = some g → GlobalOk C (m.importCount .global + k) g
  elems : ∀ e ∈ m.elem, ElemOk C e
  datas : ∀ d ∈ m.data, DataOk C d
  exportsInRange : ∀ e ∈ m.exports, e.index < m.spaceSize e.kind
  exportNames : (m.exports.map (·.name)).Nodup
  start : ∀ f, m.start = some f → C.funcSig? f = some ([], [])

end Silmaril.Wasm.Wax.Full.Validate
