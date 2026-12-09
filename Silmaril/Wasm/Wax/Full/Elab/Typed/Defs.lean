module

public import Silmaril.Wasm.Wax.Full.Elab.Infer.Defs

@[expose] public section

/-! # The typed tree: contract between elaboration (T6) and lowering (T8)

Upstream's typer (`Typing.f` in `src/lib-wax/typing.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.mli),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) returns two things that the lowering
(`To_wasm.module_`) reads:
1. The parsed module, re-annotated with `typed_module_annotation`. Each node carries the
   types of the values it leaves on the stack, then its span; `none` is a value of
   unreachable code.
2. The module's type table, `Typing.types`. The lowering uses it to send a type
   synthesized by the typer to a structurally equal declared type (`make_type_remap`)
   and to read a struct's declared field names (`struct_field_names`).

Here a node's annotation (`Annot`) keeps its inference cells. The `Store` they live in
travels with the tree (`Typed`). `Typed.types` gives the resolved annotation, exactly
`typed_module_annotation`: each cell read through the store, a flexible literal at its
default width. Keeping the cells avoids rebuilding the tree after inference, and it lets
the lowering ask finer questions (the alias a value was declared with) as upstream's
`inferred_module_annotation` does. `TypeInfo` is what the lowering needs of (2).
-/

namespace Silmaril.Wasm.Wax.Full

open Elab

/-- A node's annotation: the cells of the values it leaves, and its span. -/
structure Annot where
  cells : Array Cell
  loc : Loc
  deriving Repr, Inhabited

abbrev TypedInstr := Instr Annot

/-- What the lowering reads of the typer's type table. -/
structure TypeInfo where
  /-- `make_type_remap`: a synthesized type name (starting with `<`) to the declared
  type it is structurally equal to; other names unchanged. -/
  remap : String → String := id
  /-- `struct_field_names`: the declared field names of a struct type, `..` splices
  expanded. -/
  structFields : String → Option (List String) := fun _ => none
  /-- With owner scopes: the `remap` of the run owning each side of a statement-level
  conditional (keyed by its span and side), under which that side is lowered, as its
  owner run types it upstream. `none` keeps the enclosing `remap`. -/
  sideRemap : Loc → Bool → Option (String → String) := fun _ _ => none

/-- A store and the type information read with a typed tree. -/
structure Typing where
  store : Store
  info : TypeInfo := {}

namespace Typing

/-- `typed_module_annotation` of a node. -/
def types (t : Typing) (a : Annot) : Array (Option StorageType) :=
  a.cells.map fun c => (t.store.get c).default?

/-- `unpack_type`: a packed storage type is read as `i32`. -/
def unpack : StorageType → ValType
  | .value v => v
  | .packed _ => .i32

/-- `expr_opt_valtype`: the value type of a one-value expression, if known. -/
def valType? (t : Typing) (i : TypedInstr) : Option ValType :=
  match (t.types i.info).toList with
  | [some s] => some (unpack s)
  | _ => none

/-- The inferred type of a one-value expression (`expression_type`). -/
def inferred? (t : Typing) (i : TypedInstr) : Option InferredType :=
  match i.info.cells.toList with
  | [c] => some (t.store.get c)
  | _ => none

end Typing

end Silmaril.Wasm.Wax.Full
