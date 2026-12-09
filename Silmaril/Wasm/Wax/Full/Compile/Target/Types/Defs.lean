module

@[expose] public section

/-! # Wax full lowering: target type syntax

The WebAssembly type syntax that the Wax compiler emits, transcribed from
`src/lib-wasm/ast.mli` (`Make_types`, `limits`, `packedtype`, `muttype`) of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`.

Upstream instantiates the type family twice: `Ast.Text` (symbolic indices, value-type
aliases, annotated field and parameter names) and `Ast.Binary` (integer indices, no
aliases). Here the family is parametric in the index type `ι` and the alias payload
`α`; the binary instance is `ι := Nat`, `α := Empty`. Field and parameter names are
kept beside the types as `Option String` (`none` in the binary instance), the role of
upstream's `annotated_array`.

The family covers every proposal the Wax 0.3.0 target supports: GC (Core 3.0), typed
continuations (`cont`/`nocont`, stack switching), exact heap types and descriptor
clauses (custom descriptors), shared memories (threads), 64-bit address types
(memory64), and custom page sizes.
-/

namespace Silmaril.Wasm.Wax.Full.Target

/-- `heaptype`: the abstract heap types, `Type i` and `Exact i` (custom descriptors). -/
inductive HeapType (ι : Type) where
  | func | noFunc | exn | noExn | cont | noCont | extern | noExtern
  | any | eq | i31 | struct | array | none
  | type (i : ι)
  | exact (i : ι)
  deriving Repr, DecidableEq, Inhabited

/-- `reftype`. -/
structure RefType (ι : Type) where
  nullable : Bool
  typ : HeapType ι
  deriving Repr, DecidableEq, Inhabited

/-- `valtype`; `alias` names a value-type alias (`(@type $t)` in WAT). -/
inductive ValType (ι α : Type) where
  | i32 | i64 | f32 | f64 | v128
  | ref (r : RefType ι)
  | alias (a : α)
  deriving Repr, DecidableEq, Inhabited

/-- `packedtype`. -/
inductive PackedType where
  | i8 | i16
  deriving Repr, DecidableEq, Inhabited

/-- `storagetype`. -/
inductive StorageType (ι α : Type) where
  | value (t : ValType ι α)
  | packed (p : PackedType)
  deriving Repr, DecidableEq, Inhabited

/-- `fieldtype = storagetype muttype`. -/
structure FieldType (ι α : Type) where
  mutable : Bool
  typ : StorageType ι α
  deriving Repr, DecidableEq, Inhabited

/-- `functype`; parameters carry an optional name (`opt_annotated_array`). -/
structure FuncType (ι α : Type) where
  params : Array (Option String × ValType ι α)
  results : Array (ValType ι α)
  deriving Repr, DecidableEq, Inhabited

/-- `comptype`; struct fields carry an optional name (`annotated_array`). -/
inductive CompType (ι α : Type) where
  | func (f : FuncType ι α)
  | struct (fields : Array (Option String × FieldType ι α))
  | array (field : FieldType ι α)
  | cont (i : ι)
  deriving Repr, DecidableEq, Inhabited

/-- `subtype`, with the custom-descriptors clauses `descriptor` and `describes`. -/
structure SubType (ι α : Type) where
  typ : CompType ι α
  supertype : Option ι
  final : Bool
  descriptor : Option ι := none
  describes : Option ι := none
  deriving Repr, DecidableEq, Inhabited

/-- `rectype`: a recursion group, each member with an optional type name. -/
abbrev RecType (ι α : Type) := Array (Option String × SubType ι α)

/-- The address type of a memory or table (memory64). -/
inductive AddressType where
  | i32 | i64
  deriving Repr, DecidableEq, Inhabited

/-- `limits`: `pageSizeLog2 = none` is the default 65536-byte page; `shared` is the
threads proposal's flag. Both are always unset for a table. Bounds are `Nat` and are
range-checked by the encoder against the 64-bit wire field. -/
structure Limits where
  min : Nat
  max : Option Nat
  addressType : AddressType := .i32
  pageSizeLog2 : Option Nat := none
  shared : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `globaltype = valtype muttype`. -/
structure GlobalType (ι α : Type) where
  mutable : Bool
  typ : ValType ι α
  deriving Repr, DecidableEq, Inhabited

/-- `tabletype`. -/
structure TableType (ι : Type) where
  limits : Limits
  reftype : RefType ι
  deriving Repr, DecidableEq, Inhabited

/-- The binary instance has no value-type aliases (upstream `no_alias`). -/
abbrev BValType := ValType Nat Empty
abbrev BStorageType := StorageType Nat Empty
abbrev BFieldType := FieldType Nat Empty
abbrev BFuncType := FuncType Nat Empty
abbrev BCompType := CompType Nat Empty
abbrev BSubType := SubType Nat Empty
abbrev BRecType := RecType Nat Empty
abbrev BGlobalType := GlobalType Nat Empty

/-- `heaptype_keyword`: the keyword naming an abstract heap type. -/
def HeapType.keyword {ι : Type} : HeapType ι → Option String
  | .func => some "func" | .noFunc => some "nofunc"
  | .exn => some "exn" | .noExn => some "noexn"
  | .cont => some "cont" | .noCont => some "nocont"
  | .extern => some "extern" | .noExtern => some "noextern"
  | .any => some "any" | .eq => some "eq" | .i31 => some "i31"
  | .struct => some "struct" | .array => some "array" | .none => some "none"
  | .type _ | .exact _ => Option.none

end Silmaril.Wasm.Wax.Full.Target
