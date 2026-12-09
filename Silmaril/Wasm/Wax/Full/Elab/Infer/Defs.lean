module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Inference cells and the flexible-literal lattice

`src/lib-wax/infer.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/infer.mli)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). The typer gives each value a
mutable cell, backed by union-find. `merge a b v` unifies two cells and sets their
shared value. `get` reads it. Here the cells live in a pure `Store`: a cell is an index,
and a node is either a link to another cell or a root carrying the value.

`InferredType` is upstream's `inferred_type`. The flexible numeric literals form a
small lattice that a context narrows and that `default?` resolves:
- `number` defaults to `i32`;
- `int8` and `int16` (narrow packed reads) and `int` also default to `i32`;
- `largeInt` (a literal too large for `i32`) defaults to `i64`;
- `float` defaults to `f64`.

The block-inference state `Collecting` is the `collecting` index into the store's
side table. Its value types are resolved syntax value types: aliases are expanded,
but the alias a value was declared with is kept, as upstream's `inferred_valtype`
does.
-/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- `inferred_valtype`: a resolved value type, and the alias it was declared with. -/
structure IValType where
  typ : ValType
  alias : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- A heap or value type with its identifiers' locations erased: types are compared
modulo where their names were written. -/
def _root_.Silmaril.Wasm.Wax.Full.HeapType.noLoc : HeapType → HeapType
  | .type_ x => .type_ ⟨x.desc, ⟨0, 0⟩⟩
  | .exact x => .exact ⟨x.desc, ⟨0, 0⟩⟩
  | h => h

def _root_.Silmaril.Wasm.Wax.Full.ValType.noLoc : ValType → ValType
  | .ref r => .ref ⟨r.nullable, r.typ.noLoc⟩
  | .alias a => .alias ⟨a.desc, ⟨0, 0⟩⟩
  | t => t

/-- Equality of value types up to the locations of their identifiers. -/
def _root_.Silmaril.Wasm.Wax.Full.ValType.same (a b : ValType) : Bool := a.noLoc == b.noLoc

/-- The type as written for a declaration: the alias when the value was declared with
one (so a local inferred from it is declared with the alias), else the type. -/
def IValType.toValType (t : IValType) : ValType :=
  match t.alias with
  | some a => .alias ⟨a, ⟨0, 0⟩⟩
  | none => t.typ

/-- `inferred_type`. -/
inductive InferredType where
  | unknown | error | unknownRef | null
  | number | int8 | int16 | int | largeInt | float
  | valtype (t : IValType)
  | collecting (k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A cell: an index into the store. -/
abbrev Cell := Nat

inductive Node where
  | link (to : Cell)
  | root (v : InferredType)
  deriving Repr, Inhabited

/-- `collecting`: the exits of a block whose result type is being inferred. -/
structure Collect where
  collected : List (Option Loc × Cell) := []
  exacts : List (Option Loc × Cell) := []
  declared : Option Cell := none
  needed : Bool := false
  emptyExits : List Loc := []
  deriving Repr, Inhabited

structure Store where
  nodes : Array Node := #[]
  collects : Array Collect := #[]
  deriving Inhabited

namespace Store

/-- `Cell.make`. -/
def make (s : Store) (v : InferredType) : Cell × Store :=
  (s.nodes.size, { s with nodes := s.nodes.push (.root v) })

/-- The root of a cell. Fuel bounds the walk by the store size; links only point to
earlier or merged cells, so a well-formed store never runs out. -/
def find (s : Store) (c : Cell) : Cell :=
  go s.nodes.size c
where
  go : Nat → Cell → Cell
    | 0, c => c
    | n + 1, c => match s.nodes[c]? with
      | some (.link d) => go n d
      | _ => c

/-- `Cell.get`. An index past the store reads as `error`. -/
def get (s : Store) (c : Cell) : InferredType :=
  match s.nodes[s.find c]? with
  | some (.root v) => v
  | _ => .error

/-- `Cell.set`: overwrite the value at the root. -/
def set (s : Store) (c : Cell) (v : InferredType) : Store :=
  let r := s.find c
  if r < s.nodes.size then { s with nodes := s.nodes.set! r (.root v) } else s

/-- `Cell.merge a b v`: union the two cells and set the shared root to `v`. -/
def merge (s : Store) (a b : Cell) (v : InferredType) : Store :=
  let ra := s.find a
  let rb := s.find b
  let s := if ra != rb && rb < s.nodes.size then { s with nodes := s.nodes.set! rb (.link ra) } else s
  s.set ra v

end Store

def i32 : IValType := ⟨.i32, none⟩
def i64 : IValType := ⟨.i64, none⟩
def f32 : IValType := ⟨.f32, none⟩
def f64 : IValType := ⟨.f64, none⟩

/-- Equality of inferred types up to identifier locations. -/
def InferredType.same : InferredType → InferredType → Bool
  | .valtype a, .valtype b => a.typ.same b.typ
  | a, b => a == b

/-- The type a flexible literal takes when nothing constrains it; `none` for a type
with no value (unknown, error, a still-collecting block). -/
def InferredType.default? : InferredType → Option StorageType
  | .number | .int8 | .int16 | .int => some (.value .i32)
  | .largeInt => some (.value .i64)
  | .float => some (.value .f64)
  | .valtype t => some (.value t.typ)
  | .null => some (.value (.ref ⟨true, .none⟩))
  | .unknownRef | .unknown | .error | .collecting _ => none

/-- Whether a type has no concrete value yet (`is_unknown_or_error`). -/
def InferredType.isAbstract : InferredType → Bool
  | .unknown | .error | .unknownRef => true
  | _ => false

end Silmaril.Wasm.Wax.Full.Elab
