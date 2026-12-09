module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Types.Defs

@[expose] public section

/-! # Wax full target validation: type equivalence and subtyping

The subtyping of the binary target's types, with GC, typed continuations and exact types.
It follows the WebAssembly 3.0 matching rules (`3.2-valid.matching`), the stack-switching
proposal's `cont`/`nocont` hierarchy and the custom-descriptors rules for exact heap types.
In upstream ocsigen/wax `v0.3.0` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) the
corresponding code is `src/lib-wasm/types.ml` (`heap_subtype`, `val_subtype`).

**Type identity is iso-recursive.** Two defined types are equal when their recursion groups
are structurally equal after closing over earlier groups, and they sit at the same position.
`canonTable` computes this, one group at a time:

- a member's references into its own group become relative positions (`CIdx.inner`);
- references to earlier types become their canonical class (`CIdx.canon`);
- a group gets the canonical id of the first group with an equal key.

So `canonTable` decides the equivalence of the specification's closed rec types, provided
every reference points to an earlier group or into the group itself. `Validate.Module`
checks that condition (`typeRefsOk`). A forward reference becomes `CIdx.bad` and makes the
module invalid. Parameter, field and type names do not count.

**Defined-type subtyping** (`defSub`) is the reflexive-transitive closure of the declared
supertypes, taken modulo equivalence. Supertype indices decrease (`Validate.Module` checks
`supertype < x`), so the type index bounds the recursion.

**Exact types.** `exact x <: exact y` iff `x ≡ y`. `exact x <: type y` iff `x <: y`. Bottom
types are below exact types, and `type x` is never below `exact y`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- A type reference in a canonical key. -/
inductive CIdx where
  /-- A member of the same recursion group, by position. -/
  | inner (pos : Nat)
  /-- An earlier type: its canonical group id and position. -/
  | canon (g pos : Nat)
  /-- A forward reference past the group (invalid). -/
  | bad (x : Nat)
  deriving Repr, DecidableEq, Inhabited

section Map
variable {ι κ : Type} (f : ι → κ)

def mapHeap : HeapType ι → HeapType κ
  | .func => .func | .noFunc => .noFunc | .exn => .exn | .noExn => .noExn
  | .cont => .cont | .noCont => .noCont | .extern => .extern | .noExtern => .noExtern
  | .any => .any | .eq => .eq | .i31 => .i31 | .struct => .struct | .array => .array
  | .none => .none | .type i => .type (f i) | .exact i => .exact (f i)

def mapRef (r : RefType ι) : RefType κ := ⟨r.nullable, mapHeap f r.typ⟩

def mapVal : ValType ι Empty → ValType κ Empty
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | .v128 => .v128
  | .ref r => .ref (mapRef f r)
  | .alias a => nomatch a

def mapStorage : StorageType ι Empty → StorageType κ Empty
  | .value t => .value (mapVal f t)
  | .packed p => .packed p

def mapField (t : FieldType ι Empty) : FieldType κ Empty := ⟨t.mutable, mapStorage f t.typ⟩

/-- Map the indices of a subtype and drop its names. -/
def mapSub (s : SubType ι Empty) : SubType κ Empty :=
  { typ := match s.typ with
      | .func ft => .func ⟨ft.params.map (fun p => (none, mapVal f p.2)), ft.results.map (mapVal f)⟩
      | .struct fs => .struct (fs.map fun p => (none, mapField f p.2))
      | .array t => .array (mapField f t)
      | .cont i => .cont (f i)
    supertype := s.supertype.map f, final := s.final,
    descriptor := s.descriptor.map f, describes := s.describes.map f }

end Map

/-- The state of `canonTable`: the classes so far, and the distinct group keys. -/
structure CanonSt where
  tbl : Array (Nat × Nat) := #[]
  keys : Array (List (SubType CIdx Empty)) := #[]

/-- One recursion group: its key closes over the classes of earlier types; it gets the id of
the first group with the same key (a new id if none), and each member its position. -/
def canonStep (st : CanonSt) (g : BRecType) : CanonSt :=
  let base := st.tbl.size
  let n := g.size
  let f : Nat → CIdx := fun x =>
    if h : x < st.tbl.size then .canon st.tbl[x].1 st.tbl[x].2
    else if x < base + n then .inner (x - base) else .bad x
  let key := g.toList.map fun p => mapSub f p.2
  let gid := (st.keys.findIdx? (· == key)).getD st.keys.size
  { tbl := st.tbl ++ ((List.range n).map (gid, ·)).toArray,
    keys := if gid = st.keys.size then st.keys.push key else st.keys }

/-- The canonical class `(group id, position)` of every type index. -/
def canonTable (gs : List BRecType) : Array (Nat × Nat) := (gs.foldl canonStep {}).tbl

/-! ## Binder names

Parameter, field and type names in the type section are annotations: no typing rule
reads them. The validator erases them where it reads the type section. `TypeEnv.ofGroups`
and `checkTypes` work on `eraseRec`, so no verdict depends on a name
(`Names.Thms`: `checkModule_eraseTypes`). This is the decoder's `Norm.recType`.
-/

/-- Erase the parameter and field names of a subtype. -/
def eraseSub (s : BSubType) : BSubType :=
  { s with typ := match s.typ with
      | .func f => .func ⟨f.params.map fun p => (none, p.2), f.results⟩
      | .struct fs => .struct (fs.map fun p => (none, p.2))
      | c => c }

/-- Erase every name of a recursion group. -/
def eraseRec (t : BRecType) : BRecType := t.map fun p => (none, eraseSub p.2)

/-- The defined types of a module and their canonical classes. -/
structure TypeEnv where
  types : Array BSubType := #[]
  canon : Array (Nat × Nat) := #[]

/-- Build the environment from the type section. -/
def TypeEnv.ofGroups (gs : List BRecType) : TypeEnv :=
  let gs := gs.map eraseRec
  { types := (gs.flatMap fun g => g.toList.map (·.2)).toArray, canon := canonTable gs }

namespace TypeEnv
variable (E : TypeEnv)

/-- Two defined types are equivalent. -/
def eqv (x y : Nat) : Bool := x < E.canon.size && y < E.canon.size && E.canon[x]! == E.canon[y]!

/-- `x <: y` for defined types, following declared supertypes (at most `fuel` steps). -/
def defSubN : Nat → Nat → Nat → Bool
  | 0, x, y => E.eqv x y
  | n + 1, x, y => E.eqv x y ||
    match E.types[x]? with
    | some { supertype := some s, .. } => defSubN n s y
    | _ => false

/-- `x <: y` for defined types. -/
def defSub (x y : Nat) : Bool := E.defSubN (x + 1) x y

/-- The composite kind of a defined type, as the top of its hierarchy. -/
def top? (x : Nat) : Option (HeapType Nat) :=
  match E.types[x]? with
  | some { typ := .func _, .. } => some .func
  | some { typ := .struct _, .. } | some { typ := .array _, .. } => some .any
  | some { typ := .cont _, .. } => some .cont
  | none => none

/-- `x <: b` for a defined type and an abstract heap type. -/
def defAbs (x : Nat) (b : HeapType Nat) : Bool :=
  match E.types[x]?, b with
  | some { typ := .func _, .. }, .func => true
  | some { typ := .struct _, .. }, .struct | some { typ := .struct _, .. }, .eq
  | some { typ := .struct _, .. }, .any => true
  | some { typ := .array _, .. }, .array | some { typ := .array _, .. }, .eq
  | some { typ := .array _, .. }, .any => true
  | some { typ := .cont _, .. }, .cont => true
  | _, _ => false

/-- The bottom type below a defined type. -/
def bottom? (x : Nat) : Option (HeapType Nat) :=
  match E.top? x with
  | some .func => some .noFunc
  | some .any => some .none
  | some .cont => some .noCont
  | _ => none

end TypeEnv

/-- Subtyping between abstract heap types. -/
def absSub : HeapType Nat → HeapType Nat → Bool
  | .any, .any | .eq, .eq | .i31, .i31 | .struct, .struct | .array, .array | .none, .none
  | .func, .func | .noFunc, .noFunc | .extern, .extern | .noExtern, .noExtern
  | .exn, .exn | .noExn, .noExn | .cont, .cont | .noCont, .noCont => true
  | .eq, .any | .i31, .eq | .i31, .any | .struct, .eq | .struct, .any
  | .array, .eq | .array, .any => true
  | .none, .any | .none, .eq | .none, .i31 | .none, .struct | .none, .array => true
  | .noFunc, .func | .noExtern, .extern | .noExn, .exn | .noCont, .cont => true
  | _, _ => false

namespace TypeEnv
variable (E : TypeEnv)

/-- Heap-type matching. -/
def heapSub : HeapType Nat → HeapType Nat → Bool
  | .type x, .type y | .exact x, .type y => E.defSub x y
  | .exact x, .exact y => E.eqv x y
  | .type _, .exact _ => false
  | .type x, b | .exact x, b => E.defAbs x b
  | a, .type y | a, .exact y => E.bottom? y == some a
  | a, b => absSub a b

/-- Reference-type matching. -/
def refSub (r s : RefType Nat) : Bool := (!r.nullable || s.nullable) && E.heapSub r.typ s.typ

/-- Value-type matching. -/
def valSub : BValType → BValType → Bool
  | .ref r, .ref s => E.refSub r s
  | .i32, .i32 | .i64, .i64 | .f32, .f32 | .f64, .f64 | .v128, .v128 => true
  | _, _ => false

/-- The top of a heap type's hierarchy (`top_heap_type`). -/
def topOf : HeapType Nat → Option (HeapType Nat)
  | .any | .eq | .i31 | .struct | .array | .none => some .any
  | .func | .noFunc => some .func
  | .extern | .noExtern => some .extern
  | .exn | .noExn => some .exn
  | .cont | .noCont => some .cont
  | .type x | .exact x => E.top? x

end TypeEnv

end Silmaril.Wasm.Wax.Full.Validate
