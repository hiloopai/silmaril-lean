module

public import Silmaril.Wasm.Wax.Full.Elab.Calls.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Types.Defs

@[expose] public section

/-! # The gc lane: references, structs, arrays, casts

The typing rules of `src/lib-wax/typing.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) for garbage-collected data:

| Construct | Upstream | Here |
| --- | --- | --- |
| `null` | `instruction`, `Null` | `elab?` |
| `e!` | `instruction`, `NonNull` | `elab?` |
| `e is &t` | `type_cast`, `Test` | `elab?` |
| `e as &t`, `(e : t)` | `type_cast`, `cast` | `elab?` |
| `e as i32_s` on a packed read or a reference | `signed_cast` | `signedCastRef?` (hook) |
| `{t \| f: e, …}`, `{t \| ..}`, `[t \| e; n]`, `[t \| ..; n]`, `[t \| e, …]` | `check_instruction` | `elab?`, `elabChecked?` |
| `e.f`, `e.f = v`, `a[i]`, `a[i] = v` | `type_aggregate_access` | `elab?` |
| `a == b`, `a != b` on references | `type_arith` | `refEq?` (hook) |
| subsumption | `subtype` | `checkSub` |

The lane is open-recursive: every entry point takes the dispatcher (`Recur`) used
for the operands, so it does not depend on the dispatcher (`Elab.Body`) and the
dispatcher can call it. `elab?` answers `none` for an instruction the lane does
not own.

Deliberate differences from upstream:
* The first error aborts (as in the other lanes); upstream reports and recovers.
* Declared types are compared by name up to iso-recursive equivalence
  (`TypeTable.equiv`), not through interned ids. No proof relates the two in general;
  `docs/projects/wasm/wasm-wax-full-gc.md` lists the discriminating fixtures checked
  against the reference compiler.

Also here: the custom-descriptor forms (`{descriptor(d) | …}`, `e.descriptor`,
`e as descriptor(d)`), gated on `customDescriptors` like exact types; the
segment-backed allocation `[t | seg @ o; n]` and the array methods (`arrayMethod?`,
a hook for the calls lane); and the reference part of `br_on_cast*`
(`castBranch`, for the control lane, which owns labels).

Not handled here (each is reported, never accepted):
* casts to an inline function type `&fn(…)` (they need a synthesized type, which the
  module lane mints) and continuation ascriptions `e as &k` (handlers lane);
* an untyped string literal in a module that declares no `[mut i8]` default string
  type (upstream synthesizes `<string>`; that is a module field, the module lane's).
  Other strings are lowered here to `array.new_fixed`, as `desugar.ml` does, since
  the text target has no `String` node;
* table receivers `tab[i]` (the memory lane, which the dispatcher consults first).
-/

namespace Silmaril.Wasm.Wax.Full.Elab.GC

/-- What the gc lane reads beyond `ModuleEnv`. -/
structure GCEnv where
  types : TypeTable := []
  /-- The `custom-descriptors` feature: allocations are typed with an exact reference,
  and exact types and the descriptor forms are allowed. -/
  customDescriptors : Bool := false
  /-- The element segments with their element types, and the data segment names: the
  module lane's tables (`ctx.elems`, `ctx.datas`), read by the segment-backed forms. -/
  elems : List (String × RefType) := []
  datas : List String := []
  deriving Inhabited

/-- The dispatcher, for operands. -/
abbrev Recur := Instr Loc → ElabM TypedInstr

def vt (t : ValType) : InferredType := .valtype ⟨t, none⟩
def ref (nullable : Bool) (h : HeapType) : ValType := .ref ⟨nullable, h⟩

/-- The single value of an expression. -/
def single (i : TypedInstr) : ElabM Cell :=
  match i.info.cells.toList with
  | [c] => pure c
  | _ => fail i.info.loc "expected one value"

/-- A typed node for the source instruction `i`. -/
def node (i : Instr Loc) (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr :=
  .mk d ⟨cells, i.info⟩ i.hints

/-- `subtype` without the block-inference (`collecting`) bookkeeping, which belongs to
the control lane: a value of cell `c` is accepted at `expected`. A flexible literal,
`null`, or an unknown value is settled at the expected type. -/
def checkSub (G : GCEnv) (loc : Loc) (c : Cell) (expected : IValType) : ElabM Unit := do
  let settle : ElabM Bool := do setT c (.valtype expected); pure true
  let ok ← match ← getT c, expected.typ with
    | .valtype t, e => pure (G.types.valSub t.typ e)
    | .number, .i32 | .number, .i64 | .number, .f32 | .number, .f64
    | .int, .i32 | .int, .i64 | .float, .f32 | .float, .f64
    | .largeInt, .i64 | .largeInt, .f32 | .largeInt, .f64 => settle
    | .null, .ref r => if r.nullable then settle else pure false
    | .unknown, _ => settle
    | .unknownRef, .ref _ => settle
    | .error, _ | .collecting _, _ => pure true
    | _, _ => pure false
  unless ok do fail loc "type mismatch"

/-- `require_feature … Custom_descriptors`. -/
def requireDescriptors (G : GCEnv) (loc : Loc) : ElabM Unit :=
  unless G.customDescriptors do fail loc "this uses the custom-descriptors feature, which is not enabled"

/-- The source heap types that only the custom-descriptors proposal allows. The
target's own rule is `Target.HeapType.proposals`; `Lower.GC.Thms` proves the two
agree through the lowering. -/
def needsDescriptors : HeapType → Bool
  | .exact _ => true
  | _ => false

/-- Every type a written reference type names is declared; an exact type needs
custom descriptors (`heaptype` in `typing.ml`). -/
def checkHeap (G : GCEnv) (h : HeapType) : ElabM Unit := do
  match h with
  | .type_ x | .exact x =>
    unless (G.types.lookup x.desc).isSome do fail x.loc s!"the type `{x.desc}` is not bound"
  | _ => pure ()
  if needsDescriptors h then requireDescriptors G (match h with | .exact x => x.loc | _ => ⟨0, 0⟩)

/-- A declared field's value type, packed fields read as `i32` (`unpack_type`). -/
def fieldValType (f : FieldType) (loc : Loc) : ElabM IValType :=
  match f.typ with
  | .value v => resolveValType loc v
  | .packed _ => pure ⟨.i32, none⟩

/-- `field_read_type`: a packed field reads as `int8`/`int16`, which only a signed cast
consumes. -/
def fieldReadType (f : FieldType) (loc : Loc) : ElabM Cell := do
  match f.typ with
  | .value v => fresh (.valtype (← resolveValType loc v))
  | .packed .i8 => fresh .int8
  | .packed .i16 => fresh .int16

/-- `exact_named_type`: the declared type an expected reference type names. -/
def expectedName : Option IValType → Option Ident
  | some ⟨.ref ⟨_, .type_ x⟩, _⟩ | some ⟨.ref ⟨_, .exact x⟩, _⟩ => some x
  | _ => none

/-- The declared type a reference value points to (`Type`/`Exact`), its kind checked. -/
def receiver (G : GCEnv) (loc : Loc) (c : Cell) (k : Kind) (what : String) : ElabM String := do
  match ← getT c with
  | .valtype ⟨.ref ⟨_, .type_ x⟩, _⟩ | .valtype ⟨.ref ⟨_, .exact x⟩, _⟩ =>
    if G.types.isKind k x.desc then pure x.desc else fail loc s!"expected {what}"
  | .unknown | .unknownRef | .error => fail loc "the type of this operand is unknown"
  | _ => fail loc s!"expected {what}"

/-- `construction_result`: the reference an allocation of `name` yields, checked
against the expectation. -/
def constructionResult (G : GCEnv) (loc : Loc) (name : Ident) (expected : Option IValType) :
    ElabM Cell := do
  let c ← fresh (vt (ref false (if G.customDescriptors then .exact name else .type_ name)))
  if let some e := expected then checkSub G loc c e
  return c

/-- The construction's type name: written, else from the expectation. -/
def resolveName (name : Option Ident) (expected : Option IValType) (loc : Loc) (what : String) :
    ElabM Ident :=
  match name <|> expectedName expected with
  | some n => pure n
  | none => fail loc s!"cannot infer the {what} type; write it"

def lookupStruct (G : GCEnv) (n : Ident) : ElabM (List (Ident × FieldType)) := do
  match G.types.lookup n.desc with
  | none => fail n.loc s!"the type `{n.desc}` is not bound"
  | some _ => match G.types.structFields? n.desc with
    | some fs =>
      if fs.any (·.1.desc == spliceFieldName) then fail n.loc "a `..` splice reached the gc lane unexpanded"
      else pure fs
    | none => fail n.loc "expected a struct type"

/-- `require_no_descriptor`: a type with a `descriptor` clause is allocated only with
a descriptor operand. -/
def requireNoDescriptor (G : GCEnv) (n : Ident) (loc : Loc) : ElabM Unit := do
  if let some d := G.types.lookup n.desc then
    if d.sub.descriptor.isSome then
      fail loc "a type with a descriptor must be allocated with a descriptor: {descriptor(d) | …}"

/-- `descriptor_reftype`: the reference type a descriptor operand of type
`&?(exact) y`, with `y describes x`, stands for: `&?(exact) x`, at the written
nullability. -/
def descriptorTarget (G : GCEnv) (loc : Loc) (c : Cell) (nullable : Bool) : ElabM RefType := do
  let none_ {α} : ElabM α := fail loc "this descriptor instruction requires a type that has a descriptor"
  match ← getT c with
  | .valtype ⟨.ref ⟨_, h⟩, _⟩ =>
    let (y, exact) ← match h with
      | .type_ y => pure (y, false)
      | .exact y => pure (y, true)
      | _ => none_
    match (G.types.lookup y.desc).bind (·.sub.describes) with
    | some x => pure ⟨nullable, if exact then .exact x else .type_ x⟩
    | none => none_
  | _ => none_

def lookupArray (G : GCEnv) (n : Ident) : ElabM FieldType := do
  match G.types.lookup n.desc with
  | none => fail n.loc s!"the type `{n.desc}` is not bound"
  | some _ => match G.types.arrayField? n.desc with
    | some f => pure f
    | none => fail n.loc "expected an array type"

/-- The segment an `array.new_elem`/`array.init_elem` (reference elements) or
`array.new_data`/`array.init_data` (other elements) reads, and its compatibility
(`check_elem_subtype`). -/
def checkSegment (G : GCEnv) (seg : Ident) (f : FieldType) (loc : Loc) : ElabM Unit :=
  match f.typ with
  | .value (.ref dst) => match G.elems.lookup seg.desc with
    | none => fail seg.loc s!"the element segment `{seg.desc}` is not bound"
    | some src =>
      unless G.types.refSub src dst do
        fail loc "the element type of the segment is not compatible with the array's"
  | _ =>
    unless G.datas.contains seg.desc do fail seg.loc s!"the data segment `{seg.desc}` is not bound"

/-- Whether a declared type is the default string type `<string>` up to equality: a
final `(array (mut i8))` with no supertype or descriptor, alone in its group. -/
def isDefaultString (T : TypeTable) (n : String) : Bool :=
  match T.lookup n with
  | some d => T.groupSize d.group == 1 && d.sub.final && d.sub.supertype.isNone &&
      d.sub.descriptor.isNone && d.sub.describes.isNone &&
      match d.sub.typ with
      | .array ⟨true, .packed .i8⟩ => true
      | _ => false
  | none => false

/-- The declared type an untyped string is built with: the last default string type
(`desugar.ml` keeps the last one). -/
def defaultString (T : TypeTable) : Option String :=
  (T.filter (isDefaultString T ·.name)).getLast?.map (·.name)

/-- UTF-16 code units of a UTF-8 byte string (`Unicode.utf16_code_units`). -/
def utf16Units (bytes : List UInt8) : Option (List Nat) :=
  let ba := ByteArray.mk bytes.toArray
  if h : ba.IsValidUTF8 then
    some ((String.fromUTF8 ba h).toList.flatMap fun c =>
      let v := c.toNat
      if v < 0x10000 then [v]
      else let w := v - 0x10000; [0xD800 + w / 0x400, 0xDC00 + w % 0x400])
  else none

/-! ### Stack holes in a struct literal

`seqWith` binds a statement's holes to stack values in **source** order (`holeEvents`),
and checks `before_hole` in that order. A struct literal is typed and emitted in the
**declared** field order (upstream's `check_instruction` folds over the declared fields,
and `to_wasm`'s `struct_field_args` emits them so; `Lower.GC.fieldArgs` does the same).
Once the type is resolved, `structHoles` makes the two agree for the struct's own fields:
it checks `before_hole` across the fields in declared order (a punned field `{x}` is an
emitted `x`), and rebinds the fields' holes so that the `k`-th hole in declared order
takes the `k`-th of the values `seqWith` bound to them.

Its scope is the struct's own field operands: the rebinding is a permutation of exactly
the cells bound to the fields' hole locations, so holes of other operands of the
statement, of a descriptor (bound to the trailing stack values), and of nested blocks are
untouched. A nested struct literal reorders its own holes the same way when it is
elaborated. It does nothing unless the written fields are exactly the declared ones,
each once, and each of their holes is bound exactly once, so the missing, extra and
duplicate field errors below are reported as before.

`seqWith`'s own `before_hole` check runs before the struct is elaborated, on the order
witness (`Elab.witnessEvents`): it groups a literal's holes before its emissions, so it
leaves the checks inside a literal to this one, in declared order. A literal whose source
order puts an emitted field before a hole that the declared order puts first
(`{t| x: 2, y: _}` with `y` declared first) is accepted, as upstream accepts it.
-/

/-- The source locations of an operand tree's holes, in emission order. -/
def holeLocs (v : Instr Loc) : List Loc :=
  (holeEvents v).filterMap fun (b, l) => if b then some l else none

/-- Whether an operand tree has a hole of its statement (`holeEvents`). -/
def hasHole (v : Instr Loc) : Bool := (holeEvents v).any (·.1)

/-- Whether the written fields are exactly the declared ones, each written once. -/
def exactFields (decl : List (Ident × FieldType)) (fields : List (Ident × Option (Instr Loc))) : Bool :=
  let ns := fields.map (·.1.desc)
  ns.length == decl.length && decl.all (fun d => ns.count d.1.desc == 1)

/-- The written field for a declared one. -/
def fieldFor (fields : List (Ident × Option (Instr Loc))) (n : Ident) : Option (Ident × Option (Instr Loc)) :=
  fields.find? (·.1.desc == n.desc)

/-- The emission events of a struct literal's operands in declared order: each field's
operand tree (a pun is one emitted value), then the trailing descriptor, if any. A nested
literal inside a field contributes its witness order (`witnessEvents`): its own fields are
checked when it is elaborated, so each level is checked exactly once, by its own literal.
This list decides the rejection; `structHolesPos` only refines the reported location. -/
def declaredEvents (decl : List (Ident × FieldType)) (fields : List (Ident × Option (Instr Loc)))
    (trailing : Option (Instr Loc)) : List (Bool × Loc) :=
  decl.flatMap (fun (n, _) => match fieldFor fields n with
    | some (_, some v) => witnessEvents v
    | some (p, none) => [(false, p.loc)]
    | none => []) ++ (trailing.map witnessEvents).getD []

/-- The location `structHoles` reports once `declaredEvents` has rejected the literal at `l`:
the first value emitted before a hole when each field's subtree is read in declared order
(`Elab.declaredOrderEvents`, the field's declared type as the expected type, aliases expanded
by `Elab.resolvedValType?`), so that a nested literal no syntax names, such as an element of
an unwritten array filling the field, is read in its type's order, as upstream emits it.
Location only: the rejection is decided by `declaredEvents`. It is `l` when a field's subtree
has no such order (`declaredOrderEvents` gives `none`), for a descriptor allocation
(`trailing`), or when the declared order shows no value before a hole. -/
def structHolesPos (T : TypeTable) (env : ModuleEnv) (decl : List (Ident × FieldType))
    (fields : List (Ident × Option (Instr Loc))) (trailing : Option (Instr Loc)) (l : Loc) : Loc :=
  if trailing.isSome then l else
  let resolve := resolvedValType? env
  let evs := decl.mapM fun (n, ft) => match fieldFor fields n with
    | some (_, some v) => declaredOrderEvents T resolve (fieldRefName? resolve ft) v
    | some (p, none) => some [(false, p.loc)]
    | none => some []
  ((evs.map List.flatten).bind firstBeforeHole).getD l

/-- `with_holes` for a struct literal, in declared field order (see above). -/
def structHoles (T : TypeTable) (decl : List (Ident × FieldType))
    (fields : List (Ident × Option (Instr Loc))) (trailing : Option (Instr Loc)) :
    ElabM Unit := do
  -- Fast path: only a literal whose operands (fields or trailing descriptor) contain a hole
  -- needs the field scans below; deciding it is one walk of the operands. (A test of the
  -- statement's bound holes, `holes.isEmpty`, would be O(1) but is not sound here: a literal
  -- outside any statement, such as a global's initializer, has no bound holes yet must still
  -- report a value emitted before its hole, as upstream does: `global_initializer`.)
  unless (fields.any fun (_, w) => w.any hasHole) || trailing.any hasHole do return
  unless exactFields decl fields do return
  -- `before_hole`, across the fields in declared order.
  let ev := declaredEvents decl fields trailing
  if let some k := ev.findIdx? (!·.1) then
    if (ev.drop k).any (·.1) then
      fail (structHolesPos T (← read) decl fields trailing ev[k]!.2)
        "This expression occurs before a hole `_`."
  -- Rebind the fields' holes in declared order.
  let src := fields.flatMap fun (_, w) => (w.map holeLocs).getD []
  if src.isEmpty then return
  let dcl := decl.flatMap fun (n, _) => match fieldFor fields n with
    | some (_, some v) => holeLocs v
    | _ => []
  let hs := (← get).holes
  unless src.all (fun l => src.count l == 1 && hs.countP (·.1 == l) == 1) do return
  let cells := src.filterMap fun l => hs.lookup l
  let m := dcl.zip cells
  modify fun s => { s with holes := s.holes.map fun (l, c) => (l, (m.lookup l).getD c) }

mutual

/-- Elaborate `i` where a value of type `e` is expected (`typed_check`): a construction
takes its type name from `e`; anything else is elaborated and then checked. -/
partial def checked (G : GCEnv) (recur : Recur) (e : IValType) (i : Instr Loc) : ElabM TypedInstr := do
  match construct? G recur (some e) i with
  | some m => m
  | none =>
    let i' ← recur i
    checkSub G i.info (← single i') e
    return i'

/-- The field values of a struct allocation, checked in declaration order against
their declared types; a punned field `{x}` is checked as `x` and stays punned. -/
partial def structFields (G : GCEnv) (recur : Recur) (loc : Loc) (decl : List (Ident × FieldType))
    (fields : List (Ident × Option (Instr Loc))) : ElabM (List (Ident × Option TypedInstr)) := do
  let mut out := #[]
  for (fname, fty) in decl do
    match fields.find? (·.1.desc == fname.desc) with
    | none => fail loc s!"missing field `{fname.desc}`"
    | some (n, w) =>
      let v' ← checked G recur (← fieldValType fty loc) (w.getD (.mk (.get n) n.loc {}))
      out := out.push (n, w.map fun _ => v')
  return out.toList

/-- A descriptor operand of an allocation: typed, required exact (as `struct.new_desc`
requires in Wasm), and the struct type it describes. -/
partial def descOperand (G : GCEnv) (recur : Recur) (d : Instr Loc) : ElabM (TypedInstr × Ident) := do
  let d' ← recur d
  let c ← single d'
  let t ← descriptorTarget G d.info c false
  match t.typ with
  | .exact x => return (d', x)
  | _ => fail d.info "the descriptor of an allocation must have an exact type"

/-- The allocations, in synthesis (`expected = none`) or checking position. -/
partial def construct? (G : GCEnv) (recur : Recur) (expected : Option IValType) (i : Instr Loc) :
    Option (ElabM TypedInstr) :=
  let loc := i.info
  match i.desc with
  | .struct ty fields => some do
    let name ← match G.types.structName? ty (fields.map (·.1.desc)) loc (expectedName expected) with
      | some n => pure n
      | none => fail loc "cannot infer the struct type; write it"
    let decl ← lookupStruct G name
    requireNoDescriptor G name loc
    if fields.length > decl.length then
      fail loc s!"the struct provides {fields.length} fields, its type has {decl.length}"
    structHoles G.types decl fields none
    let out ← structFields G recur loc decl fields
    return node i (.struct ty out) #[← constructionResult G loc name expected]
  | .structDefault ty => some do
    let name ← resolveName ty expected loc "struct"
    let decl ← lookupStruct G name
    unless decl.all (fieldHasDefault ·.2) do fail name.loc "a field of this type has no default value"
    requireNoDescriptor G name loc
    return node i (.structDefault ty) #[← constructionResult G loc name expected]
  | .structDesc d fields => some do
    requireDescriptors G loc
    -- The exact descriptor determines the field types, but runs after the fields.
    -- Only the described type name from G.types is needed across a rollback.
    let ((d', x), out) ← Calls.trailingOperand loc (descOperand G recur d)
      (fun p => pure p.2) fun name => do
        let decl ← lookupStruct G name
        if fields.length != decl.length then
          fail loc s!"the struct provides {fields.length} fields, its type has {decl.length}"
        structHoles G.types decl fields (some d)
        structFields G recur loc decl fields
    return node i (.structDesc d' out) #[← constructionResult G loc x expected]
  | .structDefaultDesc d => some do
    requireDescriptors G loc
    let (d', x) ← descOperand G recur d
    let decl ← lookupStruct G x
    unless decl.all (fieldHasDefault ·.2) do fail loc "a field of this type has no default value"
    return node i (.structDefaultDesc d') #[← constructionResult G loc x expected]
  | .string ty bytes => some do
    -- `String` of `check_instruction`, then `desugar.ml`'s `string_expr`: the
    -- literal becomes `array.new_fixed` of its encoded elements.
    let name ← match (ty <|> expectedName expected).filter (!isDefaultString G.types ·.desc) with
      | some n => pure n
      | none => match defaultString G.types with
        | some d => pure ⟨d, loc⟩
        | none => fail loc "not elaborated yet: this string needs the synthesized `<string>` type, which the module lane declares"
    let f ← lookupArray G name
    let units ← match f.typ with
      | .packed .i8 => pure (bytes.map (·.toNat))
      | .packed .i16 => match utf16Units bytes with
        | some us => pure us
        | none => fail loc "this string is not valid Unicode"
      | .value _ => fail loc "a string builds an array of i8 or i16"
    let elems ← units.mapM fun u => do
      return (.mk (.int (toString u)) ⟨#[← fresh (vt .i32)], loc⟩ {} : TypedInstr)
    return node i (.arrayFixed (some name) elems) #[← constructionResult G loc name expected]
  | .arraySegment ty seg off len => some do
    let name ← resolveName ty expected loc "array"
    let f ← lookupArray G name
    let off' ← recur off
    let len' ← recur len
    checkSub G off.info (← single off') ⟨.i32, none⟩
    checkSub G len.info (← single len') ⟨.i32, none⟩
    checkSegment G seg f loc
    return node i (.arraySegment ty seg off' len') #[← constructionResult G loc name expected]
  | .array ty init len => some do
    let name ← resolveName ty expected loc "array"
    let f ← lookupArray G name
    let init' ← checked G recur (← fieldValType f loc) init
    let len' ← recur len
    checkSub G len.info (← single len') ⟨.i32, none⟩
    return node i (.array ty init' len') #[← constructionResult G loc name expected]
  | .arrayDefault ty len => some do
    let name ← resolveName ty expected loc "array"
    let f ← lookupArray G name
    let len' ← recur len
    checkSub G len.info (← single len') ⟨.i32, none⟩
    unless fieldHasDefault f do fail name.loc "the element type has no default value"
    return node i (.arrayDefault ty len') #[← constructionResult G loc name expected]
  | .arrayFixed ty elems => some do
    let name ← resolveName ty expected loc "array"
    let f ← lookupArray G name
    let et ← fieldValType f loc
    let elems' ← elems.mapM (checked G recur et)
    return node i (.arrayFixed ty elems') #[← constructionResult G loc name expected]
  | _ => none

end

/-- `cast` for a reference target: whether a value of cell `c` can be cast to `r`,
settling a flexible operand (a literal boxed as `i31`, a `null`). -/
def castable (G : GCEnv) (c : Cell) (r : RefType) : ElabM Bool := do
  let boxes := match r.typ with | .i31 | .extern => true | _ => false
  let top := G.types.topHeap r.typ
  match ← getT c with
  | .number | .int => if boxes then do setT c (vt .i32); pure true else pure false
  | .largeInt => if boxes then do setT c (vt .i64); pure true else pure false
  | .null =>
    if let some t := top then setT c (vt (ref true t))
    pure true
  | .valtype ⟨.i32, _⟩ | .valtype ⟨.i64, _⟩ => pure boxes
  | .valtype ⟨.ref ity, _⟩ =>
    let sub (h : HeapType) := G.types.refSub ity ⟨true, h⟩
    let same := match top with | some t => sub t | none => true
    pure <| same || match r.typ with
      | .extern => sub .any
      | .any => sub .extern
      | _ => (sub .extern && top == some .any) || (sub .any && top == some .extern)
  | .unknown | .error | .unknownRef | .collecting _ => pure true
  | _ => pure false

/-- The reference type a cast target stands for, if it is one (an alias expanded). -/
def refTarget (loc : Loc) (t : ValType) : ElabM (Option (RefType × IValType)) := do
  let it ← resolveValType loc t
  match it.typ with
  | .ref r => pure (some (r, it))
  | _ => pure none

/-- `e as t` for a reference target `t` (possibly an alias of one). -/
def castRef (G : GCEnv) (recur : Recur) (i v : Instr Loc) (t : ValType) : ElabM TypedInstr := do
  let loc := i.info
  match ← refTarget loc t with
  | none => fail loc "not a reference cast"
  | some (r, it) =>
    checkHeap G r.typ
    if G.types.topHeap r.typ == some .cont then
      fail loc "not elaborated yet: a continuation ascription is owned by the handlers lane"
    let v' ← recur v
    unless ← castable G (← single v') r do fail loc "this value cannot be cast to the target type"
    return node i (.cast v' (.valtype t)) #[← fresh (.valtype it)]

/-- The forms `construct?` claims: the allocations. This is a total syntactic dispatch, listing
exactly the arms of `construct?` that return `some`; its fallback `_ => none` covers the rest.
Check mode (`elabChecked?`) and `claim?` test it before entering the partial mutual block: on
every other form, check mode declines and `claim?` skips the allocation probe (its remaining
arms still claim the other gc forms), so proofs need not evaluate `construct?` there.
`Compile/Lower/GC/Tests.lean` compares it with `construct?` on every recognized form and on
non-construction forms. -/
def constructForm : InstrDesc Loc → Bool
  | .struct .. | .structDefault .. | .structDesc .. | .structDefaultDesc .. | .string ..
  | .arraySegment .. | .array .. | .arrayDefault .. | .arrayFixed .. => true
  | _ => false

/-- The constructs whose ownership is decided by their syntax alone. -/
def claim? (G : GCEnv) (recur : Recur) (i : Instr Loc) : Option (ElabM TypedInstr) :=
  let loc := i.info
  -- `construct?` (partial) claims exactly the `constructForm` forms, so it is entered only on
  -- those; every other form goes to the arms below, as before. This keeps `claim?` total.
  match (if constructForm i.desc then construct? G recur none i else none) with
  | some m => some m
  | none => match i.desc with
  | .null => some do return node i .null #[← fresh .null]
  | .nonNull v => some do
    let v' ← recur v
    let c ← single v'
    let r ← match ← getT c with
      | .valtype ⟨.ref r, _⟩ => fresh (vt (.ref ⟨false, r.typ⟩))
      | .unknown | .unknownRef | .null => fresh .unknownRef
      | .error => pure c
      | _ => fail v.info "expected a reference"
    return node i (.nonNull v') #[r]
  | .test v rt => some do
    checkHeap G rt.typ
    let v' ← recur v
    match G.types.topHeap rt.typ with
    | some .cont => fail loc "a continuation type cannot be tested"
    | some t => checkSub G v.info (← single v') ⟨ref true t, none⟩
    | none => pure ()
    return node i (.test v' rt) #[← fresh (vt .i32)]
  -- A cast to a continuation type is an ascription, the handlers lane's.
  | .cast v (.valtype (.ref r)) =>
    if G.types.topHeap r.typ == some .cont then none else some (castRef G recur i v (.ref r))
  | .cast _ (.functype ..) => some do
    fail loc "not elaborated yet: a cast to an inline function type needs a synthesized type (module lane)"
  | .structGet v f => some do
    let v' ← recur v
    let n ← receiver G v.info (← single v') .struct "a struct"
    match (G.types.structFields? n).bind (·.find? (·.1.desc == f.desc)) with
    | some (_, ft) => return node i (.structGet v' f) #[← fieldReadType ft f.loc]
    | none => fail f.loc s!"there is no field named `{f.desc}`"
  | .structSet v f x => some do
    let v' ← recur v
    let n ← receiver G v.info (← single v') .struct "a struct"
    match (G.types.structFields? n).bind (·.find? (·.1.desc == f.desc)) with
    | some (_, ft) =>
      unless ft.mutable do fail f.loc s!"the field `{f.desc}` is immutable"
      let x' ← checked G recur (← fieldValType ft f.loc) x
      return node i (.structSet v' f x') #[]
    | none => fail f.loc s!"there is no field named `{f.desc}`"
  | .arrayGet a ix => some do
    let a' ← recur a
    let ix' ← recur ix
    checkSub G ix.info (← single ix') ⟨.i32, none⟩
    let n ← receiver G a.info (← single a') .array "an array"
    let f ← lookupArray G ⟨n, a.info⟩
    return node i (.arrayGet a' ix') #[← fieldReadType f a.info]
  | .arraySet a ix x => some do
    let a' ← recur a
    let ix' ← recur ix
    checkSub G ix.info (← single ix') ⟨.i32, none⟩
    let n ← receiver G a.info (← single a') .array "an array"
    let f ← lookupArray G ⟨n, a.info⟩
    unless f.mutable do fail a.info "the array is immutable"
    let x' ← checked G recur (← fieldValType f a.info) x
    return node i (.arraySet a' ix' x') #[]
  | .getDescriptor v => some do
    requireDescriptors G loc
    let v' ← recur v
    let c ← single v'
    let r ← match ← getT c with
      | .valtype ⟨.ref ⟨_, .type_ t⟩, _⟩ | .valtype ⟨.ref ⟨_, .exact t⟩, _⟩ =>
        let exact := match ← getT c with | .valtype ⟨.ref ⟨_, .exact _⟩, _⟩ => true | _ => false
        match (G.types.lookup t.desc).bind (·.sub.descriptor) with
        | some dn => fresh (vt (ref false (if exact then .exact dn else .type_ dn)))
        | none => fail v.info "this descriptor instruction requires a type that has a descriptor"
      | .error => pure c
      | .unknown | .unknownRef => fail v.info "the type of this operand is unknown"
      | _ => fail v.info "expected a struct"
    return node i (.getDescriptor v') #[r]
  | .castDesc v nullable d => some do
    requireDescriptors G loc
    let v' ← recur v
    let d' ← recur d
    let r ← descriptorTarget G loc (← single d') nullable
    unless ← castable G (← single v') r do fail v.info "this value cannot be cast to the target type"
    return node i (.castDesc v' nullable d') #[← fresh (vt (.ref r))]
  | .string _ _ => none
  | _ => none

/-- Elaborate a gc construct; `none`, with the state untouched, for an instruction the
lane does not own: a numeric `as` (also through an alias of a numeric type), or an
ascription of a hole. -/
def elab? (G : GCEnv) (recur : Recur) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  match claim? G recur i with
  | some m => return some (← m)
  | none => match i.desc with
    | .cast v (.valtype (.alias a)) =>
      -- Resolving the alias only reads the module environment.
      match ← refTarget i.info (.alias a) with
      | some (r, _) =>
        if G.types.topHeap r.typ == some .cont then return none
        return some (← castRef G recur i v (.alias a))
      | none => return none
    -- `(e : t)` at a reference type: subsumption with the gc relation. A numeric
    -- ascription, or one of a hole, is the core's.
    | .cast v (.ascribed t) =>
      if v.desc matches .hole then return none
      match ← refTarget i.info t with
      | some (_, it) =>
        let v' ← checked G recur it v
        return some (node i (.cast v' (.ascribed t)) #[← fresh (.valtype it)])
      | none => return none
    | _ => return none

/-- A construction where a value of type `e` is expected; `none` if `i` is not one. Forms that
are not constructions (`constructForm`) are declined without entering `construct?`. -/
def elabChecked? (G : GCEnv) (recur : Recur) (e : IValType) (i : Instr Loc) :
    Option (ElabM TypedInstr) :=
  if constructForm i.desc then construct? G recur (some e) i else none

/-- Hook for the numeric lane's signed casts (`signed_cast`): when the operand is a
packed read (`int8`/`int16`) or a reference, the result cell of `e as t_s`/`t_u`;
`none` when the operand is not a gc value. -/
def signedCastRef? (G : GCEnv) (loc : Loc) (c : Cell) (t : NumType) : ElabM (Option Cell) := do
  let result : ElabM (Option Cell) := do
    some <$> fresh (vt (match t with | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64))
  let toInt := match t with | .i32 | .i64 => true | _ => false
  match ← getT c with
  | .int8 | .int16 =>
    if toInt then result else fail loc "a packed value converts only to i32 or i64"
  | .valtype ⟨.ref r, _⟩ =>
    if toInt && G.types.refSub r ⟨true, .any⟩ then result
    else fail loc "this value cannot be cast to the target type"
  | .null =>
    if toInt then do setT c (vt (ref true .any)); result
    else fail loc "this value cannot be cast to the target type"
  | _ => pure none

/-- Hook for `==`/`!=` (`type_arith`, the reference arms): when either operand is a
reference, check both are `eqref`s and return the `i32` result; `none` for a numeric
comparison. -/
def refEq? (G : GCEnv) (loc : Loc) (c1 c2 : Cell) : ElabM (Option Cell) := do
  let t1 ← getT c1
  let t2 ← getT c2
  let isRef : InferredType → Bool
    | .valtype ⟨.ref _, _⟩ | .null | .unknownRef => true
    | _ => false
  unless isRef t1 || isRef t2 do return none
  let eqref (r : RefType) : ElabM Unit :=
    unless G.types.refSub r ⟨true, .eq⟩ do fail loc "operand types do not match the operator"
  match t1, t2 with
  | .valtype ⟨.ref a, _⟩, .valtype ⟨.ref b, _⟩ => do eqref a; eqref b
  -- Upstream merges the two cells at the right operand's type, in both orders.
  | .valtype ⟨.ref a, _⟩, .null => do eqref a; mergeT c1 c2 t2
  | .null, .valtype ⟨.ref b, _⟩ => do eqref b; mergeT c1 c2 t2
  | .valtype ⟨.ref a, _⟩, .unknownRef | .unknownRef, .valtype ⟨.ref a, _⟩ => eqref a
  | .unknownRef, .unknownRef | .unknownRef, .null | .null, .unknownRef | .null, .null => pure ()
  | .valtype ⟨.ref a, _⟩, .unknown | .valtype ⟨.ref a, _⟩, .error => do mergeT c1 c2 t1; eqref a
  | .unknown, .valtype ⟨.ref b, _⟩ | .error, .valtype ⟨.ref b, _⟩ => do mergeT c1 c2 t2; eqref b
  | .null, .unknown | .null, .error | .unknown, .null | .error, .null =>
    mergeT c1 c2 (vt (ref true .eq))
  | .unknownRef, .unknown | .unknownRef, .error | .unknown, .unknownRef | .error, .unknownRef =>
    mergeT c1 c2 .unknownRef
  | _, _ => fail loc "operand types do not match the operator"
  return some (← fresh (vt .i32))

/-- The array bulk methods the gc lane owns: `a.length()`, `a.fill(i, v, n)`,
`a.copy(i, b, j, n)`, `a.init(seg, d, s, n)`. -/
def arrayMethodArity : String → Option Nat
  | "length" => some 0
  | "fill" => some 3
  | "copy" => some 4
  | "init" => some 4
  | _ => none

/-- Hook for the calls lane (`call_instruction`): an array method call
`a.m(args)`. `none`, with the state restored, when the call is not one: another
method name or arity, or a receiver that is a struct declaring a field `m`
(`method_is_struct_field`), which is an indirect call through that field. -/
def arrayMethod? (G : GCEnv) (recur : Recur) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  let .call (.mk (.structGet a meth) finfo fhints) args := i.desc | return none
  let some arity := arrayMethodArity meth.desc | return none
  unless args.length == arity do return none
  let saved ← (MonadState.get : ElabM State)
  let a' ← recur a
  let ca ← single a'
  let ta ← getT ca
  if let .valtype ⟨.ref ⟨_, .type_ t⟩, _⟩ := ta then
    if ((G.types.structFields? t.desc).getD []).any (·.1.desc == meth.desc) then
      set saved
      return none
  if let .valtype ⟨.ref ⟨_, .exact t⟩, _⟩ := ta then
    if ((G.types.structFields? t.desc).getD []).any (·.1.desc == meth.desc) then
      set saved
      return none
  let callee : TypedInstr := .mk (.structGet a' meth) ⟨#[], finfo⟩ fhints
  let i32 : IValType := ⟨.i32, none⟩
  let index (j : Instr Loc) : ElabM TypedInstr := do
    let j' ← recur j
    checkSub G j.info (← single j') i32
    return j'
  -- The written array type behind the receiver, mutable for the writing methods.
  let target (mutable : Bool) : ElabM FieldType := do
    let n ← receiver G a.info ca .array "an array"
    let f ← lookupArray G ⟨n, a.info⟩
    if mutable && !f.mutable then fail a.info "the array is immutable"
    return f
  match meth.desc, args with
  | "length", [] =>
    match ta with
    | .valtype ⟨.ref ⟨_, .type_ _⟩, _⟩ | .valtype ⟨.ref ⟨_, .exact _⟩, _⟩ => discard <| target false
    | .null | .valtype ⟨.ref ⟨_, .array⟩, _⟩ | .valtype ⟨.ref ⟨_, .none⟩, _⟩ | .error => pure ()
    | _ => fail a.info "this operation cannot be applied to a value of this type"
    return some (node i (.call callee []) #[← fresh (vt .i32)])
  | "fill", [j, v, n] =>
    let j' ← index j
    let v' ← recur v
    let n' ← index n
    let f ← target true
    checkSub G v.info (← single v') (← fieldValType f v.info)
    return some (node i (.call callee [j', v', n']) #[])
  | "copy", [j, b, k, n] =>
    let j' ← index j
    let b' ← recur b
    let k' ← index k
    let n' ← index n
    let f ← target true
    let src ← receiver G b.info (← single b') .array "an array"
    let g ← lookupArray G ⟨src, b.info⟩
    let ok := match g.typ, f.typ with
      | .packed p, .packed q => p == q
      | .value u, .value w => G.types.valSub u w
      | _, _ => false
    unless ok do fail b.info "the source and destination array element types are incompatible"
    return some (node i (.call callee [j', b', k', n']) #[])
  | "init", [seg, d, s, n] =>
    let .get segName := seg.desc
      | fail i.info "`init` names a data or element segment as its first argument"
    let d' ← index d
    let s' ← index s
    let n' ← index n
    let f ← target true
    checkSegment G segName f a.info
    let seg' : TypedInstr := .mk (.get segName) ⟨#[], seg.info⟩ seg.hints
    return some (node i (.call callee [seg', d', s', n']) #[])
  | _, _ => do set saved; return none

/-! ## Branching casts (shared with the control lane)

`br_on_cast l t e` and `br_on_cast_fail l t e` are typed by the control lane, which
owns labels. The reference part is here: the source immediate `rt₁` is the least
upper bound of the operand's type and the target (`val_lub`), and the value that
does not take the cast continues at `diff(rt₁, t)` (`diff_ref_type`). -/

/-- The reference part of `br_on_cast`/`br_on_cast_fail` on an operand of type `op`
and target `t`: the source immediate `rt₁` and the residual `diff(rt₁, t)`. A
`br_on_cast` branches with `t` and falls through with the residual;
a `br_on_cast_fail` branches with the residual and falls through with `t`. -/
def castBranch (G : GCEnv) (loc : Loc) (op : InferredType) (t : RefType) :
    ElabM (RefType × RefType) := do
  checkHeap G t.typ
  if G.types.topHeap t.typ == some .cont then fail loc "a continuation type cannot be cast"
  match op with
  | .valtype ⟨.ref r, _⟩ =>
    match refLub G.types t r with
    | some src => return (src, diffRef src t)
    | none => fail loc "this value cannot be cast to the target type"
  | .unknown | .unknownRef => return (t, diffRef t t)
  | .null => let src := { t with nullable := true }; return (src, diffRef src t)
  | _ => fail loc "expected a reference"

/-- WAX validates a match's re-lowered casts against the recovered scrutinee
(`br_cast_compatible`). Check here so WAT emission also rejects invalid immediates.
For a bottom source, `br_on_cast_source` substitutes each target heap in turn.
The preceding fall-through heap must then fit the new source. -/
def checkMatchCasts (G : GCEnv) (loc : Loc) (c : Cell) (pats : List MatchPattern) : ElabM Unit := do
  let src ← match ← getT c with
    | .valtype ⟨.ref r, _⟩ => pure r
    | .null => pure { typ := .none, nullable := true }
    | .unknownRef => pure { typ := .none, nullable := false }
    | _ => fail loc "Expected reference."
  let mut heap := src.typ
  for pat in pats do
    if let .matchCast _ rt := pat then
      if isBottom src.typ then
        unless G.types.heapSub heap rt.typ do fail loc "incompatible match cast operand"
        heap := rt.typ
      else
        let compatible := if G.customDescriptors then G.types.topHeap rt.typ == G.types.topHeap src.typ
          else G.types.refSub rt src
        unless compatible do
          fail loc "Type mismatch: the first type must be a supertype of the second one."

/-- Hook for the control lane's block join (`join_value_types`, the reference arms):
when either value is a reference, the cell of their least upper bound; `none` when
neither is (a numeric join). A fresh cell is returned for two concrete references,
as upstream does, so the exits keep their own types: an exit's value may be an
allocation whose lowering reads its own type name. -/
def joinRef? (G : GCEnv) (loc : Loc) (a b : Cell) : ElabM (Option Cell) := do
  let ta ← getT a
  let tb ← getT b
  let isRef : InferredType → Bool
    | .valtype ⟨.ref _, _⟩ | .null | .unknownRef => true
    | _ => false
  unless isRef ta || isRef tb do return none
  match ta, tb with
  | _, .unknown => do mergeT a b ta; return some a
  | .unknown, _ => do mergeT a b tb; return some b
  | _, .error => return some a
  | .error, _ => return some b
  | .unknownRef, .unknownRef => do mergeT a b .unknownRef; return some a
  | .valtype ⟨.ref _, _⟩, .unknownRef | .null, .unknownRef => do setT b ta; return some a
  | .unknownRef, .valtype ⟨.ref _, _⟩ | .unknownRef, .null => do setT a tb; return some b
  | .null, .null => do mergeT a b .null; return some a
  | .valtype x, .valtype y =>
    if x.alias.isSome && x.alias == y.alias then return some b
    match x.typ, y.typ with
    | .ref r, .ref s => match refLub G.types r s with
      | some l => return some (← fresh (vt (.ref l)))
      | none => fail loc "the branches of this construct have different types"
    | _, _ => fail loc "the branches of this construct have different types"
  | .valtype ⟨.ref r, _⟩, .null => do
    let c ← fresh (vt (.ref { r with nullable := true }))
    setT b (← getT c); return some c
  | .null, .valtype ⟨.ref r, _⟩ => do
    let c ← fresh (vt (.ref { r with nullable := true }))
    setT a (← getT c); return some c
  | _, _ => fail loc "the branches of this construct have different types"

/-! ## Branches on references (`type_branch`: `Br_on_null`, `Br_on_non_null`,
`Br_on_cast*`, `Br_on_cast_desc_eq*`)

Owned by the gc lane (#7730's ownership decision); the label side uses the shared
`deliver`/`findLabel`. The operand may carry several values: the reference is the last,
the values below it travel with the branch (`split_on_last_type`). -/

/-- The values below the operand's reference, and the reference's cell. -/
def splitLast (i : TypedInstr) : ElabM (Array Cell × Cell) := do
  let cs := i.info.cells
  match cs.back? with
  | some c => return (cs.pop, c)
  | none => fail i.info.loc "this branch needs a reference operand"

/-- Deliver `vals` to `l`; the values that continue below the fall-through value: the
label's declared types (minus the last) when it has them, else the operand's own. -/
def branchTo (h : Hooks) (loc : Loc) (l : Label) (below vals : Array Cell) : ElabM (Array Cell) := do
  deliver h loc l vals
  match ((← get).labels[← findLabel l]!).targets with
  | some ts => return ts.pop
  | none => return below

/-- The non-null form of a reference operand (`e!` typing): `none` if not a reference. -/
def nonNullOf (c : Cell) : ElabM (Option Cell) := do
  match ← getT c with
  | .valtype ⟨.ref r, _⟩ => return some (← fresh (vt (.ref ⟨false, r.typ⟩)))
  | .unknown | .unknownRef | .null => return some (← fresh .unknownRef)
  | .error => return some c
  | _ => return none

/-- The branch source can be wider than the operand's own result. A singleton
sequence carries the source and emits the child once, with its original annotation.
Keep WAX's contextual typing where it uses the branch context to supply an
instruction immediate (e.g. [alias casts](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml#L1362-L1365)). -/
def castOperand (v : TypedInstr) (below : Array Cell) (src : Cell) : TypedInstr :=
  let a := annot (below.push src) v.info.loc
  match v.desc with
  | .null | .select .. | .cast _ (.valtype (.alias _)) | .cast _ (.functype ..) | .castDesc ..
  | .structDesc .. | .structDefaultDesc .. | .struct none _ | .structDefault none
  | .array none .. | .arrayDefault none _ | .arrayFixed none _ | .arraySegment none ..
  | .string none _ => .mk v.desc a v.hints
  | _ => .mk (.sequence [v]) a {}

def elabBranch? (G : GCEnv) (h : Hooks) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  let loc := i.info
  let recur := h.elabInstr
  match i.desc with
  | .brOnNull l v =>
    let v' ← recur v
    let (below, c) ← splitLast v'
    let some nn ← nonNullOf c | fail v.info "expected a reference"
    let prefix_ ← do deliver h loc l below; pure below
    return some (node i (.brOnNull l v') (prefix_.push nn))
  | .brOnNonNull l v =>
    let v' ← recur v
    let (below, c) ← splitLast v'
    let nn ← match ← getT c with
      | .null => fresh (vt (ref false .none))
      | _ => match ← nonNullOf c with
        | some nn => pure nn
        | none => fail v.info "expected a reference"
    let rest ← branchTo h loc l below (below.push nn)
    return some (node i (.brOnNonNull l v') rest)
  | .brOnCast l t v | .brOnCastFail l t v =>
    let fail_ := i.desc matches .brOnCastFail ..
    let v' ← recur v
    let (below, c) ← splitLast v'
    let (src, residual) ← castBranch G v.info (← getT c) t
    let srcC ← match ← getT c with
      -- WAX keeps a polymorphic source. Only the fall-through has a
      -- concrete residual. Lowering falls back to each cast's own target.
      | .unknown | .unknownRef | .error => pure c
      | _ => fresh (vt (.ref src))
    let tC ← fresh (vt (.ref t))
    let resC ← fresh (vt (.ref residual))
    let (onBranch, onFall) := if fail_ then (resC, tC) else (tC, resC)
    let rest ← branchTo h loc l below (below.push onBranch)
    let v'' := castOperand v' below srcC
    let d := if fail_ then InstrDesc.brOnCastFail l t v'' else .brOnCast l t v''
    return some (node i d (rest.push onFall))
  | .brOnCastDescEq l nullable v d | .brOnCastDescEqFail l nullable v d =>
    let fail_ := i.desc matches .brOnCastDescEqFail ..
    requireDescriptors G loc
    let v' ← recur v
    let d' ← recur d
    let t ← descriptorTarget G loc (← single d') nullable
    let (below, c) ← splitLast v'
    let residual ← match ← getT c with
      | .valtype ⟨.ref r, _⟩ =>
        if (refLub G.types t r).isNone then fail v.info "this value cannot be cast to the target type"
        pure (diffRef r t)
      | .unknown | .unknownRef => pure (diffRef t t)
      | _ => fail v.info "expected a reference"
    let tC ← fresh (vt (.ref t))
    let resC ← fresh (vt (.ref residual))
    let (onBranch, onFall) := if fail_ then (resC, tC) else (tC, resC)
    let rest ← branchTo h loc l below (below.push onBranch)
    let dd := if fail_ then InstrDesc.brOnCastDescEqFail l nullable v' d' else .brOnCastDescEq l nullable v' d'
    return some (node i dd (rest.push onFall))
  | _ => return none

/-! ## The lane (`Elab.Lane` API) -/

/-- The gc lane's view of the module tables. The type table is built from the recorded
recursion groups (`ModuleEnv.recGroups`, `TypeTable.ofRecTypes`); an environment that
does not record them falls back to reconstructing groups from the flat list
(`TypeTable.ofFlat`). The same table (`ModuleEnv.typeTable`) gives the `before_hole`
position. -/
def GCEnv.ofModuleEnv (env : ModuleEnv) (customDescriptors : Bool) : GCEnv :=
  { types := env.typeTable, customDescriptors, elems := env.elems, datas := env.datas }

/-- Whether `i` is an access or method call on a memory, table or segment name not
shadowed by a local (`table_receiver`, `memory_receiver`, `segment_receiver`): the
memory lane's (#7748). -/
def memoryReceiver? (i : Instr Loc) : ElabM Bool := do
  let recv? : Option Ident := match i.desc with
    | .arrayGet (.mk (.get x) _ _) _ | .arraySet (.mk (.get x) _ _) _ _ => some x
    | .call (.mk (.structGet (.mk (.get x) _ _) _) _ _) _ => some x
    | _ => none
  let some x := recv? | return false
  if ((← get).locals.lookup x.desc).isSome then return false
  let env ← read
  return (env.tables.lookup x.desc).isSome || (env.memories.lookup x.desc).isSome ||
    (env.elems.lookup x.desc).isSome || env.datas.contains x.desc

/-- Run `k`; when it declines, restore the state, so the lane declines without
changing state even after typing an operand to decide. -/
def tentatively {α : Type} (k : ElabM (Option α)) : ElabM (Option α) := do
  let saved ← get
  let r ← k
  if r.isNone then set saved
  return r

/-- A signed cast of a reference or a packed struct/array read (`signed_cast`), decided
after typing the operand; declined with the state restored otherwise. -/
def tentativelySigned (G : GCEnv) (recur : Recur) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  let .cast v (.signedtype t s strict) := i.desc | return none
  tentatively do
    let v' ← recur v
    match ← signedCastRef? G i.info (← single v') t with
    | some c => return some (node i (.cast v' (.signedtype t s strict)) #[c])
    | none => return none

/-- The gc lane, for `Elab.Registry`, reading its tables through `env`. It must come before the calls lane (array
methods before calls through struct fields). Casts and `==`/`!=` reach it only if the
dispatcher offers them to the lanes before its numeric arms (requested on #7730): it
claims a cast to a reference type outright, and a signed cast or a comparison only when
an operand turns out to be a reference or a packed read, declining otherwise with the
state restored. -/
def laneWith (env : ModuleEnv → GCEnv) : ElabLane where
  name := "gc"
  run hooks i := do
    let G := env (← read)
    let recur := hooks.elabInstr
    -- A memory, table or segment receiver is the memory lane's: decline, whatever the
    -- registration order.
    if ← memoryReceiver? i then return none
    if let some t ← arrayMethod? G recur i then return some t
    if let some t ← elab? G recur i then return some t
    if let some t ← elabBranch? G hooks i then return some t
    match i.desc with
    -- A narrow read of a memory (`m.load8(p) as i32_s`) is the memory lane's
    -- (`atomic_narrow_load_width`), even though it is typed `int8`.
    | .cast v (.signedtype _ _ _) =>
      if ← memoryReceiver? v then return none
      tentativelySigned G recur i
    | .binOp op a b =>
      match op.desc with
      | .eq | .ne => tentatively do
        let a' ← recur a
        let b' ← recur b
        match ← refEq? G op.loc (← single a') (← single b') with
        | some c => return some (node i (.binOp op a' b') #[c])
        | none => return none
      | _ => return none
    | _ => return none

/-- The reference operations of the shared dispatcher (`Elab.Lane.RefOps`), reading the
tables through `env`: the join (`joinRef?`), reference subtyping (`refSub`) and
`ref.eq` (`refEq?`). -/
def refOpsWith (env : ModuleEnv → GCEnv) : RefOps where
  join loc a b := do joinRef? (env (← read)) loc a b
  sub _ c e := do
    match ← getT c, e.typ with
    | .valtype ⟨.ref r, _⟩, .ref r' => return some ((env (← read)).types.refSub r r')
    | _, _ => return none
  eq loc a b := do refEq? (env (← read)) loc a b
  matchCasts loc c pats := do checkMatchCasts (env (← read)) loc c pats

/-- The check mode (`Config.checked`): an allocation where a value of type `e` is
expected takes its type name from `e`. -/
def checkedWith (env : ModuleEnv → GCEnv) : Hooks → IValType → Instr Loc → ElabM (Option TypedInstr) :=
  fun h e i => do
    match elabChecked? (env (← read)) h.elabInstr e i with
    | some m => return some (← m)
    | none => return none

/-- Everything the integrator registers for the gc lane, over the module tables:
`{ cfg with lanes := … ++ [GC.lane cd] ++ …, refs := GC.refOps cd, checked := [GC.checked cd] }`. -/
def refOps (customDescriptors : Bool := false) : RefOps :=
  refOpsWith (GCEnv.ofModuleEnv · customDescriptors)
def checkedMode (customDescriptors : Bool := false) : Hooks → IValType → Instr Loc → ElabM (Option TypedInstr) :=
  checkedWith (GCEnv.ofModuleEnv · customDescriptors)

/-- The gc lane over the module tables (`GCEnv.ofModuleEnv`). -/
def lane (customDescriptors : Bool := false) : ElabLane :=
  laneWith (GCEnv.ofModuleEnv · customDescriptors)

end Silmaril.Wasm.Wax.Full.Elab.GC
