# Wax full lowering: the gc lane

This lane covers garbage-collected data in the typing (T6) and lowering (T8) tracks of
[the full Wax lowering](wasm-wax-full-lowering.md):
- typed references and `null`;
- structs and arrays, including the segment-backed forms and the array methods;
- reference casts and tests;
- `i31` and the `any`/`extern` conversions;
- custom descriptors;
- reference equality;
- subtyping;
- the reference part of `br_on_cast*`.

The reference is `ocsigen/wax` at commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release
`v0.3.0`).

| Module | Contents | Upstream |
| --- | --- | --- |
| `Full.Elab.GC.Types.Defs` | `TypeTable` (declared types with their recursion groups), `equiv`, `declSub`, `heapSub`/`refSub`/`valSub`, `topHeap`, struct/array lookups, `structByFields` | `types.ml` `heap_subtype`/`val_subtype`; `typing.ml` `top_heap_type`, `infer_struct_by_fields` |
| `Full.Elab.GC.Types.Thms` | Reflexivity of every relation, nullable widening, `exact x <: x`, transitivity on the abstract hierarchy | — |
| `Full.Elab.GC.Defs` | The lane: `elab?`, `elabChecked?`, `checkSub`; the hooks `signedCastRef?`, `refEq?`, `arrayMethod?`; `castBranch`, `heapLub`, `diffRef` for `br_on_cast*` | `typing.ml` `subtype`, `cast`, `signed_cast`, `type_cast`, `type_aggregate_access`, `check_instruction`, `type_arith` (reference arms), `type_array_*_call`, `descriptor_reftype`, `heap_lub`, `diff_ref_type` |
| `Full.Compile.Lower.GC.Defs` | `lower?`, `lowerSignedCast?`, `lowerArrayMethod?`, `refEq?`, `castBranchImmediates` | `to_wasm.ml` `instruction`, `br_on_cast_source` |
| `Full.Compile.Lower.GC.Thms` | See "Laws" below | — |
| `Full.Compile.Lower.GC.Tests` | See "Evidence" below | — |

## Interface

The lane plugs into the lane API of #7730 (`Elab.Lane`, `Lower.Lane`):
- `Elab.GC.lane customDescriptors : ElabLane` reads its tables from `ModuleEnv`
  (`GCEnv.ofModuleEnv`); `laneWith` takes them explicitly.
- `Lower.GC.lane (L : LEnv) : LowerLane`.

Both must be registered before the calls lane. The entry points below are what the
lanes are made of, and the hooks other lanes call.

The lane is open-recursive. It takes the dispatcher as a callback (`Recur`, `LRecur`), so
it imports neither `Elab.Body` nor `Lower.Body`, and the dispatcher can call it.

When an entry point that answers `Option` answers `none`, it has not changed the
state. `arrayMethod?` has to type the receiver before it can tell an array method
from a call through a struct field of the same name; in that case it restores the
state before answering `none`.

```lean
-- Elab.GC
structure GCEnv where
  types : TypeTable
  customDescriptors : Bool
  elems : List (String × RefType)  -- the module's element segments
  datas : List String              -- the module's data segments
abbrev Recur := Instr Loc → ElabM TypedInstr
def elab?          : GCEnv → Recur → Instr Loc → ElabM (Option TypedInstr)
def elabChecked?   : GCEnv → Recur → IValType → Instr Loc → Option (ElabM TypedInstr)
def checkSub       : GCEnv → Loc → Cell → IValType → ElabM Unit
def signedCastRef? : GCEnv → Loc → Cell → NumType → ElabM (Option Cell)       -- numeric lane hook
def refEq?         : GCEnv → Loc → Cell → Cell → ElabM (Option Cell)          -- numeric lane hook
def arrayMethod?   : GCEnv → Recur → Instr Loc → ElabM (Option TypedInstr)    -- calls lane hook
def castBranch     : GCEnv → Loc → InferredType → RefType → ElabM (RefType × RefType)  -- control lane
def joinRef?       : GCEnv → Loc → Cell → Cell → ElabM (Option Cell)          -- control lane (block join)
-- Lower.GC (generic in the lowering monad: it reads `Typing`, it throws `String`)
structure LEnv where elems : List String  -- element-segment names (`ctx.elems`)
def lower?               : LEnv → LRecur m → TypedInstr → m (Option (List TInstr))
def lowerSignedCast?     : LRecur m → TypedInstr → Option (m (List TInstr))
def lowerArrayMethod?    : LEnv → LRecur m → TypedInstr → m (Option (List TInstr))
def refEq?               : BinOp → ValType → List TInstr → List TInstr → Option (List TInstr)
def castBranchImmediates : (String → String) → Option ValType → RefType → TRefType × TRefType
```

Wiring into the shared dispatcher is owned by the dispatcher track (#7730). Its
dispatcher already offers casts and reference comparisons to the lanes, and it takes
the reference operations (`Config.refs`) and check modes (`Config.checked`). The gc
lane supplies all three:

```lean
{ lanes := [Control.lane, Methods.lane, Memory.lane, Simd.lane, GC.lane cd, Handlers.lane, Calls.lane]
  refs := GC.refOps cd          -- join (joinRef?), sub (refSub), eq (refEq?)
  checked := [GC.checkedMode cd] }
-- lowering: [..., Lower.GC.lane L, Handlers.lane, Calls.lane]
```

**Check mode's syntactic guard.** `GC.elabChecked?` first tests `GC.constructForm`, a total
match that lists exactly the allocations `construct?` claims (`struct`, `structDefault`,
`structDesc`, `structDefaultDesc`, `string`, `arraySegment`, `array`, `arrayDefault`,
`arrayFixed`). Every other form is declined without entering the partial mutual block
(`checked`, `structFields`, `descOperand`, `construct?`), so proofs can see that check mode
declines it. `Lower.GC.Tests` checks the guard against `construct?` on every `InstrDesc`
constructor, in synthesis and in check position. The mutual block itself is still `partial`.

`Lower.GC.Tests` runs exactly this configuration through `elabWith`/`lowerWith`. The
module driver wires all of it: the registry slots, the custom-descriptors flag (`cd`)
and the element-segment names for the lowering (`LEnv`, #7868), and each type's
recursion group (`ModuleEnv.recGroups`, #7992).

`GCEnv.ofModuleEnv` builds the type table from `ModuleEnv.recGroups` with
`TypeTable.ofRecTypes`. Only an environment that records no groups, such as a
hand-built test environment, falls back to `TypeTable.ofFlat`. That rebuilds the groups
as the smallest runs closed under forward references, which is **not** exact for a
`rec` group whose members do not refer forward: it would split
`rec { type u = {}; type v = {}; }` and then treat `u` as equal to a lone
`type w = {};`, which upstream distinguishes.

The gc lane declines memory, table and segment receivers whatever the order. It must
come before the calls lane.

Ownership (#7730): the reference branches `br_on_null`, `br_on_non_null`, `br_on_cast*`
and `br_on_cast_desc_eq*` belong to the gc lane. Their label side uses the shared
`deliver`/`findLabel`; blocks, labels and joins stay control's.

## Status

| Construct | Status |
| --- | --- |
| `null`, `e!`, `e is r`, `e as r` (also through an alias), `(e : t)` | done |
| `i32`/`i64 as &i31`, `as &extern`; `r as i32_s/u`, `i64_s/u` | done |
| `any.convert_extern`, `extern.convert_any`, and the casts through them | done |
| `{t \| …}` (name written, or inferred from the field set, or from the expected type), punned fields, `{t \| ..}` | done |
| `[t \| v; n]`, `[t \| ..; n]`, `[t \| e, …]`, `a[i]`, `a[i] = v`, `s.f`, `s.f = v`, packed reads under a signed cast | done |
| `[t \| seg @ o; n]` (`array.new_data`/`array.new_elem`) | done |
| `a.length()`, `a.fill(i, v, n)`, `a.copy(i, b, j, n)`, `a.init(seg, d, s, n)` | done (calls-lane hook) |
| `{descriptor(d) \| …}`, `{descriptor(d) \| ..}`, `e.descriptor`, `e as [?]descriptor(d)`, exact types `&!t` | done, gated on custom descriptors |
| `==`/`!=` on references | done (numeric-lane hook) |
| subtyping: abstract hierarchy, declared supertypes, `exact`, iso-recursive equality of declared types | done; see "Type equality" below |
| `br_on_null`, `br_on_non_null`, `br_on_cast`, `br_on_cast_fail`, `br_on_cast_desc_eq*` | done: owned by the gc lane since #7730's ownership decision; labels through the shared `deliver`/`findLabel` |
| block join of references (`join_value_types`) | done (control-lane hook `joinRef?`) |
| casts to an inline function type `&fn(…)` | open, reported: needs a type synthesized by the module lane |
| continuation ascriptions `e as &k` | open, reported: handlers lane |
| string literals `"…"`, `t#"…"` | done, lowered to `array.new_fixed` as upstream's `desugar.ml` does (bytes for `i8`, UTF-16 code units for `i16`; an untyped string uses the last declared `[mut i8]` default type). When no such type is declared, the module lane synthesizes `<string>` (#7894). |
| `tab[i]`, `m.fill(…)`, `d.init(…)` on a table, memory or segment | memory lane. The gc lane declines them whatever the registration order: a name in `ModuleEnv.tables`/`memories`/`elems`/`datas` not shadowed by a local when elaborating, and the memory lane's `<memory>`/`<table>`/… path receivers when lowering. |

### Validity of the type section

`TypeTable.checkDefs` makes upstream's checks on declared types and returns the first
violation, with upstream's message:
- a supertype is declared before;
- a supertype is not final;
- a declared subtype is valid: struct width and depth, field mutability, contravariant
  parameters, covariant results, array element, continuation;
- a descriptor or described type is present exactly when the supertype's is, and is a
  subtype of it;
- a continuation type wraps a function type;
- descriptor clauses: same recursion group, reciprocal, same finality, the described
  type declared first, struct types only.

The 22 type sections of `typedefs.txt` give the reference compiler's verdicts
(`typedefs.sh` → `typedefs.expected`).

### Stack holes in struct literals

Upstream types, slices and emits a struct literal's fields in **declared** order. The shared
`seqWith` binds a statement's holes `_` to stack values in **source** order, before the struct
type is known, and checks "occurs before a hole" on the **order witness**
(`Elab.witnessEvents`): source order, except that a struct literal's holes come before its
emissions, so the order inside a literal is left to the literal. Once the type is resolved,
`Elab.GC.structHoles` handles the struct's own fields:
- it checks "occurs before a hole" across the fields in declared order, counting a pun
  `{x}` as an emitted value and, for `{descriptor(d) | …}`, the descriptor last;
- it rebinds the fields' holes so the `k`-th hole in declared order takes the `k`-th of
  the values bound to them. Only the cells of the struct's own field holes are permuted,
  so other operands of the statement, the descriptor (typed first), nested blocks and
  nested literals (which reorder their own holes) are untouched;
- it does nothing unless the written fields are exactly the declared ones, each once, and
  each of their holes is bound once, so missing, extra and duplicate field errors are
  reported as before.

A fast path keeps literals without holes cheap: `structHoles` returns after one walk of the
literal's operands when none has a hole. Before it, every literal paid two quadratic field
scans (about 4 ms per 800-field literal, compiled). Testing the statement's bound holes
instead would be O(1), but is unsound for a literal outside any statement (a global's
initializer has no bound hole, yet a value emitted before its hole must be reported):
`crossboundary.txt`, `global_initializer`.

`structHoles` checks its fields' subtrees in the **witness** order (`witnessEvents`): a
nested literal's holes (for `{descriptor(d) | …}`, the fields' and the descriptor's) before
its emissions. Each literal then checks only its own level, and a nested level is checked
once, by the nested literal. That list decides whether the literal is rejected. The location it
reports is refined by `structHolesPos`: the first value emitted before a hole with each
field's subtree in declared order (`Elab.declaredOrderEvents`, the field's declared type as
the expected type), so a nested literal no syntax names (an element of an unwritten array in
the field) or a written one reports the value upstream emits first. It keeps the old
location for a descriptor allocation and wherever the declared order is unknown
(`positions.txt`, `let_struct_inner_hole`, `inner_hole_*`).

**Verdicts and positions.** With the statement-wide check on the witness (#8400), the five
former false rejections (`{t| x: 2, y: _}` with `y` declared first, and its nested and
descriptor variants) are accepted with byte-identical output. `Lower.GC.Tests` checks, over
18,252 statements (literals nested two deep, every field order, holes, values and puns, with
an emission before or a hole after the literal) and 11,400 descriptor allocations, that the
witness plus the per-level checks decide exactly the declared rule, and that `beforeHole` is
the witness check; the former source-order check rejected 546 and 157 valid ones. That is
bounded evidence about verdicts, not a general proof.

**The `before_hole` position.** When the hole is outside the literal and the first value
emitted before it lies inside the literal, written out of declared order
(`1; {P| b: 2, a: 1}.a + _`), upstream reports the first value in declared order (8:33), the
witness the first in source order (8:27). `seqWith` still decides with `beforeHole`, before
elaborating, with the same message; only the location comes from `beforeHolePos`:
- `declaredOrderEvents` is a syntax-derived event model: the statement's events with each
  literal's fields in declared order. It is not proved to match elaboration's emission order;
  fixtures check it. It resolves a literal as `construct?` does, through the shared
  `TypeTable.structName?` (written name, then unique field set, then expected type), where
  the expected type is the enclosing literal's field type, or the element type of a written
  array the literal is an element or initial value of (`arrayOperandExpected`: `[A| e, …]`,
  `[A| e; n]`, read with `lookupArray`'s `arrayField?`; the length takes none). An unwritten
  array takes its type as `resolveName` does, from the expected type it gets: here an
  enclosing struct field or array element, or the annotation of a `let` with one annotated
  binding (`letAnnotation?`, as `Elab.Body`'s `let_` arm checks its initializer). The resolver's
  priority is unchanged: this only adds an expected type, the last resort. It is total and
  pure, reading `ModuleEnv.typeTable` (the table `GCEnv.ofModuleEnv` builds) and, for a
  descriptor allocation only, the state at the rejection (`declaredOrderEventsWith` with
  `localDescTarget?`; `declaredOrderEvents` is the stateless model, which resolves none).
- **Fallback.** It returns `none`, and the witness's location is kept, when a literal is
  resolved only by another expected type (a call parameter, a return type, a `let` with
  several bindings),
  for a descriptor allocation whose descriptor is not a bare local settled at an exact
  reference (`localDescTarget?`, which reads the state at the rejection: the innermost
  binding's cell in the store, nothing settled; a non-exact reference, a local not yet
  initialized, a global or a computed operand keep the old position), and for the failures it sees by
  syntax and type lookup: a malformed field shape (fields not exactly the type's, each once),
  a name that is not a declared struct, a type with a descriptor clause. It does not detect
  every literal elaboration rejects: with a field value of the wrong type, `before_hole` is
  still reported first, at the declared-order position. An array name that is not a declared
  array type, or a packed or scalar element type, gives no expected type. An element or struct
  field type written through value-type aliases is expanded by production's `resolveValType`,
  run purely (`resolvedValType?`), with its bound on chains (a cycle) and its unbound-alias
  failure, both giving no expected type (`fieldRefName?`, `expectedName (fieldValType ft)`).
- `beforeHole` and `beforeHolePos` share one rule, `firstBeforeHole`, on the witness and on
  the model respectively.
- `Elab.Lane.Thms`: `beforeHole_failure` (the failing action raises the same message at
  `beforeHolePos` in the state at the rejection, which it does not change),
  `beforeHolePos_fallback` and `declaredOrderEvents_eq`. `GC.Types.Thms`: the
  resolution order of `structName?`.
- Evidence: `positions.txt` (`crossboundary.sh WAX WAX_FULL_LEAN positions.txt`) — the six
  resolvable cases, the written-array cases (`array_element_type`, nullable element, initial
  value, nested written arrays, an ambiguous field set) with array-shape controls (two
  elements, unique field set, written element name, scalar elements), two outside-first
  controls and
  `crossboundary.txt`'s `out_hole_after_reversed` report upstream's position;
  `call_expected_type`, `array_unwritten_in_field` and `descriptor.txt`'s
  `descriptor_typed_by_operand` are pinned as `position`; twelve rejected-literal and
  invalid-array controls keep their verdict. `Lower.GC.Tests` pins the
  reported locations (resolved, fallback, rejected literals) with the types in the module
  environment, and `construct?`'s resolution order.

Evidence (`tests/wax-full/gc/holes/holes.sh WAX WAX_FULL_LEAN`):
- `holes.wax` and `holes_desc.wax` (11 and 2 functions) compile to binaries byte-identical
  to wax v0.3.0's. They include `both_reversed`, where the enclosing and the nested fields
  are both reversed after a statement hole;
- the 12 cases of `rejects.txt` are rejected by both, each with a diagnostic of its listed
  category ("occurs before a hole", or a type mismatch);
- `known.txt` is empty: no false rejection remains.
`Lower.GC.Tests` runs the same cases through `elabFuncWith` and the lowering, and checks
which stack value each hole is bound to, for a same-typed literal and for `both_reversed`.

### Type equality

`TypeTable.equiv` aims to decide iso-recursive type equality as the Wasm type system
defines it. Two names are equal when they sit at the same position of recursion groups
of the same length whose members are equal member by member. Inside a group, a reference
to a member of the same group compares by position; a reference outside it compares by
`equiv` again. Field names are ignored.

Upstream interns recursion groups and compares the resulting ids. **No proof relates
the two for all modules.** The evidence is a set of discriminating fixtures, each
checked against the reference compiler (`iso.sh`, `iso.expected`):
- equal two-member groups;
- the same group with its member names swapped: equality follows the position;
- a one-member group against a two-member group with the same unrolling, rejected both
  ways (equi-recursive equality would accept it);
- a differing member;
- a reference outside the group;
- subtyping through an equal supertype;
- finality.

Known limits:
- `equiv` relies on the table being well formed: a group refers only to itself and to
  earlier groups, as the module lane's checks guarantee. Its fuel is the table size. A
  malformed table makes it answer "not equal", never "equal" by mistake.
- `heapLub` follows upstream's `heap_lub`: it climbs the side whose interned id is
  larger. The id of a name here is the position of the first table entry equal to it,
  which matches interning in declaration order. Only the `boc` fixtures check this.

Equal types are interchangeable for typing only. The lowering never replaces a type name
by an equal one: each immediate is the name written in the source, or the one the typer
resolved for an omitted name. `iso.wax` checks this, and so do `lower_structDefault` and
`castBranchImmediates_target`.

### Differences from upstream

These are deliberate:
- **The first error aborts**, as in the other lanes. Upstream reports the error and
  keeps typing. Error messages are this lane's own; the tests quote upstream's next to
  each rejection.
- **Allocation with an inexact descriptor.** `{descriptor(d) | …}` with an inexact `d`
  is rejected by the gc lane. Upstream rejects it too, but in its Wasm validation step
  rather than in its typer.

### Upstream behaviour kept as is

- **An explicit upcast is still lowered.** `p as &any` emits `ref.cast (ref any)`,
  even though `p` is already an `any`. Plain subsumption emits nothing.
- **Asymmetric merge in `a == null`.** Upstream merges the two operand cells at the
  right operand's type, in both orders. So `a == null` compares against
  `ref.null none`.
- **Segments are chosen by the element type.** The typer picks the element segment
  for a reference element type and the data segment otherwise. The lowering then picks
  the instruction by whether the name is an element segment (`LEnv.elems`), as
  `to_wasm.ml` does.

## Laws

`Elab.GC.Types.Thms` proves:
- reflexivity of `equiv`, `declSub`, `heapSub`, `refSub` and `valSub`;
- nullable widening, and a nullable reference is never non-null;
- `exact x <: x`;
- transitivity of `heapSub` on the abstract heap types.

`Lower.GC.Thms` proves:
- **Lossless immediates:** `heapType`/`refType` are injective up to source locations
  when the remap is injective.
- **Casts:** every reference cast lowers, and a cast within the `any` hierarchy is a
  single `ref.cast` of the lowered target.
- **Boxing and equality:** boxing is `ref.i31`, after a wrap from `i64`. `==`/`!=` on
  references are `ref.eq`/`ref.eq; i32.eqz`, and numeric operands are left alone.
- **Feature gates** (`heapType_proposals_descriptors`): the source gate
  `needsDescriptors` holds exactly when the target checker's rule
  (`Target.HeapType.proposals`) puts custom descriptors on the lowered type. Source and
  target keep their own types and rules; the theorem relates them through `heapType`.
- **Type indices:** the target immediate of a branching cast is the written target,
  and a default allocation names the written type.
- **Residuals:** the residual `diff(rt₁, t)` is below `rt₁`, and it is non-null when
  `t` is nullable.

## Evidence

`Lower.GC.Tests` contains:
- **62 functions**, each matching the reference WAT instruction for instruction. The
  sources are `gc.wax` (with `gc.wat`), `seg.wax`, `desc.wax` (compiled with
  `-X custom-descriptors`) and `iso.wax`.
- **The six `br_on_cast*` source and target immediates** of `boc.wax`, also end to end
  inside the control lane's blocks, with `brnull.wax` and `brdesc.wax` (4 more functions,
  2 rejections).
- **The four reference joins** of `join.wax`, plus the `&extern` join the reference
  compiler rejects.
- **44 rejections**, each one the reference compiler also rejects. Its diagnostic is
  quoted next to each.
- **String literals** of `str.wax`, compared with its desugared form through the binary (`str.wat`), plus two rejections.
- **Unimplemented constructs are reported:** the inline `&fn(…)` cast and the synthesized `<string>` type.
- **The 10 type-equality verdicts** of `iso.expected`.
- **Ownership checks:** `arrayMethod?` and `elab?` leave a non-gc call or cast to the
  next lane, with the state unchanged.

Checking that breaking a golden or a verdict fails the build was done by hand.

```sh
tests/wax-full/gc/golden.sh path/to/wax-linux-x86_64 path/to/SHA256SUMS   # checks the release digest
lake build --wfail Silmaril.Wasm.Wax.Full.Elab.GC.Types.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Thms Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Tests
```

What the script does:
- `golden.sh` recompiles each `.wax` fixture and diffs the result against its `.wat`.
- It reruns `iso.sh`, which prints the reference compiler's verdict on each type pair,
  and diffs the verdicts against `iso.expected`.
- `unfold.py` prints the unfolded lines that the tests compare against.
