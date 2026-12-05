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
