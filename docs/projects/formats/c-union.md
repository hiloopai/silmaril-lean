# C unions from Lean inductives

Import [CUnion.Derive](../../../Silmaril/Prelude/CUnion/Derive.lean)
where the attribute runs. [CUnion.Thms](../../../Silmaril/Prelude/CUnion/Thms.lean)
provides tag lookup and placement laws without the generator.
To export a derived type, use `public import Silmaril.Prelude.CUnion.Defs`
or `public import Silmaril.Prelude.CUnion.Thms` and a plain
`import Silmaril.Prelude.CUnion.Derive`. The runtime header exports the
tree helpers used by the generated instances.

```lean
open Silmaril

@[c_union]
inductive Number where
  | integer (x : Int64)
  | real (x : Float)

@[c_union tagged UInt16 (numeric = 2, bytes = 7)]
inductive Cell where
  | numeric (x : Number)
  | bytes (count : UInt32) (data : CLayout.Ranked .pointer UInt64)

example : (layoutOf Cell).size = 24 := by decide +kernel
example : (layoutIn ScalarABI.Target.i386SysV Cell).size = 12 := by decide +kernel
example : Cell.tags.index? 7 = some 1 := by decide +kernel
```

The C equivalent on these targets is

```c
typedef union { long long integer; double real; } Number;
typedef struct {
    unsigned short tag;
    union {
        Number numeric;
        struct { unsigned count; void *data; } bytes;
    } payload;
} Cell;
```

## Generated API

* `T.variant x` projects a zero-based constructor index. `T.payload` is the
  union record. `T.record` describes the complete object. Its `layout abi`
  exposes offsets in declaration order. Bare unions have no stored tag.
* `tagged` requires an integer type and a complete table. Named codes stay
  with their constructors when either the entries or the constructors move.
  Use the full name relative to the inductive. For example,
  `(a.b = 31, c.b = 7, «a.b» = 2)` assigns three distinct codes.
  Each name is a single tree label with Lean's escaping preserved.
  A suffix such as `b` matches only a constructor named `b`.
  `tagged UInt16 [2, 7]` uses declaration order.
  Signed and unsigned 8, 16, 32 and 64 bit literals are range-checked
  before conversion. Duplicate codes are rejected. The kernel checks the
  distinctness of the converted values.
* `T.tagValue (T.variant x)` returns the code. `T.tags.injective`,
  `T.tags.index_value` and `T.tags.index_iff` certify the partial inverse.
  Unknown codes return `none`. A successful lookup identifies the arm only.
* `layoutOf T` and `treeOf T` select Linux x86-64 System V unless the
  attribute specifies `layout = profile`. `layoutIn abi T` and `treeIn abi T`
  resolve every leaf in that ABI. Nested objects follow the enclosing
  ABI even when their standalone default differs. The tree records arm
  names, multi-field member names and nested struct labels. Its geometry
  agrees with the selected layout by the tree class law.
* Within each arm, the first occurrence of each explicit field
  name keeps its label. Unnamed binders and later repetitions use
  `field0`, `field1`, etc., by zero-based position. If an explicit label
  occupies that name, the generator tries suffixes `_1`, `_2`, etc.
  Explicit names take priority even when they occur later in the arm.

## Typed payloads and fields

`T.VariantFamily` is a descriptor value of type
`ValueFamily.Descriptor T "variant"`. It identifies the family of constructor payloads.
`T.VariantTag` is a fresh Lean type with a named value for each
constructor. `T.variantAt` and `T.variantIndex` convert between this
type and the existing declaration indices. Both round trips reduce by
`rfl`. The optional `tags = Arm` uses `T.Arm` as
the tag type. It leaves the family key, labels and numeric codes intact.
For qualified names, write `T.VariantTag.a.b` in full.

```lean
example : Cell.variantIndex Cell.VariantTag.bytes = 1 := rfl
example : Cell.tagValue (Cell.variantIndex .bytes) = 7 := rfl

open Silmaril.ValueFamily
abbrev F := Cell.VariantFamily

example : label? F Cell.VariantTag.bytes = some "bytes" := rfl
example : Named F ∧ UniqueLabels F := Cell.variantLabels
example : StoredTags.tags (F := F) (Code := UInt16) = Cell.tags := rfl
example (x : Cell) : pack F (unpack F x) = x := Coproduct.inject_unpack x
example (x : Number) :
    KnownArm.recover? (F := F) Cell.VariantTag.bytes (Cell.numeric x) = none := rfl
```

`FamilyClass`, `LabelsFamilyClass` and `OrderedFamilyClass` let generic
code take the descriptor as an argument. `El F t` is the payload type
at tag `t`. `inject F t` calls the constructor and `getTag F` reports
the semantic alternative. `CheckTag` compares tags without comparing
payloads. Import `Silmaril.Prelude.ValueFamily.Transport` for
`Coproduct.equiv (T := Cell) (F := F) : Cell ≃ Payload F`.

Both coproduct laws come from the inductive's existing decomposition.
A bare union therefore has semantic tags even though its C storage has
no header. Only `tagged` supplies `StoredTags`, using the original code
table in constructor order. These laws apply to Lean values. Raw bytes
and overlap views acquire neither an arm decoder nor a discriminator.

`SlotMap F (CReflect.shapeOf Cell).variants` certifies the counts,
labels and payload types. Its index is definitionally `Cell.variantIndex`.
With `Silmaril.Prelude.ValueFamily.Layout`, query
`SlotMap.variant? F (CReflect.bindingIn abi Cell) Cell.VariantTag.bytes`
for the placed arm. The stored header remains a separate projection.

`T.reflectedArms` decomposes a value into its constructor index and
payload. The payload type is `Unit` for zero fields, the field type
itself for one, and a right-associated product for two or more.
`put_get` reconstructs the original value. `get_put` recovers both the
requested index and the supplied payload. Neither law needs a byte model.

```lean
open Silmaril.CReflect

def bytes? (x : Cell) : Option (UInt32 × CLayout.Ranked .pointer UInt64) :=
  Cell.reflectedArms.get? 1 x

example : (shapeOf Cell).variants.count = 2 := rfl
example : ((shapeOf Cell).fields (1 : Fin 2)).name (1 : Fin 2) = "data" := rfl
example (n : UInt32) (p : CLayout.Ranked .pointer UInt64) :
    (Cell.reflectedFields 1).get (n, p) (1 : Fin 2) = p := rfl
```

The variants and each constructor's fields have separate `Slots`. Their
indices are already `Fin count`, so `toFin` and `fromFin` are identities.
Each field projection returns the type at that index. A unary arm keeps
its binder label in the shape even though its C member stores the field
directly. The enclosing tag has no constructor or payload field index.

## Optional C declaration names

After the optional `tagged` clause, the options can appear in any order.
`c_tag` names the C aggregate. `c_anonymous` explicitly records that it
has no C tag. A typedef alone leaves its C tag unknown.

```lean
@[c_union c_tag = "result" tags = Arm c_typedef = "Result"]
inductive Result where
  | count (n : UInt32)
  | error (n : UInt32)

example : cNameOf Result = .union (.named "result") (some "Result") := rfl
example : CName.Agrees Result Result.VariantFamily := inferInstance
```

For a tagged union, these options name the enclosing C struct. They
do not name its inner union or its integer code type. If either `T` or
the descriptor `(.mk : ValueFamily.Descriptor T "variant")` matches a
registered `HasCName` instance, the generator rejects explicit C name
options before deriving anything. This includes conditional instances
whose premises cannot yet be met. Omit the options to preserve existing
names without asserting agreement.

## Storage and pointer queries

Import `Silmaril.Prelude.CReflect.Projection` for physical projections
and `Silmaril.Prelude.PointerMeta.Full` for metadata consistency checks.

```lean
example : ((bindingOf Cell).field (1 : Fin 2) (1 : Fin 2)).path = [1,1,1] := rfl
example : ((bindingIn ScalarABI.Target.i386SysV Cell).field
    (1 : Fin 2) (1 : Fin 2)).offset = 8 := by decide +kernel
example : PointerFree Number := inferInstance
example : PointerMeta.Full Cell ScalarABI.CScalar := inferInstance
example : (PointerMeta.fields Cell (1 : Fin 2)).direct = [(1 : Fin 2)] := rfl
```

`HasBinding` and `HasBindingIn` check how the ordered slots fit the actual
tree. In the example, the three steps visit the payload, the bytes arm
and the data field. `tag?` projects the separate header. `flatten` uses
the tree's disjunctive normal form. Choosing `numeric` still leaves a
choice inside `Number`.

`CTypeLike` and `CTypeLikeIn` additionally check the tag and field
providers against the placed trees, ignoring display labels, and check
each payload against its ordered tuple type. The default uses the selected
ABI for its children. A packed child preserves its internal placement.
If a provider fails the equality check, the generator reports the missing
certificate and retains the positional binding. Each proof refers to the
particular providers captured during derivation.

`PointerMeta.eitherPaths T` lists direct and indirect pointer fields across
all arms, including those inactive in any particular value. Each constructor
groups its source fields, so it has no additional nominal arm provider.
Even a single field uses its own type's metadata, including any independently
declared arms inside that type. Metadata is resolved at the query site.
Missing child evidence contributes `.unknown`.
A known pointer in another arm still establishes containment. Freedom
requires every stored position to be free, including the tag if present.
`Full` and `FullIn` check agreement with the selected typed geometry.
They do not certify a runtime pointer width or a right to dereference.

## Scope

Supply a nonempty, nonrecursive, monomorphic inductive in `Type`. Fields
must be independent data types with a `CLayout.HasType`. A single field
is used directly. Several fields form a naturally aligned struct. A
nullary arm is an empty struct of size zero and alignment one, a GNU C
extension outside ISO C. A failed derivation rolls back its declarations.

The [C layout rules](c-layout.md) place every arm at offset zero and
include tail padding. A tagged object has an enclosing struct with the
tag first and the payload at its aligned offset. Neither form requires
a codec. Geometry alone proves nothing about valid images, byte order,
pointer validity, C access rules or recovery of payloads.

For explicit byte policies, opt in to
[`c_union_bridge`](c-union-bridge.md) after `c_union`.

## Verify

The [examples](../../../Silmaril/Prelude/CUnion/Examples.lean) nest the cell
inside a row. The [reflection tests](../../../Silmaril/Prelude/CUnion/Reflection/Examples.lean)
cover typed projections, packing, unknown metadata and conflicting providers.
The [value tests](../../../Silmaril/Prelude/CUnion/Value/Examples.lean)
exercise nominal keys, coincident function-valued arms and slot agreement.
The [compiler probe](../../../tests/formats/c-union/Compare.lean) generates
21 C11 assertions per target, including the reflected pointer offset,
and runs the host fixture.

```sh
lake build --wfail +Silmaril.Prelude.CUnion.Axioms +Silmaril.Prelude.CUnion.Diagnostics
tests/formats/c-union/check.sh
lake env leanchecker --fresh Silmaril.Prelude.CUnion.Axioms
```
