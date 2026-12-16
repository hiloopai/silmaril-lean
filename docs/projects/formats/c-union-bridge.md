# Typed byte policies for a derived C union

Apply `c_union_bridge` after [`c_union`](c-union.md) to connect the
original inductive to [certified byte models and views](c-union-rep.md).
The attribute works without codecs. It generates three definitions and
installs no representation, selector or decoder instances.

## From fields to a view

```lean
module
public import Silmaril.Prelude.CUnion.Bridge.Thms
public import Silmaril.Prelude.LayoutRep.Scalar
import Silmaril.Prelude.CUnion.Bridge.Derive

@[expose] public section
open Silmaril Silmaril.CUnion

@[c_union tagged UInt8 [2,7], c_union_bridge]
inductive Cell where
  | tiny (value : UInt8)
  | sample (channel : UInt8) (count : UInt32)

def sample? (x : Cell) : Option (UInt8 × UInt32) := Cell.arms.get? 1 x

def policies (t : ScalarABI.Target) : Cell.arms.Policies (Cell.payload.layout t) :=
  Cell.byArm
    (on_tiny := layoutRepIn t UInt8)
    (on_sample := (Frame.pair (layoutRepIn t UInt8) (layoutRepIn t UInt32)).model)

def cellFrame (t : ScalarABI.Target) : Frame Cell (layoutIn t Cell) :=
  Cell.unionFrame t (policies t) (layoutRepIn t UInt8)

instance (t : ScalarABI.Target) : HasLayoutRepIn t Cell := ⟨(cellFrame t).model⟩
instance : HasLayoutRep Cell := ⟨layoutRepIn ScalarABI.Target.x86_64SysV Cell⟩
abbrev CellView := View (layoutRep Cell)
def observe (x : Cell) : CellView := view (layoutRep Cell) x
```

Installing these instances is optional. To compare different byte policies
for one type, keep the frames separate and use `View f.model` directly.
The default instance must match the declaration's selected layout. The
[worked example](../../../Silmaril/Prelude/CUnion/Bridge/Examples.lean)
selects i386 for the default and also uses an explicit ABI throughout.

## Generated API

* `T.arms` aliases the codec-free `T.reflectedArms` from `c_union`.
  It describes the fields at `T.variant x`. Nullary constructors use
  `Unit`, one field stays unwrapped, and multiple fields form a right-associated
  product in binder order. `get` and `put` have two kernel-checked inverse laws.
  `get?_eq_some_iff` says that projection at index `i` returns `some v` exactly
  when `put i v` reconstructs the input. Give a concrete result type as in
  `sample?` when using the fields with other typeclasses.
* `T.byArm` builds a dependent table in declaration order. Each argument
  can also be named by prefixing the full relative constructor name
  with `on_`. For example, `a.b` and `«a.b»` use `on_a.b` and
  `«on_a.b»` respectively. Use the same table builder for
  policies, selectors or proofs. A policy describes all valid images of
  the constructor's fields at the full resolved member layout.
* `T.unionFrame abi policies` builds a bare frame. A tagged declaration
  takes one more argument, a model of the declared integer type at the
  resolved tag slot. The frame uses `T.payload`, `T.record`, `T.variant`
  and the declared codes directly. It works with any
  `[ABI.Aligned abi ScalarABI.CScalar]` given matching policies.

`Frame.pair` places two supplied field models in a natural C struct using
the existing C placement rules. It preserves nested padding. For larger
flat arms, supply a policy for the entire tuple at the declared slot.
Nesting pairs can change C offsets and tail padding. The adapter checks
the slot's size and alignment. The choice of byte order and the meaning
of a user-supplied policy remain the caller's responsibility.

## Guarantees

`Arms.valid_put`, `meaningful_put` and `encode_put` identify the active
images, in-range mask and optional encoding of a reconstructed value.
`Arms.selector` requires a selector for every supplied policy.
`Frame.selector` assembles an image with zero-filled outer padding.
Validity permits arbitrary padding consistent with the submodels.

To prove arm disjointness, supply a `Discriminator` that recovers the
integer on **every** valid header image of each declared code.
`T.tags.reader T.variant codes` composes it with the proved table inverse.
Pass the result to `frame.fixedTag`. The resulting discriminator proves
`Disjoint`, so `View.project` can report the arm of a quotient value.

Tag recovery does not validate malformed objects or recover fields.
The lossless field projection operates on the original inductive. The
quotient preserves the full image sets and in-range masks. Different
views may share an image, including inside a tagged object's bare arm.
No C access permission follows.

## Checks

```sh
lake build --wfail +Silmaril.Prelude.CUnion.Bridge.Axioms
tests/formats/c-union-bridge/check.sh
for m in Defs Thms Derive Examples Tests; do
  SILMARIL_REPLAY_MODULE=Silmaril.Prelude.CUnion.Bridge.$m lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit 1
done
```

The [tests](../../../Silmaril/Prelude/CUnion/Bridge/Tests.lean) include
wrong alignment and tag type, lost tag information, rollback, a bare pun
between distinct views, and explicit padding. The [host check](../../../tests/formats/c-union-bridge/Compare.lean)
compares only meaningful bytes with GCC and Clang on x86-64 Linux.
