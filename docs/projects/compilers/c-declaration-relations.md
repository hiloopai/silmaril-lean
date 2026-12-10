# C-like declaration relations

`Silmaril.Data.Layout.Relations` relates finite by-value declarations at a typed
module boundary. It is a component for clients such as the SQLite formalization.
It imports the shared [C object layout](../systems/data.md) machinery and uses the [typed
bag API](module-translation.md) from [#5746][bag-pr]. Related work includes the
source-linked C word fixture [#5718][word-pr] and the checked SQLite state and
dispatch examples [#5723][state-pr].

## Declaration and layout contracts

- `Ty` is an unfolded tree of signed and unsigned C integer ranks from
  `char` through `long long`, fixed arrays, structs, unions and enums. A tag
  labels an occurrence. Sharing a declaration means reusing its tree. The syntax
  has no references, so by-value cycles are unrepresentable. C name lookup,
  tag coalescing and namespace validation are outside this model.
- `Structural names` is independent of ABI. It preserves integer rank and
  signedness, array count, aggregate kind, member order and count, and ordered
  enumerator values. `Names.exact` requires equal names. A caller can instead
  supply a left-to-right tag map and member and enumerator name maps scoped
  by the left tag. Both policies preserve list order.
  `structuralCheck_sound` turns acceptance into this inductive judgment.
- `AbiProfile` supplies a `DataModel` with well-formed scalar shapes and an
  explicit `EnumPolicy`. `layout` rejects missing or zero-sized integer
  shapes, zero-count arrays, empty records, and empty or duplicate member
  and enumerator names. Enum layout requires `.int32`, a model `int` shape
  of 4 bytes aligned to 4, and every declared value in the signed 32-bit
  interval. Enumerator names must be distinct. Values may alias.
- `layout_sound` derives `LaysOut` from a successful computation. This
  inductive judgment requires admission evidence and one recursive layout
  derivation per field or array element. Its record rule also requires
  `PlaceWF` from the shared layout library, including in-bounds aligned
  slots, ordered disjointness for structs and zero offsets for unions.
  The proof derives these properties for every record from the profile's
  scalar shape assumptions.
- `LayoutRelated p q` requires a common `ObjectLayout` with a derivation at
  each endpoint. It compares size, alignment and immediate record slots at
  every node in declaration preorder. Array elements appear once, with
  their size giving the stride. `layoutCheck_sound` proves this relation
  on acceptance. `checkProfiles_sound` proves structural correspondence and
  layout agreement for every pair in a supplied nonempty list. Each pair
  can pick the same profile at both endpoints or compare two profiles.

## x86-64 SysV LP64 and padding

`sysvLP64` uses the shared x86-64 System V scalar table. Ordinary fields are
placed at their natural alignment after the preceding field. The record
alignment is the largest member alignment. Struct size rounds the last
member end up to that alignment. Union alternatives all start at zero and
size rounds up the largest member extent. Arrays use element alignment and
a stride equal to the full element size. The enum policy here covers the
4-byte layout subset with signed-32-bit enumerators. It specifies geometry
only, leaving carrier signedness and value encoding outside the model.
The rules are scoped to type and member layout. They exclude extra alignment
of standalone array variables, implementation object-size limits, packed
or over-aligned declarations, bit-fields, pointers, flexible or variable-length
arrays, and enum modes such as short enums or unknown underlying layout.
The ABI reference is *System V Application Binary Interface, AMD64 Architecture
Processor Supplement*, version 1.0, edited by H.J. Lu et al., §3.1.2,
commit `e1ce098331da5dbd66e1ffc74162380bcc213236`.
The linked TeX source has SHA-256
`2d42f2ab76b99a3b8456e6bc07e18314e85991119f72db90ca1175328e27b705`.
[psABI source][psabi]

`mem_directPadding` characterizes `Observation.directPadding` as bytes inside
the record outside the full extent of every immediate member. For a struct,
this includes gaps between slots and final rounding
(`struct_tail_is_padding`). For a union, `union_directPadding_iff` identifies
the range from the largest member size up to the rounded size, excluding the
end. A nested member retains its own padding observations. For example,
`Packet` byte 5 lies in the first `Cell` and is interior padding of that
`Cell`. It is inside the direct extent of the `cells` member. With the
`number` alternative selected, `Choice` byte 4 lies outside that alternative
but inside the `raw` alternative. Only bytes 5 through 7 are direct union
padding. The predicate classifies offsets. Byte values, zero-initialization
and active union alternatives require separate evidence.

## Typed bag boundary

Use `Ty` for `CrossVocabulary.Syntax.Ty`. Set `Arrow.types` to
`structuralTypes names` for declaration correspondence or to
`abiTypes names p q` for correspondence with layout at selected profiles.
`mem_abiTypes_of_checkProfiles` turns a check and a list membership proof
into the corresponding sort fact. `CrossVocabulary.Profile.rel` lifts it to
the ordered input and output lists. The client supplies declaration and body
fibers, and any semantic relation on runtime values.

The `typed_bag_import` fixture uses this adapter for a named type row, a single
import and its owning definition. The caller's declaration fiber also checks
a separate payload label. Body semantics, value representation, endianness,
wire validity, native argument and return classification, register/stack
handoff and calling-convention compatibility require their own evidence.

## Fixtures and reproduction

| Lean fixture | Checked observation |
| --- | --- |
| `packet_check`, `packet_agrees` | Renamed declarations pass x86-64/x86-64, i386/i386 and x86-64/i386. |
| `packet_layout`, `cell_layout`, `choice_layout` | Size/alignment are 44/4, 12/4 and 8/4. Member offsets and direct padding are checked in each case. |
| `packet_nested`, `second_payload_offset` | The two-element array has size 24 and stride 12. The second payload starts at byte 20. |
| `long_structural`, `long_same_profile`, `long_mixed_profile_rejected`, `long_layout_disagrees` | The same signed `long` agrees when each pair uses one profile on both sides. It has shape 8/8 on x86-64 and 4/4 on i386, so the mixed pair has no common layout derivation. |
| Rejection fixtures | Reordered members, changed enumerator values, missing enum policy, out-of-range enumerators, malformed declarations and an empty profile list. |

```sh
lake build --wfail +Silmaril.Data.Layout.Relations.Thms +Silmaril.Data.Layout.Relations.Checks
make check CHECK_TARGETS='+Silmaril.Data.Layout.Relations.Checks'

for mod in Silmaril.Data.Layout.Relations.Defs \
  Silmaril.Proofs.Data.Layout.Relations.Soundness \
  Silmaril.Data.Layout.Relations.Thms \
  Silmaril.Data.Layout.Relations.Bag \
  Silmaril.Data.Layout.Relations.Checks; do
  SILMARIL_REPLAY_MODULE="$mod" lake env lean -DwarningAsError=true \
    tools/compiler-explorer/Replay.lean || exit
done
```

The fixture proofs reduce the checkers in Lean. This audit prints the
transitive axioms of the public theorems and the fixture theorems, including
private ones.

```bash
{
  cat Silmaril/Data/Layout/Relations/Checks.lean
  printf '\nopen Silmaril.Data.Layout.Relations Silmaril.Data.Layout.Relations.Checks\n'
  sed -n 's/^theorem \([A-Za-z0-9_]*\).*/#print axioms \1/p' \
    Silmaril/Data/Layout/Relations/{Thms,Bag,Checks}.lean
} | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
```

Optional compiler corroboration uses Debian amd64 Clang 19.1.7,
package `1:19.1.7-3+b1`. The script checks the executable SHA-256
`0a3c55936ac43954fbe4914e6e73b577ca9e35e75d89ef13d3e28c187f41ca1a`
and runs C17 static assertions on the two targets. The C source mirrors
the Lean fixture by hand and has SHA-256
`a3df0e2d0f537cf2c8098ea1753aafd7dac829d0e82eb3df570d14dd5a45a60c`.
These are independent observations of these declarations. The Lean proofs
depend on the model and kernel, with no compiler or C parser premise.
[Source fixture][c-fixture] · [Debian package][clang]

```sh
scripts/c-declaration-relations/check.sh
```

[bag-pr]: https://github.com/hiloopai/silmaril-lean/pull/5746
[word-pr]: https://github.com/hiloopai/silmaril-lean/pull/5718
[state-pr]: https://github.com/hiloopai/silmaril-lean/pull/5723
[psabi]: https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/e1ce098331da5dbd66e1ffc74162380bcc213236/x86-64-ABI/low-level-sys-info.tex#L112
[c-fixture]: ../../../scripts/c-declaration-relations/packet.c
[clang]: https://snapshot.debian.org/package/llvm-toolchain-19/1%3A19.1.7-3/#clang-19_1:3a:19.1.7-3:2b:b1
