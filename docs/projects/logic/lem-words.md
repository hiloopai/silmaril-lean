# Lem words

The public entry point is `Silmaril.Logic.Lem.Library.Word.Thms`. Run
`lake build --wfail +Silmaril.Logic.Lem.Library.Word.Tests` for the equations and
counterexamples. The equations below are Lean proofs about the specified
interpretations of the foreign operations. There is no import of proof objects
from an external prover.

## Original word headers in Whole reconstruction

Import [`Library.Word.Installation.Thms`](../../../Silmaril/Logic/Lem/Library/Word/Installation/Thms.lean)
and [`Reconstruction.Whole.Standard`](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Standard.lean).
For a prepared Standard policy `p`, its component inclusion `inc` in
the active policy and that policy's `hooks`, extend the installation
bundle while retaining the expression reader.

```lean
let B := Reconstruction.Whole.Bundle.component p inc fuel hooks
let W := Reconstruction.Whole.Bundle.ofInstall (Library.Word.Installation.reader p inc)
(B.union W).readerWith p inc fuel hooks
```

The [reader](../../../Silmaril/Logic/Lem/Library/Word/Installation/Read.lean)
uses the original declaration, preceding scope, publication and issued
extension. These headers have no expression operands.

* A singleton opaque type in `Machine_word` must have a configured width,
  a valid publication of exactly the recognized head and an identity
  extension. `Carrier.realized` gives the prepared bit-vector operator
  for `mword`, the singleton for `itself`, or the index for an admitted
  `tyN`. In another model the incoming carrier assignment is unchanged.
* A catalogue `val` needs the original typed signature, target eligibility
  and a fresh definition at its exact key. The stored term must refer to
  the same imported operation with every type argument in order.
  `Binding.recorded` additionally recovers the preceding class derivation
  and exactly one new class definition note for a Size operation. For
  [`zeroExtend`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1568)
  the requirement is on the result width. Moving it to the input width
  leaves the lowered Core type unchanged and fails the note check.

`Binding.saved` gives the mathematical interpretation in the designated
runtime. `valid` and `linked` equate the exported function with the
incoming slot in every admitted model, including every dictionary
argument. Its mathematical value in another model depends on the
assignment to that slot. `assignment` gives a unique permitted input
table for every preceding model under any primitive policy because
neither header installs a primitive batch. These results require no
priority assumption about other adapters and imply no equality between
different backends' interpretations.

[`Basis.includeAt`](../../../Silmaril/Logic/Lem/Elaboration/World/Carriers.lean)
keeps carrier equality in the proof attached to each input symbol.
`Word.adapterOn_eq` and `Word.sizeHooksOn_eq` justify this transport.
The word comparator can then inspect the operation during kernel replay.

With the [library supplements](../../../tests/lem/standard/Supplements.lean),
the combined 29-file input at `3802cb04` gives the following successful
word callbacks. The counts are executable observations. The
[kernel regression](../../../Silmaril/Logic/Lem/Library/Word/Installation/Tests.lean)
uses small parsed files and altered transitions.

| Original installation | HOL4 | Isabelle |
| --- | ---: | ---: |
| Machine_word opaque types | 314 | 314 |
| Machine_word plain external specifications | 36 | 35 |
| Machine_word Size external specifications | 5 | 4 |
| Word fixed-width specifications | 14 | 14 |

Isabelle selects source bodies for `wordToHex` and `wordFromNatural`.
Ordinary bodies, pending class specifications, type-only reservations,
datatypes and backend printers require their own readers.
Run `lake build --wfail +Silmaril.Logic.Lem.Library.Word.Installation.Tests`.

### The OCaml-only injection

The adjacent OCaml printer for
[`Machine_word.ocaml_inject`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L30-L31)
names `Lem.machine_word_inject`. The ordinary inactive reader accepts
only bare foreign names. Add
[`Library.Word.Installation.Unavailable.reader p inc`](../../../Silmaril/Logic/Lem/Library/Word/Installation/Unavailable.lean)
using `Bundle.ofInstall` to cover this reservation on either prover.
The callback requires the exact qualified OCaml token and checks for
later competing declarations in the same block using the existing
inactive policy. It leaves that policy unchanged.

`Unavailable.typed` recovers the source derivation of
`forall 'a. nat * natural -> mword 'a` and its unavailable publication
from the word policy. The key must be vacant and the extension must be
the identity. `preserves` gives unchanged assignments for every model.
For a job in the build, `recorded` puts the signature in the final
unavailable registry. With `Build.separated`, `absent` rules out both
ordinary and indexed implementations even in earlier worlds.
This adds one type-only specification on each target, separate from the
55 and 53 executable specifications above. It gives no interpretation
of the OCaml implementation.

Run `lake build --wfail +Silmaril.Logic.Lem.Library.Word.Installation.UnavailableTests`
for parsed imports and rejection controls on both targets.

## PPC bitwise compatibility

[BitwiseCompatibility](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/bitwiseCompatibility.lem)
aliases `Num.int32`. On the Isabelle selection, `Symbol.compat32` uses
`BitVec 32` for both operands, including the shift count. The three
shifts apply `unat` to the second operand. The other four operations
are bitwise AND, OR, XOR and complement. The HOL selection retains
the signatures as unavailable and rejects calls. The pinned compiler
rejects `lxor` in
[MachineDefValue](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefValue.lem#L117)
for the same reason.

For Whole reconstruction import
[`Library.Word.Installation.Bitwise`](../../../Silmaril/Logic/Lem/Library/Word/Installation/Bitwise.lean).
Given the active policy's inclusion `inc` of Standard `p`, use
`Bundle.ofInstall (Library.Word.Installation.reader p inc)` for Isabelle.
Its `Binding.origin.compatibility` identifies the next selected printer
even across OCaml directives. The exact installed definition must
reference that operation in the preceding word basis.

For the default HOL4 selection add
`Bundle.ofInstall (Library.Word.Installation.Bitwise.unavailable p inc)`.
This callback requires the same source signature and Isabelle printer,
the compatibility block restriction excluding HOL4 implementations,
a valid unavailable publication, a vacant key and an identity extension.
`Reservation.typed` gives the original signature derivation.
`Reservation.recorded` retains it in the registry of a build containing
the job. `Reservation.absent` excludes ordinary and indexed values in
each preceding world and the final world if the build is separated.
`preserves` gives unchanged assignments for all models.

This covers the seven original specifications for the [default PPC
policy](../../../tests/lem/examples/Recovery.lean). It leaves opt-in
HOL4 recovery to `Compatibility.Recovery.certify?`. A signature
reservation never authorizes such a definition. Printer operands have
their own directive jobs. Run
`lake build --wfail +Silmaril.Logic.Lem.Library.Word.Installation.BitwiseTests`
for parsed import checks with altered printers, publications and effects.

[Batch.source_word](../../../Silmaril/Logic/Lem/Reconstruction/Meaning/Thms.lean)
takes grammatical source/file pairs, an independently typed batch from
the prepared Standard world, a specification installation in its job list
and a matching catalogue lookup. It gives the declaration's origin and
realization at all type instances in the final frame. Erasure, recovery
and concatenation preserve the ordered jobs. For a compatibility symbol,
`Origin.compatibility` also identifies the next selected sibling as its
Isabelle printer. This check permits intervening inactive declarations
and renaming of distinct shift parameters.

The [kernel test](../../../tests/lem/examples/Compatibility.lean)
retains this entire example and
[MachineDefFreshIds](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefFreshIds.lem).
Their respective SHA-256 digests are
`784b03534354d9a7da2276259cee3baab0bd3c1f724b02ceaafb825ba3f7c727` and
`2e12d27ffb938272933594d29b3c66b00192bba353fc6ea604ece42fd615f97d`.
Num, Basic_classes and MachineDefUtils are slices. The latter retains
the original polymorphic `compare_num`. Pervasives_extra is a local
re-export. A new assertion client interleaves the two allocations
and uses the resulting identifier in a shift.

The kernel proves successful Isabelle linking of **these inputs**,
exact reconstruction, file order, all seven realizations and the
six named assertions. For each assertion
[`concrete_targets`](../../../Silmaril/Logic/Lem/Reconstruction/Standard.lean)
identifies its projected sentence and equates entailment in either
induced institution with its designated runtime result. These are
translations of **one** linked interpretation. The separate HOL
selection rejects the client's shift, as does the pinned compiler.
Executable checks observe five true assertions and one intentionally
false assertion. The kernel certificate leaves their truth values open.
The fixture does not cover the complete import closure.

`right_shifts_eq_iff` proves a property of both right shifts in the
reconstructed world. On every pair of 32-bit words, the functions
looked up as `BitwiseCompatibility.asr` and `BitwiseCompatibility.lsr`
return the same result exactly when the unsigned count is zero or the
input's sign bit is clear. For a positive count and a set sign bit,
bit 31 distinguishes the results even for counts of 32 or more.

```sh
lake build --wfail +Silmaril.Logic.Lem.Library.Word.SizeTests \
  +Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs \
  +Silmaril.Logic.Lem.Library.Word.Laws \
  +Silmaril.Logic.Lem.Reconstruction.Meaning.Thms \
  +Silmaril.Logic.Lem.Shallow.Batch +Silmaril.Logic.Lem.Shallow.Replay
lake env lean -DwarningAsError=true tests/lem/examples/Compatibility.lean
```

The optional [reference replay](../../../tests/lem/ppc.py) needs Git,
Make, OCaml, ocamlbuild, findlib and Zarith. Run
`python3 -B tests/lem/ppc.py` from the root, optionally passing a local
Lem Git repository. It reads both clients and their named observations
from the Lean test. It checks the two originals and the selected lines
of MachineDefUtils and MachineDefValue against the pinned bytes.

With complete upstream dependencies, the Isabelle printer emits both
clients. The HOL4 printer rejects the shift client at `lsl` and the
[allocator client](lem-patterns.md#unit-and-destructuring-lets) at
`lxor` in MachineDefValue. With **only** MachineDefValue reduced to
the allocator slice, HOL4 emits the three named assertions and
compiled OCaml agrees with both Lean selections on their outcomes.
The last one is deliberately false. The replay checks the resulting
exit status and all three names and values. It does not run either
prover or compare the partial functions elsewhere in the imports.

### A shift client with every original import

[The importing client](../../../tests/lem/ppc.py) uses the pinned
compiler's full environment. These declarations are in a new
`shiftClient.lem`. BitwiseCompatibility and its 28 library inputs
are unchanged.

```lem
open import BitwiseCompatibility

let signed (k:word) (x:word) : word = x asr k
let unsigned k x = x lsr k
let reversed k x = k asr x
```

Run `python3 -B tests/lem/ppc.py --imports --native` on Linux.
Omit `--native` to use the interpreter. The [runner](../../../tests/lem/examples/ShiftImports.lean)
uses the [shared supplements](../../../tests/lem/standard/Supplements.lean)
and checks Isabelle's two exported functions. The arithmetic shift check
rejects both `unsigned` and the well-typed `reversed` control. The
Python test also checks the three printed Isabelle equations. The pinned
compiler and Lean both reject the HOL4 selection at `asr`.

[Compatibility.client?](../../../Silmaril/Logic/Lem/Library/Word/Compatibility/Thms.lean)
takes a prepared development and evidence that competing rules defer to
Standard on the selected compatibility shift installations. The runner proves this for the
Isabelle setup. The checker finds the installed shift by its job and
scoped catalogue key. It resolves the client's public name at the
two-argument type and compares the saved body with a term that applies
the installed operator to the second and then the first variable.
`Client.native` identifies the exported function. `Client.targets`
identifies its saved body in both induced models of **that same link**.
`agree_iff` proves the two results equal exactly when the count is zero
or the high bit of the operand is clear.
The underlying `Shift.right_eq_iff` holds at every width and natural count.

Lean checks this proof for arbitrary inputs to the verifier. Its success
type includes the source parse, preparation, link and both named
equations. The 30-file acceptance check is an execution. No closed
kernel reduction of that batch, evaluation of the supplied mathematical
operations, or native prover execution is claimed.

### Whole example checkpoint

[The checkpoint](../../../tests/lem/checkpoint.py) can check just the
[12 pinned examples](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples)
and the 30 library roots. Each link uses only the transitive sources
of that root. The compiler, tree comparison, scheduling, supplies and
per-job checks are the same as in the [full corpus run](lem.md#whole-file-checkpoint).
On Linux, from the repository root, run

```sh
python3 -B tests/lem/checkpoint.py --examples --supplements --native --out /tmp/examples.json
```

An optional path to a Git checkout supplies the pinned objects.
The ledger includes every root, even when the compiler rejects a
selection. HOL4 rejects seven closures at `MachineDefValue.lxor`.
Isabelle checks all twelve but fails to emit Cmm at its unrestricted
comprehension. The other selections emit. Only Cmm contains claims,
15 theorems on each selection.

In each example's target entry, `selectedSites` groups zero-based
declaration indices by syntax kind. For example, `value.plain` and
`value.recursive` distinguish source bodies from specifications,
directives and claims. A recursive or inductive group counts once.
The inventory names the obligations. A successful profile lists
runtime definitions, installations (including type-only signatures)
and open and closed claims for the entire closure. An error reports
the first failing site, possibly in an import.

The selected indices describe the source even on failure. They do
not certify the bodies. In particular, BitwiseCompatibility has
seven specifications and no Lem function bodies. Only Isabelle
selects the seven printers. The checkpoint checks each installation
or unavailable signature and checks runtime separation. Neither
target emission nor successful linking establishes agreement between
the targets or proves the collected claims.

## Carriers

[Machine_word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem)
declares the unary **type** operators `mword` and `itself`. Its fixed sizes
are 312 nullary type names. The `Size` class has one method of type
`nat`. Its constraint is explicit on some source operations. Numeric
parameters and zero-bit machine words are outside this profile. `Profile.types` extends a base table with
these carriers and the scalar and [Num](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem)
carriers. `Profile.word_width` gives `BitVec n` for each successfully looked up
index name. `dimindex` gives finite cardinality on an inhabited finite type and
1 on infinite types. Isabelle's length class requires a positive length but
doesn't in general prescribe cardinality. A `Profile` chooses one length per
pointed carrier, with the correct lengths on admitted nominal indices. The
executable `fixed` profile specializes all parameters to one width. For HOL4
use it only at instances of that dimension.

### Several widths in one model

`Profile.lookup_iff` characterizes accepted names on **all** input
strings. They are exactly the canonical decimal spellings with prefix
`ty` of the release widths admitted by the profile. Matching the whole
name rules out an extra digit or a leading zero.
`dimindex_word_width` gives all 312 carrier equations in a single table.

The [parsed client](../../../Silmaril/Logic/Lem/Library/Word/Mixed/Defs.lean)
uses the release declarations for `ty7`, `ty8`, `ty16`, `Size`, the
two casts and the nat numeral instance. Replay checks the declaration
blocks against the pinned files. The client and narrowed imports are
local. `Clients.link` composes the Word, Num, class, scalar and pattern
adapters with one profile. For either prover selection and every HOL4
index choice, [`Mixed.value_eq`](../../../Silmaril/Logic/Lem/Library/Word/Mixed/Thms.lean)
identifies the four resolved functions on **all** bytes.
`Mixed.targets` proves existence of the development and the typed
symbols, with equality in the induced HOL4 and Isabelle/HOL models.
The kernel reduces the linker and lookup, leaving the cardinalities
symbolic. The profile's size theorem identifies them with 7, 8 and 16.

`byte130` and `short130` reproduce the
[unsigned](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1590)
and [signed](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1696)
examples. Signed widening gives 65410 (−126) and unsigned widening
gives 130. Both narrowing operations give 2. This development uses
the mathematical profile and a smaller policy than Standard.

### Selecting widths in Standard

Set `Standard.Profile.words?` to `some c` before calling
`Standard.linkSources` or `Standard.linkFiles`. The default is
`none`. Standard then requires a single declared width for machine
operations. For a supplied positive interpretation `P`, use
`let c ← P.select [7,8,16]` in the check monad. An invalid request
returns an error before any attempt to link.
`Configuration.release` selects all 312 widths using `dimindex`.

* [`Profile.select_iff`](../../../Silmaril/Logic/Lem/Library/Word/Configuration/Thms.lean)
  checks that the list is nonempty, distinct, in the release and
  admitted by `P`. `Configuration.lookup_iff` and `heads_nodup`
  identify the exact protected names and rule out collisions.
* [`Configuration.declared_iff`](../../../Silmaril/Logic/Lem/Library/Word/Configuration/Standard.lean)
  gives the exact language of the default width detector.
  `automatic` recovers the first-width policy. `singleton_fixed`
  equates the explicitly selected singleton with the corresponding
  fixed interpretation.
* `Configuration.carrier` proves that if the named sources link
  successfully with `some c`, every `n` in `c.sizes` gives the
  carrier `BitVec n` in the same final type table. Reserving a head
  does not make its spelling available. Ordinary type, printer and
  dictionary checks still apply. A cast uses the destination type's
  dimension independently of a dictionary's numeric payload.

The [joint carrier theorem](lem-cross-target.md) takes equality of the
two optional configurations as well as the witness layouts. Equality
of the admitted names alone does not suffice. The
[regression](../../../Silmaril/Logic/Lem/Library/Word/Configuration/Tests.lean)
jointly links `ty8` and `mword` on both targets. With cardinality
on one side and constant length eight on the other, the interpretations
of `mword bool` have four and 256 values respectively.

[`Mixed.standard`](../../../Silmaril/Logic/Lem/Library/Word/Mixed/Standard/Thms.lean)
proves that Standard links the three-width sources on both selections.
It resolves all four client functions and recovers the exact signed
and unsigned primitive functions for **every** type assignment from
the two accepted jobs. This theorem needs no input job or lookup
hypotheses. Standard chooses its own HOL4 field index.

[`Mixed.standard_casts`](../../../Silmaril/Logic/Lem/Library/Word/Mixed/Standard/Casts/Thms.lean)
identifies the four **Standard client functions** and their two target
readbacks on every byte. The proof uses the declared schemes to infer
the two type arguments. It retrieves the generated Size dictionary
at the position of the original instance. The kernel compares the
resolved function in the final world with the instantiated primitive
applied to that dictionary. The installation theorem identifies the
function independently of the dictionary's value.

`standard_eq_iff` distinguishes widening from narrowing. The two
narrowing functions agree everywhere. Byte 130 separates the two
widening functions. `joint` proves that the Standard links also pass
the joint CrossTarget audit. `cast_binding` and `primitive_binding`
supply every named client and both polymorphic primitives.
`reduct_casts` gives equality of the source interpretations restricted
to these symbols. `satisfaction_casts` gives the same truth value in
the two induced target models for each translated sentence.
`entails_casts` proves both directions of entailment under arbitrary
translated premises. The successful joint link is their only source
hypothesis. All these results refer to the
three quoted files and their declared imports.

The pinned replay also checks all 312 type declarations, instances
and active representations **together**, with the primitive catalogue,
the four original cast claims, twelve comparison claims and four client
functions. It retains Bool and Basic_classes and narrows the Num and
Machine_word imports. This is a link check. The
[interpreter supply](../../../tests/lem/library/words/Logical.lean)
is proved equal to the mathematical release model and has no foreign
evaluator for finite cardinalities. The one-width clients below run
on the executable profile. The native prover checks are independent.

The [OCaml injection](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L30)
has no implementation on either prover. `Word.ocaml_spec` recovers the
target, owner, signature and type-only publication. The registry uses
`Build.unavailableSpec` and `Build.noImplementation` to retain that
signature and exclude a callable value or family in a successful link.
The source use in `wordFromNatural` selects OCaml only.

## Numerical and bit equations

* `Arithmetic.correct` gives unbounded arithmetic followed by conversion
  modulo the word size. `signed_value`, `from_integer` and `Compare.correct`
  distinguish the two readings of the same bits.
* `quotient_agreement` equates the four sign branches of HOL4's
  `word_quot` with signed integer division toward zero followed by wrapping.
  No hypothesis excludes minimum divided by minus one. The pinned HOL4
  `DIV_0` and `MOD_0` determine the zero cases. `division_zero` gives zero
  for both quotients and the dividend for unsigned remainder.
* `LogicOp.bit`, `Shift.bit`, `concat_bit`, `ofBl_bit`, `ofBl_toBl` and
  `setBit_outside` describe bit numbering, sign fill and the MSB-first list.
  [Word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem)
  uses a separate LSB-first sequence with an optional length and sign.
* HOL4 extraction uses both inclusive endpoints. Isabelle drops the high
  endpoint. `extract_same` needs ordered endpoints and result width
  `hi-lo+1`. `vector_extract` relates both to the existing
  [numeric vector primitive](lem-numeric.md) when the field is in bounds.
* `update_same` requires ordered, in-bounds endpoints and replacement width
  `hi-lo+1`. HOL4 `bit_field_insert` uses FCP indexing without the guard
  of `word_bit`. `HolIndex` parameterizes the coordinate selected out of
  range for each finite width. Isabelle splices whole bit lists. The tests
  exhibit both a disagreement and dependence on the HOL4 choice.

### Exact conditions for field agreement

Import [Word.Agreement.Thms](../../../Silmaril/Logic/Lem/Library/Word/Agreement/Thms.lean).
Let `w` be the width of the original word, `v` the width of the
extraction result or replacement, and `lo` and `hi` the inclusive
endpoints. Subtraction on these natural numbers stops at zero.
The following conditions are necessary and sufficient. They cover
reversed endpoints and fields that cross the end of the word.

| Theorem | When the HOL4 and Isabelle interpretations agree |
|---|---|
| `extract_agree_iff` | On a given word, every bit at `lo+i > hi` for `i < v` is clear. |
| `extract_uniform_iff` | On all words, `min v (w-lo) ≤ hi+1-lo`. |
| `update_uniform_iff` | On all words and replacements of positive width, `min v (w-lo) = min (hi+1-lo) (w-lo)`. |

For updates the proof tests an all-ones replacement in a zero word.
Every HOL4 coordinate contains a one, whatever the index choice.
Thus counting the visible ones detects either kind of length mismatch.
When the lengths match, the suffix above the field stays in place.

`standard_cross_target` compares **independently** linked Standard
developments with the same width setting. It requires a specification
job and scoped lookup for the same symbol in each. It recovers both
symbols, reads the HOL4 value and transports the Isabelle value back
through the carrier equivalence. Of 53 common primitives, 51 agree as
whole functions at every parameter assignment. For extraction and
update, agreement at **every** endpoint holds exactly when the
original word has one bit. `Symbol.agree_iff` gives the same criterion
for any shared positive length profile, including `dimindex`.
Run `lake build --wfail +Silmaril.Logic.Lem.Library.Word.Agreement.Tests`.

For a [joint development](lem-cross-target.md),
[`Agreement.entails`](../../../Silmaril/Logic/Lem/Library/Word/Agreement/Joint/Thms.lean)
gives two-way entailment of arbitrary translated sentences over the
installed common primitives. The two witness layouts and optional
word configurations must match. `Agreement.declares` tests the job
and scoped name on each side. `Agreement.portable` requires the
one-bit condition at every assignment for unrestricted extraction
and update. It imposes no width bound on the other operations.
`binding` and `value` recover actual symbols and equal values on
a common carrier table. `reduct` identifies the restricted interpretations.
`satisfaction` transfers truth in the two induced models.
Entailment uses the designated development
contracts. It makes no assertion about other globals or arbitrary
theories in either prover.

## Reference equations

* [HOL4 words](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml),
  [FCP](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/fcpScript.sml),
  [bitstrings](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/bitstringScript.sml) and
  [natural arithmetic](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/num/theories/arithmeticScript.sml).
* [Isabelle2026](https://isabelle.in.tum.de/dist/Isabelle2026.tar.gz),
  `src/HOL/Library/{Type_Length,Word,Signed_Division}.thy` and
  [Lem.word_update](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/Lem.thy#L104).
* [AFP Word_Lib](https://www.isa-afp.org/entries/Word_Lib.html),
  `sdiv_word_def`, `bit_of_bl_iff` and `bit_set_bit_word_iff`. The SHA-256
  hashes of the inspected theory files are below.

| Theory | SHA-256 |
|---|---|
| Signed_Division_Word | `c47ced80038f2eac554b9cbc3b3c88b17772d8483ac76e1eed19637905a9cb21` |
| Reversed_Bit_Lists | `07e1d8f340c0412af59f46e571cc197fca33260ba83222d8f326025e6370863e` |
| Generic_set_bit | `4f2c52b3f1fa603dce23f5e2450e0daa8cd0e49f81553e8a40fc9ece115d199a` |

## Linking source files

[Standard](lem-standard.md) installs the word policy and the Size hook
on its prepared carriers. Import
`Silmaril.Logic.Lem.Library.Word.StandardValues` for `standard_values`.
Given a linked source development, its specification job and the scoped
catalogue lookup, the theorem recovers **one symbol** in the final
table and proves its value at every type substitution in both induced
target models. The operation is the one selected for the source
development. Changing the source target can change the operation.
`Standard.Linked.named_targets` relates a named claim's observed
Boolean to its entailment in both induced institutions.

For a smaller policy use `adapter b P base` with `P.types base` or `adapterAt b P kept` on a
prepared table. `kept : P.Realizes D` concerns type operators only.
`Profile.realizes_types` supplies it on the initial table. The adapter
composes by `Elaboration.Adapter.combine`. Put it before a generic directive
handler to catch malformed word templates. See
[Clients](../../../Silmaril/Logic/Lem/Library/Word/Clients.lean) for a
composition with [Numbers](lem-numbers.md), scalars and numeral dictionaries.

A scoped external specification must resolve every type and match the complete
scheme, owner, name, target and freshness checks. Its definition refers to
an unnamed primitive. A selected representation site requires the published
scheme and its specific template, including operand order. Foreign text
supplies no equations. A `val` can be interpreted without a subsequent
template. The replay additionally requires a matching template for **each**
installed primitive. Theory imports and Isabelle sorts remain obligations.
The adapter does not discharge arbitrary `len` class constraints.

`installed` recovers both the source derivation and the value in the final
world from the installation job and catalogue lookup. `installedUnion`
additionally excludes competing installation rules for that binding.
`Symbol.shallow_eq` applies to public re-exports with the same canonical key.
`Symbol.hol4_value` uses HOL4's conservative ground definition at a supplied
vocabulary. `Symbol.isabelle_value` uses the encoded table and carrier
equivalence. Both hold at arbitrary well-typed substitutions. Existing
`Library.Adapter.hol4_run_iff` and `isabelle_run_iff` transport the truth
of linked claims. All these results concern the **induced** models. They
do not identify a pre-existing foreign constant from its printed name.

## Size-qualified declarations

Place `sizeHooks words classes` (or `sizeHooksAt kept words classes`
on a prepared table) before the two component installers. The ordinary
word planner and `find?` use the complete `catalogue`. The Size hook
parses each constrained signature against the class inventory, checks its
canonical identity, methods and parameter position, extends the table
with the lowered value and records the qualified definition. The normal
class checker inserts dictionaries. `Specifies.requirements` extracts
the source constraint derivation. The same installation and target
theorems apply to `Symbol.sized op`.

Both targets require `Size` on the **result** index of
`wordFromBitlist`, `wordFromNumeral`, `zeroExtend` and `signExtend`.
HOL4 also uses the external `wordFromNatural`. Isabelle selects a Lem
body for that conversion. Both select the inline Lem body of
`wordFromInteger`. The casts use the result type's width independently
of the supplied dictionary value. `SizeOp.zeroExtend_value` and
`signExtend_value` give the unsigned and signed equations
(`w2w_def`, `ucast_eq`, `scast_eq`). `signExtend_bit` proves HOL4's
`sw2sw` coordinate equation at every index below the result width,
including when the cast narrows.

The [integer conversions](../../../Silmaril/Logic/Lem/Library/Word/FromNumbers/Defs.lean)
use the original signatures and prover-specific bodies from
[Machine_word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1335-L1359)
and [Num](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L2084-L2087).
The two-file example narrows the imports and reuses `Mixed.options`.
For either selection, [`FromNumbers.standard`](../../../Silmaril/Logic/Lem/Library/Word/FromNumbers/Thms.lean)
proves the link succeeds and gives both exported functions, with their
Size prefixes and values in both induced models. For every assignment
of the index type and **any** Size dictionary, the integer conversion
wraps modulo 2 raised to the assigned dimension. The natural conversion
wraps in exactly the same way. The proof recovers HOL4's external
`n2w` job. For Isabelle it follows the compiled call through Num's
integer embedding and the signed conversion.

`FromNumbers.joint` proves this pair of selections passes the source
audit. `bindings`, `reduct`, `satisfaction` and `entails` extend
the portable primitive comparison to both conversions. The
[tests](../../../Silmaril/Logic/Lem/Library/Word/FromNumbers/Tests.lean)
give an eight-bit index a dictionary payload of seven. On input 256
both selections reject a candidate that saturates at 255.

In `size = native_size`, `size_itself x = size` and
`size_test_fn _ = size`, the result type `nat` alone leaves the type
argument undetermined. `sizeExpression` uses the sole rigid parameter
only when its local Size dictionary is present. It certifies erasure
to the original resolved expression and uses the ordinary class
translation and body checker. The pattern adapter handles the wildcard.
The tests distinguish the selected target method from direct dictionary
projection by changing just the instance's numeral.

## Complete Word and Machine_word theories in HOL4 and Isabelle2026

The [native replay](../../../tests/lem/library/words/verify.py) runs the
pinned Lem compiler in a temporary directory. It checks the source bundle
for both modules and their nine imports, then checks the generated theories,
both auxiliary files and the prover support files **before** adapting any
proof methods. The compiler reads the release files unchanged. Only the
two Word modules need auxiliary output. Each prover checks every printed
claim in those modules, with the names, order and target selection taken
from the sources.

| Module | HOL4 assertions | Isabelle2026 assertions | Quantified lemmas in each |
|---|---:|---:|---:|
| Word | 211 | 211 | 5 |
| Machine_word | 50 | 51 | 0 |

[`size_test`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1387)
excludes HOL4. Both runs check `size_itself_test`. The two signed list
lemmas cover all integers and all raw prefixes. Reading a written
integer recovers it. Writing a read list trims redundant sign bits.

Use Python 3.12 or later. Run `make bin/lem` in the Lem checkout. Set
`HOLDIR` to the built [HOL4 revision](https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f).
Put `isabelle` on the path and download the [Word_Lib release](https://www.isa-afp.org/release/afp-Word_Lib-2026-10-26.tar.gz)
used by the [Num replay](lem-numbers.md#all-generated-assertions).

```sh
python3 -B tests/lem/library/words/verify.py /path/to/lem hol
python3 -B tests/lem/library/words/verify.py /path/to/lem isa --word-lib /path/to/afp-Word_Lib-2026-10-26.tar.gz
```

The [HOL4 script](../../../tests/lem/library/words/WordLawsScript.sml)
and [Isabelle theory](../../../tests/lem/library/words/WordLaws.thy)
prove equations for the four recursive helpers and twenty public operations
in `Bodies.Operation`, `Bodies.Division` and `Bodies.Bitwise`. They reduce the generated list helpers to native
folds, last elements and prefix operations. The resize equation covers
every optional width and raw sequence. Both provers also check signed
division, both casts at arbitrary source and result widths, and extraction
at every bit. For output bit `j` within the result width, both read input
bit `lo + j`, with one additional guard in HOL4, `lo + j ≤ hi`. For
bits 1 through 0 of an all-ones byte with an eight-bit result,
`narrow_field` gives 3 in HOL4 and 255 in Isabelle.

The `logical_sequence`, `shift_sequence` and `left_sequence` laws give
the sign and low bits of each shift after trimming. Both provers check
`logical_difference` on a four-bit word with all bits set. A logical
right shift by two gives 7 in Word and 3 in Machine_word.

The two `update_bit` laws describe the native insertion and splice.
Writing an all-ones byte to positions 0 through 1 of a zero byte gives
3 in HOL4 and 255 in Isabelle (`narrow_update`). HOL4's `coordinate`
proves that for any index and fixed phantom type, a single in-range
coordinate works for **all** replacement words, even for an
out-of-range index. It does not identify this coordinate or relate the
choices for different types of equal dimension. The Lean agreement
results quantify over every choice and apply separately at each type.

The runner replaces the HOL4 dynamic flag call with `HOLFlags.with_bflags`
and installs a [proof checker](../../../tests/lem/library/words/Assertions.sml)
for the generated auxiliary scripts. Isabelle uses `code_simp` in place of
`normalization`. The five placeholder proof methods use the laws above.
Printed propositions are unchanged. Both runs reject open claims,
hypotheses and oracle dependencies. HOL4 also compares each proved
conclusion to the original term up to renaming of bound variables.
The replay checks the printed output in the two kernels. The Lean
institution theorems below use their own explicit type and import
interpretations. No theorem identifies an entire printed theory with
a Standard development.

## Lean replay of the release

### Unchanged Word and Machine_word in one Standard development

```sh
lake build --wfail +Silmaril.Logic.Lem.Library.Word.Mixed.Defs \
  +Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs +Silmaril.Logic.Lem.Library.Collections.Catalog.Thms \
  +Silmaril.Logic.Lem.Library.Word.Bodies.Source +Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
python3 -B tests/lem/library/words/verify.py /path/to/lem lean-roots
```

The [full-file replay](../../../tests/lem/library/words/Machine.lean)
checks the source bundle and passes all eleven complete parsed files
to `Standard.linkFiles`. It appends the four cast clients from
`Mixed.client`. No declaration is changed, supplied or removed from
the release files. Both selections use the
[mathematical profile](../../../tests/lem/standard/Logical.lean)
with `words? := some Configuration.release`. The test checks

* all 312 index widths, every selected primitive job and typed
  export of the two modules, the four cast clients and the type-only
  OCaml injection,
* the two datatype schemas and 24 Word exports, including the
  signatures of all four recursive helpers. Standard infers a free
  element type for [the padding helper](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Boundary/Linked.lean).
  The sequence operations specialize it to Boolean elements,
* the exact names and order of all 216 Word obligations and all
  50 HOL4 or 51 Isabelle Machine_word claims.

The [second inverse lemma](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L217-L218)
binds `s`, `bl` and an unused `i`. Its obligation has one free type
parameter. The check inspects the three binder types and verifies
that the matrix uses only `s` and `bl`. Enumerating only closed,
monomorphic assertions would miss this lemma.

This test checks typing, selection and availability. It never forces
the noncomputable operators or decides the claims. The native kernels
above check the printed claims. The proofs and executable examples
below have their own indicated imports.

### Comparing the original selected claims

```sh
python3 -B tests/lem/library/words/verify.py /path/to/lem lean-selected
```

The [comparison](../../../tests/lem/library/words/Selected.lean)
checks the same eleven-file byte digest. It calls `Standard.linkSources`
twice with the mathematical profile and the release widths. No clients
or replacement declarations are appended. It requires distinct obligation
keys in both developments and exact agreement with the ordered claims
selected in each parsed source. It prints one row per key.

| Selections | Claims | Result |
|---|---:|---|
| Word, both | 211 assertions and 4 quantified lemmas | Equal typed matrices after checked symbol renaming and beta reduction |
| Word, both | `bitSeqFromBoolList_nothing` | Equal matrices after also expanding Isabelle's certified `List.null` alternative |
| Machine_word, both | 48 assertions including `size_itself_test` | Equal typed matrices after renaming and beta reduction |
| Machine_word, both | `extract_concat_test`, `update_test` | Both closed matrices are true and their operands agree. Unrestricted method comparison declines both |
| Machine_word, Isabelle only | `size_test` | No HOL4 obligation |

[Selected.check](../../../Silmaril/Logic/Lem/Library/Word/Agreement/Selected/Thms.lean)
returns evidence of a `Match` for every requested key on success.
`Match.source` uses the parsed occurrence, selection on both targets,
and uniqueness of keys to recover the exact source expression and kind.
`aligned` proves pointwise equality for every assignment of the type
parameters and locals, including the unused parameter of the second
inverse lemma. `holds_iff` and `targets` transfer universal truth and
empty-premise entailment under the two linked contracts for any HOL4
vocabulary supply. Agreement alone leaves open whether either side
holds. The source replay runs the proof-producing checker with Lean's
compiled code. It does not place a kernel reduction of the eleven
literal files in the library. The printed claims have the independent
prover checks above.

The [basis](../../../Silmaril/Logic/Lem/Library/Word/Agreement/Selected/Basis.lean)
uses a common interpretation of types and word lengths, matched
real-profile availability, exact catalogue installations, literals,
constructors and pattern operations. Equal witness layouts and equal
word configurations give the required carrier equalities. A name or
numeral can suggest a comparison. Each inserted pair needs a proof
about the symbols in the two final worlds. `Table.load` uses
`Compound.savedPair?` on reachable bodies, including class dictionaries.
`Compound.term?` with the resulting pairs also works on open terms.
An absent pair, insufficient search depth or incompatible scheme can
prevent a match. This check is independent of the joint audit of
unselected bodies.

Three operations require additional arguments.

* `repeatAt?` recovers the checked polymorphic repetition program from
  the recursive installation and its pending signature. It implements
  `List.replicate` at every element type.
* `Table.withDigits?` recovers the original typed
  [digit recurrence](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L194-L207),
  checks the decreasing quotient and both arms, and compares the
  functionals with the recursive argument still free. Uniqueness
  identifies their installed solutions.
* `Injection.pair?` proves that the HOL4 natural conversion equals
  integer widening followed by integer-to-word conversion for every
  size dictionary. It checks this expansion against the actual
  [Isabelle body](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1348-L1362).

`bitSequence_test5` uses [`bitSeqPow`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L355-L360)
and `Num.integerPow` at base 7 and natural exponent 2.
The comparison excludes the distinct `Num.int32Pow` and `Num.int64Pow`
implementations. Tests 6, 6a, 7, 7a, 8 and 8a all use divisor 4.
Agreement of the *entire* sequence division and remainder methods
uses Standard's HOL4 choices of zero quotient and unchanged dividend
at divisor zero. [Arbitrary choices](#which-divisions-agree) need
the stated conditions. The two
[field assertions](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1491-L1500)
use fitting widths. An unrestricted method comparison must also
cover nonfitting widths, where the targets can disagree. No common
method is assumed for an arbitrary HOL4 out-of-range coordinate or
for Isabelle's placeholder `wordToHex`.

#### Truth of the closed assertions

The same replay also runs
[`Observations.verify`](../../../Silmaril/Logic/Lem/Library/Word/Observations/Thms.lean)
on each of the two independent developments. The counts are 261 under
HOL4 and 262 under Isabelle. A schema in place of a closed assertion,
a false result or missing Word setup fails the check. The runner compares
the counts, order and keys with both parsed selections. Each output
row identifies the comparison used and reports truth. The five
quantified lemmas are marked `lemma true`.

* On success, `atSource` proves that every selected assertion at an
  original Word or Machine_word source occurrence has a true matrix
  in the final world. It uses the parsed declaration, its target
  selector and the successful check. It requires no name uniqueness.
  `hol4` and `isabelle` prove empty-premise entailment of each named
  selected assertion in its linked institution.
* [`compute`](../../../Silmaril/Logic/Lem/Library/Word/Observations/Read.lean)
  preserves the value of the actual typed term. Each cached reading
  names a full symbol and type substitution. Structural comparisons
  use decidable equality, including the proved carrier equivalence
  for raw sequences. Dictionary and dispatcher replacements require
  comparison of unfolded typed bodies. The digit helper uses the
  proved fixed-point equation at every iteration, starting from the
  installed solution. Lookup misses keep their original interpretation.
  Execution requires computational readings for all mathematical
  operations that would otherwise be forced.
* [`instance?`](../../../Silmaril/Logic/Lem/Library/Word/Observations/Machine.lean)
  uses the nominal length theorem for the selected configuration.
  It specializes the actual backend at each argument and result width.
  The replay evaluates no mathematical cardinality, classical equality
  or arbitrary choice.
* `matched` recovers pointwise agreement from the two closed truth
  checks. `field?` separately checks the equality operator and both
  operands after beta reduction. In `extract_concat_test` they are
  both 1234. In `update_test` they are both 1106. The check in each
  selection also rejects a value one higher. `Field.run` derives
  truth from this certificate alone.

HOL4 prints the high endpoint first in `word_extract` and
`bit_field_insert`. Isabelle prints `slice` with only the low
endpoint and the result type, and `Lem.word_update` in source
order. `Field.extract` and `Field.update` identify the observed
left operands with the respective backend expressions for **every**
coordinate choice. `reassemble_eq` proves the identity for every
16-bit input using widths 5, 7, 4, 11 and 16. `update_eq` uses
interval 1 through 8 and the 8-bit replacement 41. These facts
use the bounds above and leave the nonfitting counterexamples intact.

This gives all 266 shared claims a comparison. The closed truth
checker and the quantified check below together cover every selected
claim. The native runs independently prove the printed propositions.
The kernel checks the soundness of the Lean functions. Running them
on the eleven pinned files supplies executable evidence of success.
The kernel does not reduce that whole link or import native proof objects.

#### Linked sequence arithmetic

Import [`Word.Schemas.Linked.OperatorLaws`](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Linked/OperatorLaws.lean).
`Operators.check?` starts with the [certificate for a single link](#proving-the-equations-on-each-complete-link).
It checks the two higher-order operators and the **16 named functions**
in [Word's arithmetic examples](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L255-L419).
Each entry in `Methods` includes a qualified lookup, exact scheme
and value at the exported symbol. The checked reductions unfold
the original class dispatchers. The lifting proof interprets the
two optional tags and the source's comparison in `defaultMax`.
`unary_compiled` and `binary_compiled` identify both operators with
the separately checked source bodies for every integer callback.

| Original `bitSequence_test` suffixes | Equation on the whole linked function |
|---|---|
| 1–4, 17–22 | `run_eq` applies integer addition, subtraction, multiplication, minimum or maximum at the joined width. |
| 5 | `raised_eq` applies `Num.integerPow` to the signed base and natural exponent, then writes at the input width. |
| 6, 6a, 7, 7a, 8, 8a | Both division instances call `bitSeqDiv`. `division` identifies the linked quotient and remainder with the compiled floor operations. |
| 9–16 | `test_eq` compares the two signed integers under the indicated strict or weak order. |
| 23–26 and negative operands | `step_eq` gives successor, predecessor and arithmetic negation. `numeral_eq` writes a numeral with no width bound. |

`power_finite` gives the signed wrapped result at positive width.
`power_unbounded` handles an absent tag and the exceptional zero
width. The inputs can have redundant sign bits. This power uses
[integer exponentiation](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1286-L1293).
The [fixed-width Num powers](lem-numbers.md) have separate contracts.

`Named.hol4_eq` and `Named.isabelle_eq` recover each function in the
induced target models. `power_cross` and `binary_cross` compare two
successful checks in raw coordinates. They allow distinct allocations,
machine width profiles and sources. Standard chooses quotient zero and
remainder equal to the dividend at divisor zero. `choices_iff` compares
the linked Isabelle method with the compiled HOL4 body for **arbitrary**
choices. Equality on all inputs holds precisely when the corresponding
choice agrees. `nonzero` removes the choice condition for every nonzero
signed divisor. This includes the six examples with divisor four.

`lean-selected` requires both checks and rejects a power that ignores
its exponent and exchanging quotient with remainder. Both prover
replays check `power_sequence` and `integer_operators` on the
generated Word functions themselves. No general choice at divisor
zero is inferred from the external HOL4 proof.

#### The five quantified equations

`lean-selected` also checks the
[typed matrix](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Defs.lean)
of each original lemma against the following equations. The functions
in the right column come from the exact named exports. In particular
`Nothing`, `isNothing` and the four list operations have their
**linked** values.

| Word lemma | Condition equivalent to truth in the linked institution |
|---|---|
| [`boolListFrombitSeq_len`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L45) | The length after padding to `n` is `n`, for every count and raw sequence. |
| [`bitSeqFromBoolList_nothing`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L59) | Testing the constructed optional sequence for absence equals testing the input list for emptiness. |
| [`boolListFromInteger_inverse_1`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L216) | Reading the signed list written from an integer returns that integer. |
| [`boolListFromInteger_inverse_2`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L217-L218) | Writing a read pair returns its sign and the result of reversing, dropping the initial bits equal to the sign and reversing again. |
| [`integerFromBitSeq_inv`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L247) | Decoding a sequence encoded at the `Nothing` width returns the original integer. |

[`Schemas.match?`](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Check.lean)
checks the kind, complete typed context and body. It preserves the
Word exports, expands the certified `List.null` alternative when
available, opens the class dictionaries and contracts beta redexes.
`Match.aligned` is pointwise. `Match.trimmed` proves independence
from the third local and its type. Both printers retain the unused
quantifier. Standard represents it by a type parameter and a local.
The other four statements use full predicate quantification inside
closed Boolean terms. The checker recovers the universal operator's
law from its installation, without sampling predicates. The pair
comparison uses structural equality and the sign comparison uses
Boolean equivalence.

[`Match.native_iff`, `Match.hol4` and `Match.isabelle`](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Thms.lean)
preserve and reflect the equations under the constructor bijections
for Word and Maybe. The runner also checks `methods` at **all twelve**
export schemes. `readback_eq` identifies their two function tables
when transported to the same carrier interpretation and constructor
coordinates. It is an equality of functions on all inputs.

`compiled_eq` identifies the
six [compiled sequence bodies](#certified-sequence-definitions) in
their certified import contexts with the independent `BitSeq`
algorithms, using native list and option operations. `compiled_law`
proves all five equations there. `untrimmed_fails` refutes the
alternative which retains redundant sign bits. The replay also rejects
confusing the signed-list inverse with the unbounded-sequence inverse.

#### Proving the equations on each complete link

Import [`Word.Schemas.Linked.Thms`](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Linked/Thms.lean).
The [checker](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Linked/Check.lean)
takes one Standard development. `verify?` recovers both declared
datatypes, the named exports, the five quantified matrices and the
body checks in that same world. It returns a `Certificate` only on
success. No implementation equation is a parameter of the checker.

* `methods_eq` identifies all twelve functions with `compiled` on
  success of `methods?`. `Certificate.agree` compares two independent
  HOL4 and Isabelle links in raw constructor coordinates. These
  sequence operations need no shared type allocation or width profile.
  The comparison of machine methods still needs compatible profiles.
* `Certificate.sizes` retains typed lookups for `cleanBitSeq` and
  `resizeBitSeq`. `Sizes.clean` and `Sizes.resize` give their equations
  on every raw prefix, sign and length. `Sizes.zero` shows that a
  request for zero leaves the cleaned input with its original tag.
  Both runs reject a typed resize function that ignores the new width.
* `Certificate.holds` proves each named lemma. `Certificate.atSource`
  identifies its exact body given a selected source occurrence, a
  matching law name and unique obligation keys. `Certificate.hol4`
  and `Certificate.isabelle` give empty-premise entailment in the
  linked institutions. The HOL4 result allows any vocabulary supply.
* `complete` checks key uniqueness and rejects any unclassified claim
  in either module. Given its success, a `Certificate` and successful
  `Observations.verify`, `Certificate.allClaims` proves truth of every
  linked Word and Machine_word obligation. `Certificate.allSources`
  returns the true obligation with the original key, kind and body
  for **every selected parsed occurrence** in either module.

The [term comparison](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Linked/Reduction.lean)
uses the existing verified unfolding, beta reduction and symbol
comparison. Additional reductions of projections and conditionals
preserve evaluation under every binder. Retained dependencies have
their own proofs.

For `integerFromBoolList` and `boolListFromInteger`, the complete link
uses [`Lists.Mapping.map?`](../../../Silmaril/Logic/Lem/Library/Lists/Mapping/Thms.lean)
in the final world. It checks the saved polymorphic bodies of
[`map_tr`, `count_map` and `map`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L262-L278).
Both branches of `count_map` compute the same list, so the proof
needs no assumption about the counter or the switch at 5000.
[`mapBool_ref`](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Linked/Lists.lean)
identifies the resulting term with lookup of `List.map` at Boolean
input and output types. Its value is Lean's `List.map` for every
Boolean function and list. The
[isolated Word fixture](#certified-sequence-definitions) compiles
monomorphic list bindings and keeps its own spine inductions.

The digit proof checks the installed functional against division and
remainder by **two** and uses uniqueness for all natural arguments
and accumulators. It makes no choice at divisor zero.
The [resize proof](../../../Silmaril/Proofs/Logic/Lem/Library/Word/Schemas/Linked/Resize.lean)
uses the published constructors, both optional tags and the final
element of a truncated prefix in the shortening branch. No observation
of a finite sample stands in for an equation of functions.

#### Agreement of original source trees

Import [`Word.Schemas.Linked.Trees`](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Linked/Trees.lean).
The [eleven-file comparison](../../../tests/lem/library/words/Selected.lean)
also checks the original expressions through the
[combined reader](lem-expression-reader.md#comparing-two-links).

* `readable d 96` checks each Word or Machine_word claim matrix in
  its lexical world. Given this check and the three checks of
  `Certificate.allSources`, `Certificate.trueTrees` identifies the
  parsed occurrence, the obligation and the exact returned tree.
  Its direct value is true at every assignment of types and locals.
* `pairedTrees` takes a typed `Agreement.Selected.Match` and successful
  readers. It gives equality of both open tree functions. The pair
  already includes equal carriers and alignment of the typed matrices.
  `Match.source` identifies a shared parsed occurrence under both
  selections and unique keys. No truth premise is needed for this
  agreement. The field pairs use the separate closed operand checks.
* `definitions h i types table` returns a proof of `SameDefinition`
  at every common ordinary definition key on success. It checks the
  whole function using the shared symbol table and reads both
  definitions. The result retains the signature, located original
  right-hand side, public symbol and tree on each side.
  `Combined.registered_iff_targets` transports this agreement to
  the induced HOL4 and Isabelle/HOL readings.

The release has **72** such keys, all in Word. They include the
three inferred bitwise aliases, signed integer conversions, resizing,
power, quotient and remainder. Both links use the
[specified Standard choices](#linked-sequence-arithmetic) for
division by zero. Isabelle also selects
[`Machine_word.wordToHex`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1367),
whose body returns a placeholder string. It has no paired ordinary job.
Installations, recursive equations, class instances and printer
directives are outside this count.

The [kernel test](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Linked/TreeTests.lean)
accepts a shared definition. It rejects two target-specific
definitions at distinct locations even though their function values
agree. Acceptance of the complete files is an executable regression.

```sh
lake build --wfail +Silmaril.Logic.Lem.Library.Word.Schemas.Linked.TreeTests
lake env leanchecker Silmaril.Logic.Lem.Library.Word.Schemas.Linked.TreeTests
python3 -B tests/lem/library/words/verify.py /path/to/lem lean-selected
```

#### Reading the ten stored native propositions

Pass `--certificate` to the native runs to save an importable Lean
module for each prover.

```sh
python3 -B tests/lem/library/words/verify.py /path/to/lem hol --certificate WordHOL4.lean
python3 -B tests/lem/library/words/verify.py /path/to/lem isa --word-lib /path/to/Word_Lib.tar.gz --certificate WordIsabelle.lean
```

The existing [kernel term readers](../../../tests/lem/emitted/) visit the
proved Word propositions in each prover. The [word runner](../../../tests/lem/library/words/verify.py)
adds the qualified sequence type and the type variable of the second
inverse. It checks the declaration order and the SHA-256 of each
readback before generating any Lean code.

| Selected prover | SHA-256 of five lines including their final newlines |
|---|---|
| HOL4 | `364025532a2675dedd39c072813c7352aac05aab40cf0f2e8a2132c0e7afcffe` |
| Isabelle2026 | `55f99f91b21c7ba150206331b5dfc5a7b691f774112c944e0eeef88ff44d4003` |

Each `read_<name>` theorem in `WordReadback.hol` or `WordReadback.isa`
checks the **literal fields** by kernel reduction. [`Printed.decode`](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Defs.lean)
accepts exactly the indicated typed matrix with its label, theory,
qualified constants, instantiated types, applications, abstractions
and bound indices. Changing the outer universal to an existential
in the length lemma fails even with the same label and argument types.
The resulting `holds_<name>` theorem requires the linked certificate.

The [comparison theorems](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Thms.lean)
interpret the native references by the exact exports and the link's
structural equality, full quantifier, list and product primitives.

* HOL4 uses `list.LENGTH`, `option.IS_NONE` and `list.NULL`.
  Isabelle uses `Nat.size_class.size` on Boolean lists and tests
  equality with `Option.option.None` and `List.list.Nil`.
  `nothing_iff` reads that last formula directly. `emptyTests`
  proves its equivalence to the two linked tests for arbitrary
  operands from the constructor publication and the checked methods.
* HOL4 partially applies equality to the sign. Isabelle adds a
  lambda. `trimmed` identifies both matrices pointwise after
  reversing the order of the three locals. `instance_iff` proves
  that any single type assignment reflects the whole formula.
  The unused binder has an inhabited type in these models.
* `hol_iff_source` requires a source matrix match. `isa_iff_source`
  additionally takes the allocated shapes and requires the body
  check only for the absence lemma. `hol4` extends the comparison
  to a sorted model with standard carriers and agreement on the
  symbols at the instances used. `isabelle` gives the corresponding
  equivalence in an Isabelle/HOL model representing those primitives.
* `cross_target` compares the two differently printed sentences in
  the induced HOL4 and Isabelle models. It uses a common carrier
  interpretation and the twelve typed method comparisons. Only
  `bitSeqFromBoolList_nothing` needs the Isabelle body check.

#### Comparing the stored Word assertions

The native commands also accept `--readback` to save the full 216
propositions in kernel syntax. The file contains 211 assertions
followed by the five quantified lemmas. Either command can save the
five-lemma Lean certificate at the same time.

```sh
python3 -B tests/lem/library/words/verify.py /path/to/lem hol --readback /tmp/hol.txt
python3 -B tests/lem/library/words/verify.py /path/to/lem isa --word-lib /path/to/Word_Lib.tar.gz --readback /tmp/isa.txt
python3 -B tests/lem/library/words/verify.py /path/to/lem lean-selected --compare /tmp/hol.txt /tmp/isa.txt
```

| File | SHA-256 including final newlines |
|---|---|
| HOL4 | `aca95a16db6995cc3e9320d54b362a2865d71c864fc4c0da389df22161727586` |
| Isabelle2026 | `5ffff250633efbc328b6e6b51b8868dad72cbb1d4a866cc86826d7d21b9630e6` |

The [ordered checker](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Assertions/Batch.lean)
takes the Standard link, its checked sequence certificate, the
constructor publications and a reader whose values agree with the
runtime. It schedules rows from the linked assertion keys and requires
unique keys, matching lengths, exact re-rendering and truth. The
[theorem `selected`](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Assertions/Thms.lean)
recovers a row, a typed match and truth for **every** selected Word
assertion, with exactly the original parsed expression.

* The [equality check](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Assertions/Equality.lean)
  compares binary methods before applying them. It uses the saved
  `List.listEqualBy` proof for Boolean lists. It also reabstracts a
  conditional as negation when the entire beta reduction matches.
* `Aligned` relates applications, Boolean literals, exact method
  templates and numerical subterms. The latter are parsed, typed
  and re-rendered with a restriction of the
  [Num catalogue](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Arithmetic.lean).
  Their values are compared at the source's actual nominal type.
  This allows HOL4's `n2w` and Isabelle's injection from integers to
  express the same fixed-width literal. The source's `int` and
  `integer` remain distinct, as do `nat` and `natural`.
* `Match.origin` proves equivalence at the original declaration.
  `cross_target` uses the two readbacks, unique keys and the matching
  linked obligations. `Match.hol4` and `Match.isabelle` give
  satisfaction in target models interpreting the indicated symbols.
  Each closed numerical subterm is one reference denoting the checked
  Num expression. Sequence operations refer to the precise typed
  exports. `fixed32` and `fixed64` recover the foreign bit operations
  from their installations.

The replay rejects replacing `bitSeqLess` by `bitSeqGreater` in
`bitSequence_test12`. Both negated comparisons on equal operands
are true. It also rejects narrowing a 64-bit assertion and changing
the binary digits in the power example.

The kernel proves soundness of the comparison algorithms. Acceptance
of the full source and assertion files is an execution. The generated
Lean certificates additionally check the literal fields of the five
quantified lemmas per target. The prover readers and the compiler
remain outside the Lean proof. The target theorems concern the given
symbol interpretations and do not identify arbitrary foreign theories.

#### Comparing the stored Machine_word assertions

The [Machine_word checker](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Machine/Check.lean)
compares **each operand value and the entire outer relation**. It
allows different expressions inside a closed operand if they have
the same typed value. The [Word checker](#comparing-the-stored-word-assertions)
also compares the application structure outside numerical subterms.
To compare both files in one eleven-source replay, run

```sh
python3 -B tests/lem/library/words/verify.py /path/to/lem hol \
  --readback /tmp/hol.txt --machine-readback /tmp/m-hol.txt
python3 -B tests/lem/library/words/verify.py /path/to/lem isa \
  --word-lib /path/to/Word_Lib.tar.gz --readback /tmp/isa.txt --machine-readback /tmp/m-isa.txt
python3 -B tests/lem/library/words/verify.py /path/to/lem lean-selected \
  --compare /tmp/hol.txt /tmp/isa.txt --machine-compare /tmp/m-hol.txt /tmp/m-isa.txt
```

| Machine_word export | Assertions | SHA-256 including final newlines |
|---|---:|---|
| HOL4 | 50 | `726614fe4eeec7971b2b5f4b6a3941115d8270563b0e0bc9cbdb1b12aabe87b0` |
| Isabelle2026 | 51 | `0ef5e52239793afaac84cd0efc77141e127827ae86729db6c970bdb86e290874` |

Both kernels prove `machine_sizes` for `size_itself` and `size_test_fn`
at every native word dimension. Only Isabelle selects `size_test`.
The [reader](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Machine/Read.lean)
checks qualified names, monomorphic types, bound variables and exact
re-rendering of each row. The native files use widths 4, 5, 7, 8,
11, 13 and 16. Each width needs a matching nominal type entry in
the linked configuration. `Width.comparison` uses that entry and
the [uniformity theorem](../../../Silmaril/Logic/Lem/Library/Word/Observations/Machine.lean)
to evaluate order without computing the cardinality of a type.

The [catalogue](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Machine/Catalogue.lean)
uses the existing Num and word operations. HOL4 applies `LET f x`
and Isabelle applies `Let x f`. `reduced_eq` proves that expanding
these bindings and beta-reducing preserves the value. The
[operand check](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Machine/Pairs.lean)
compares the installed order or equality method as a function, checking
all four inputs for Boolean equality. It handles outer negation by
checking the full conditional in the linked term. Two regression
tests decode the edited rows and verify that they are still true.
The comparison rejects unsigned order in `signedLess_test_3` and
the extraction equation relabelled as `update_test`.

| Field operation | Lem arguments | HOL4 arguments | Isabelle arguments |
|---|---|---|---|
| Extract | `word_extract lo hi x` | `word_extract hi lo x` | `slice lo x` at the result width |
| Update | `word_update x lo hi y` | `bit_field_insert hi lo y x` | `word_update x lo hi y` |

In the [public theorems](../../../Silmaril/Logic/Lem/Library/Word/Schemas/Printed/Machine/Thms.lean),
`fieldOperands` identifies both operands of the reduced printed
equality with the source certificate. `reassembled` gives 1234
from the 5-, 7- and 4-bit pieces. `inserted` gives 1106 after
writing 41 into bits 1 through 8 of 1234. These results hold for
every choice of HOL4's out-of-range index. Unrestricted extraction
and update can disagree across targets.

* `selected` takes success of the ordered check, a parsed source
  occurrence and target selection. It returns a matching row with
  the exact source expression and proves truth. `Match.origin`
  relates truth to evaluation in the original declaration's world.
* `cross_target` takes two row matches, unique obligation keys and
  a linked claim pair. The replay pairs 48 common matrices by their
  methods and the two field matrices by closed evaluation.
* `Match.hol4` requires standard type families and agreement on
  used globals. `Match.isabelle` requires a representation in
  the indicated Isabelle/HOL frame. Each equates satisfaction of
  the translated row with truth of the selected linked claim.

Full-file acceptance is an execution of the proved checker.
The native compiler and the ML readers lie outside its proof.

### Unchanged Machine_word and all its imports

To check Machine_word with its nine imports independently of Word,
use the same build and run

```sh
python3 -B tests/lem/library/words/verify.py /path/to/lem lean-machine
```

### Executable examples and source comparison

With a checkout of Lem at the revision linked above, run

```sh
lake build --wfail +Silmaril.Logic.Lem.Library.Word.StandardValues +Silmaril.Logic.Lem.Library.Word.Tests \
  +Silmaril.Logic.Lem.Library.Word.SizeTests +Silmaril.Logic.Lem.Library.Word.SequenceTests \
  +Silmaril.Logic.Lem.Library.Word.Bodies.Examples +Silmaril.Logic.Lem.Library.Word.Mixed.Thms \
  +Silmaril.Logic.Lem.Library.Word.Mixed.Standard.Casts.Thms +Silmaril.Logic.Lem.Library.Word.Configuration.Tests \
  +Silmaril.Logic.Lem.Library.Word.FromNumbers.Tests
python3 -B tests/lem/library/words/verify.py /path/to/lem lean
```

The [replay](../../../tests/lem/library/Word.lean) checks hashes and parses
eleven complete files including all 535 declarations of Word and all
1,492 of Machine_word. It checks the names, literal Size instances and
representations of all 312 sizes. For each size and target it links a
client using the original `Size` instance, `size_itself`,
`wordFromBitlist`, `word_length` and `lsb`. It checks the result of
both length queries and the low bit. Each client uses its own Standard
development. The first larger slice narrows the ordinary
imports to Bool, Maybe and Num, keeps one index (`ty8`), and links
original declarations with three clients through `Standard.linkFiles`.
Both word carriers are present. The test recovers the byte 255 from
the linked client and reads it through `Shapes.machine` as a sequence
of length eight with negative sign and empty prefix. This slice exercises
14 Word operations and 41 HOL4 or 39 Isabelle Machine_word externals,
the size and conversion wrappers and the word numeral instance.
Isabelle selects the ordinary placeholder definition of `wordToHex`.
HOL4 selects unpadded uppercase hexadecimal digits per
[ASCIInumbers](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/string/ASCIInumbersScript.sml).
The checks distinguish signed and unsigned order, wraparound, logical and
arithmetic shifts at 32 and 64 bits, and a field with a wider result type.
The replay also links the seven original Word bit-operation classes with
their fourteen fixed-width instances. It executes all twelve original
signed and unsigned comparison assertions from Machine_word and fourteen
client assertions per target. Recursive BitSeq functions, other imported
modules and the remaining release claims are outside this slice.

## Signed sequences

`Word.bitSequence` is a datatype with one constructor and three fields.
`Representation.discover?` checks the complete allocated schemas against
Word and [Maybe](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem),
including tag and field order. It reuses [the Maybe view](lem-structural.md).
`Shapes.iso` is a bijection between the independent `BitSeq` and the
allocated carrier. `linked_constructor` obtains the actual canonical symbol
and recovers every input from it, given the source declaration, its name,
and the checked schemas in a datatype development with patterns. No value
or semantic agreement is required of the caller. The second replay slice
uses the original datatype declarations and a constructor and pattern client.
It recovers finite, unbounded and zero-length payloads, including redundant
sign bits. Structural equality keeps those distinctions.

The third slice runs the original `bitSeqFromBoolList`, `cleanBitSeq`,
`bitSeqNot`, `bitSeqArithmeticShiftRight` and `resizeBitSeq` bodies through
Standard.
Complement and arithmetic shift use the release's instance bodies.
The client compares the option tag and payload for every Boolean list
through length three. It checks both signs, five length tags
(unbounded, 0, 1, 3 and 5) and shift counts 0, 1, 2 and 7. This
gives 150 raw sequences per target. Each is resized to unbounded
length and to lengths 0, 1, 2 and 7. The comparisons use structural
equality after reading the allocated constructor fields.

This slice keeps [Basic_classes.Ord](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L142)
and all five methods in its natural-number instance. The runner builds
[Num's checked predicate supply](../../../tests/lem/library/numbers/Logical.lean)
in a temporary directory for the three-way comparison's polymorphic
structural equality. The tests call the Boolean order methods. There
is no evaluator for universal quantification. For the
[List dependencies](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem),
the checker infers the type of `dest_init_aux`. The slice keeps the original bindings,
including the recursive marker on `splitAt`.
It omits List's target-specific inline replacements and printer directives.
The checker validates the bodies, including descent in the recursive
list helpers. Standard infers `maybe nat` for the match on
`(new_len, len)` in `resizeBitSeq`, even though its first branch
returns polymorphic `Nothing`. The replay calls `Standard.linkFiles`
directly. It adds no typing hints or helper declarations.

## Certified sequence definitions

[Word.Bodies.Thms](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Thms.lean)
proves `from_eq`, `clean_eq`, `invert_eq`, `shift_eq` and `resize_eq` for
the compiled bindings on **all** inputs. The argument `s` witnesses
allocation of the Maybe and BitSeq schemas on the scalar carriers.
[Examples](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Examples.lean)
constructs one such allocation and adapts any recognized Standard
preparation. No normalization or bound on the input is required.
`resize_zero`, `resize_finite` and `shift_machine` transport the
zero-width, positive-width and arithmetic shift laws to the source.

[Text](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Text.lean) quotes
the release bindings with `lem_files%`. The pinned replay checks the
literal bytes in the original files. `Operation.declared_eq` checks
each operation's source signature. The proof uses a specialized import
context with explicit scalar and Boolean methods, the Numeral selector
and actual datatype operators. Eighteen List bindings are compiled at
the required Boolean instance. `Site.check` checks their nonrecursive
right-hand sides, including the `splitAt` wrapper. `Loop.valid` obtains
equations of the recursive bodies from the spine compiler's descent
proof for eight List helpers. The ninth uses the successor clauses below. List induction covers the switch to tail recursion in
`count_map` at 5000. `Site.publish_eq` identifies the cached evaluation
with an ordinary definition extension.

[Operation.meaning](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Targets.lean)
gives equality of whole functions for these five operations, the three
functions using sign or zero padding, four signed conversions and two
higher-order arithmetic bindings. For any HOL4 model or Isabelle/HOL
table whose reduct agrees with the translated imports, `hol4_iff` and
`isabelle_iff` characterize satisfaction of the translated defining
equation by the new symbol having the reference meaning. They leave
the new symbol unconstrained in the hypotheses.

### Reading a fixed number of bits and shifting

[`PaddingLaws`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/PaddingLaws.lean)
proves `toList_eq`, `shl_eq` and `shr_eq` on raw allocated sequences.
`boolListFrombitSeq` reads its explicit count irrespective of the
length stored in the sequence. For example, a zero-length sequence
with negative sign and prefix `[false]` yields `[false,true,true]`
at count three. `toList_length` recovers the requested count.
`list_roundtrip` reads any nonempty list back at its original length,
including redundant sign bits.
`toList_machine` gives the machine bit list after cleaning and reversal.
`shl_machine_iff` and `shr_machine_iff` give the exact machine
agreement conditions below for the **compiled** shifts.

`replicate_fixed` runs the original Boolean instance of
[`List.replicate`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L593)
on a decreasing count. Its zero and successor clauses and the
[List uniqueness theorem](../../../Silmaril/Logic/Lem/Library/Lists/Equations/Thms.lean)
give `replicate_iff`. `withReplicate_install` identifies the
publication of this implementation with a certified batch.
`pad_fixed` verifies a closed Core fold for the original
`boolListFrombitSeqAux` binding. Its base case evaluates the checked
clause on the empty prefix. `pad_iff` proves that the unique solution
takes the requested bits and pads any deficit with copies of the sign.

### Signed integers in both directions

[Conversions](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Conversions.lean)
covers four more original bindings. The only carrier assumption is the
same datatype allocation. The replay recompiles these four bodies and
both recursive right-hand sides directly from the complete parsed Word
file at the specialized sites. It substitutes arbitrary callbacks into
the two equations, then checks signed transfers at six length tags.

| Lem binding | Compiled value | All-input equation |
|---|---|---|
| `integerFromBoolList` | `readBits` | `readBits_signed` interprets the LSB-first list and explicit sign |
| `boolListFromInteger` | `writeBits` | `writeBits_eq` recovers the sign and shortest prefix |
| `integerFromBitSeq` | `readSeq` | `readSeq_eq` cleans the prefix before reading |
| `bitSeqFromInteger` | `writeSeq` | `writeSeq_eq` resizes the unbounded sequence |

`read_write_bits` is an exact round trip. In the other direction
`write_read_bits` trims redundant sign bits. `read_write_unbounded`,
`write_zero` and `read_write_finite` distinguish zero width from positive
width. A request to write −5 into three bits reads back as 3. A zero
request preserves the unbounded value.

The auxiliaries have no separate `val` in the release.
[`functional`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Integer.lean)
checks the **whole** binding with its name locally bound at the required
type. The resulting typed term maps any candidate function to the
original right-hand side. The parenthesized patterns and parameter
annotations are intact. `accumulator_fixed` verifies a closed Core List
fold that iterates the checked term once per cons. `step_iff` proves
that its only fixed point is the multiply-and-add fold.

[`digitStep_eq`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Digits.lean)
reads both arms of `boolListFromNatural` on every accumulator. The only
recursive argument in the positive branch is strictly smaller. The
executable `extract` runs the checked term by well-founded recursion
on the remainder. `extract_fixed` proves that its guard on recursive
access leaves the original equation unchanged. `digitStep_iff` proves
uniqueness by strong induction. `withDigits_install` identifies the
import with an ordinary certified primitive installation whose reference
is the reversed accumulator followed by the binary digits.
`used_eq` verifies that the three entries from the Num catalogue are
independent of its prover profile and zero-divisor choices.
`eqNatural_eq` proves the monomorphic comparison implements structural
equality. Only division by two and nonnegative inputs to
`naturalFromInteger` occur on the selected paths.

[`Recurrence`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Recurrence.lean)
also translates the three **recursive equations**, applying the compiled
right-hand side to a fresh symbol. `Recurrence.isabelle_iff` fixes the
old table. `Recurrence.hol4_iff` assumes the standard type interpretation
and a linking of symbols to an arbitrary extension of the old runtime.
Each equation is true exactly when the new value is the unique solution.
These local certificates do not add general recursion rules to Standard.

### Lifting integer arithmetic

[`Arithmetic`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Arithmetic.lean)
checks the [two higher-order bindings](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L255-L267).
The site imports the reader from its checked definition extension
and publishes the checked writer. The natural maximum comes from
[`maxByLessEqual` and `defaultMax`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L234-L240)
and [Num's `natMax`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L401-L411).
The site resolves the two methods at their natural-number instances.
`maxBy_inline` checks that the two selected source bodies lower to
the same conditional.

[`unary_eq` and `binary_eq`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/ArithmeticLaws.lean)
identify the whole result for any integer function, including one that
depends on argument order. Both inputs are read as signed integers.
The unary binding requests the original width. In the binary binding

* Two finite tags request the larger width. If it is positive,
  `binary_finite` reads back the wrapped signed result.
* If either tag is absent, `binary_unbounded` reads back the exact
  integer result.
* If both tags are zero, `binary_zero` gives the unbounded writer's
  entire result.

Both native kernels check these laws on the generated theory. For
the finite case the maximum is the machine type's dimension or
length. In `division_difference` the original `bitSeqDiv` on the
eight-bit encodings of −11 and 4 returns −3. The native machine
signed quotient returns −2. The generic arithmetic law alone
does not establish which integer function an overload selects.

### Which divisions agree?

The release [`bitSeqDiv` and `bitSeqMod` bindings](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L362-L378)
select `Num.integerDiv` and `Num.integerMod`.
[`Division.found`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Division.lean)
checks the typed entries in [Num](lem-numbers.md) for the supplied
profile. The compiler receives their references and the checked
binary binding. [`Division.replayed`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/DivisionLaws.lean)
uses the same source, scheme and term comparison as `Operation`.
It recovers the lowering derivation and the entire function on raw
sequences. The tests supply different zero-divisor functions to
the two selections.

`hol4_eq` reads the conservative ground definition in the supplied
vocabulary. `isabelle_eq` reads the translated term in the encoded
import table. Both transport the result back to the independent
sequence representation. The two allocations may differ.

* `cross_nonzero` gives agreement on any raw inputs whose second
  signed integer is nonzero.
* `cross_target_iff` gives agreement on **all** inputs exactly when
  HOL4's choice for this operator agrees with Isabelle at zero.
  For quotient it must always return zero. For remainder it must
  return the dividend. Untagged sequences can expose a discrepancy
  at any integer.
* `satisfaction_iff` proves that the same condition is necessary
  and sufficient for the two target equations to accept exactly
  the same candidate functions. The models install each candidate
  over the two import tables. This includes candidates that satisfy
  only one equation or neither equation.
* `project_eq` sends the result back to a machine word. At a common
  positive width, `machine_iff` identifies exactly when the projected
  quotient agrees with machine signed division for a nonzero divisor.
  The signed dividend must be divisible by the divisor or the two
  operands must have the same sign. A rounding difference of one
  survives wrapping at every positive width.
* At divisor zero, `machine_zero_iff` requires only that the chosen
  integer quotient be a multiple of 2 raised to the width. A choice
  of 256 disappears in a byte. This does not entail agreement on
  unbounded sequences.

The native proofs `integer_operators`, `binary_projection` and
`division_machine_iff` use the original generated functions. They
cover all operands at a common machine width. The last requires a
nonzero divisor and proves the same divisibility and sign criterion
in each kernel. At zero, `division_machine_zero` proves agreement
unconditionally in Isabelle. HOL4 proves agreement exactly when
`dimword` divides the native integer quotient. Neither proof chooses
a value for HOL4's integer division or remainder by zero.

### From the release binding to the target equation

Import [`Word.Bodies.Source`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Source.lean).
For each `Operation` and `Recurrence`, `original` identifies the binding
in the parsed quotation and `lowered` gives the lowering derivation.
`replay` accepts parsed files, selects the Word module and requires one
untargeted binding of the indicated kind. For a public operation it
also checks the unique unconstrained `val`. It lowers the whole binding
at the same import site. The returned term carries a proof of equality
with the term in the certificate. Symbol identity, type substitutions
and variable indices all participate in that comparison. An unknown
symbol fails the check.

On successful replay, `Operation.replayed` recovers the original
signature and binding, their typing and lowering derivations and the
all-input meaning. `Recurrence.replayed` recovers the original recursive
binding, its lowering derivation with the recursive name in scope, and
the unique solution. The release test runs the comparisons on all
twenty-three Word terms and eighteen List dependencies. It also typechecks
`let bitSeqNot x = x` and verifies that this change fails replay.
Checking the release hashes and running the comparison on those files
are executable tests. The quoted bindings and the replay implications
are kernel-checked theorems.

[`Operation.cross_target` and `Recurrence.cross_target`](../../../Silmaril/Logic/Lem/Library/Word/Bodies/Targets.lean)
allow **independent** allocations of the two datatype schemas.
`view` bijectively transports an arbitrary candidate function on
`BitSeq`, optional lengths, integers and Boolean lists to each allocation.
The lowered HOL4 equation holds in sorted HOL exactly when the
Isabelle/HOL equation holds in the coherent family. On each side this
is equivalent to the candidate being `algorithm`. HOL4 needs an ambient
operator vocabulary, for which `Family.vocabulary_exists` supplies
existence. The construction assigns the candidate to a fresh constant
for a definition. For a recurrence it reuses the same HOL4 slot on
both sides of the equation. No candidate equation is assumed.

`Recurrence.isabelle_unique` proves uniqueness of the entire extended
table over the given imports. `Recurrence.hol4_candidate` works at a
supplied named link if its names are injective and the type library is
separated. It constructs a model for every candidate. The examples
reject identity as complement and an empty writer as the digit
recurrence. The comparison concerns satisfaction of these eighteen
equations under the indicated imports. The [three bitwise aliases](#bitwise-operations)
have the same comparison. For the remaining two equations,
[division and remainder](#which-divisions-agree), the equivalence depends
on HOL4’s specified choice at zero. The results do not identify arbitrary
Standard runs, whole target institutions, or pre-existing symbols
by their printer names.

## Reference conversions

The reference functions in `BitSeq` give the equations of the Lem
definitions independently of the linker. They do not replace source
definitions. The following Lean theorems cover the content of the five
conversion lemmas in Word.

| Source lemma | Reference result in `BitSeq` | Compiled result in `Bodies` |
|---|---|---|
| `boolListFrombitSeq_len` | `length_boolList` | `toList_length` |
| `bitSeqFromBoolList_nothing` | `fromBoolList_none` | `from_nothing` |
| `boolListFromInteger_inverse_1` | `integer_infinite` | `read_write_bits` |
| `boolListFromInteger_inverse_2` | `infinite_integer` | `write_read_bits` |
| `integerFromBitSeq_inv` | `fromInteger_unbounded` | `read_write_unbounded` |

`clean_twice`, `clean_test` and `clean_value` prove that normalization is
idempotent and preserves bit tests and the integer. `integer_eq` interprets
the LSB-first concrete list with the sign appended at its high end.
`resize_value`, `fromInteger_finite`, `test_fromInteger` and
`machine_roundtrip` relate positive widths to the signed machine value
and individual bits. A requested length of zero returns the cleaned
original. In particular `fromInteger (some 0)` yields an unbounded
sequence. A directly constructed sequence of length zero contains no
testable bits but still carries a sign.

`binary_finite` gives wraparound at the larger positive width.
`binary_unbounded` covers an unbounded operand. Division and modulo reuse
the [Num profile](lem-numbers.md), including the unspecified HOL4 integer
zero-divisor functions. For −11 divided by 4 the sequence quotient is −3
and the machine quotient is −2. `SequenceTests` also checks the source's
padding for an empty prefix in `setBit` and an oversized logical shift.
The generic compiled laws above apply for any choice of integer operations.
The [linked arithmetic check](#linked-sequence-arithmetic) identifies
the named operations used in tests 1 through 26. Other overloaded
instances need their own comparisons.

## When do sequence and machine operations agree?

`BitSeq.clean_eq_iff` characterizes equality after cleaning by equal
length tags and integers. `Canonical l` restricts the raw representation
to fixed points of cleaning at the indicated length. The following are
bijections, including both round trips.

| Length | Carrier | Equivalence |
|---|---|---|
| `none` | `Int` | `integerEquiv` |
| `some n` with `0 < n` | `BitVec n` | `machineEquiv` |
| `some 0` | `Bool` (the sign) | `zeroEquiv` |

`Representation.Shapes.machine` compares the normalized subset of the
allocated `Word.bitSequence` carrier to the nominal `Machine_word.mword`
carrier in the same table. It requires the two datatype schemas, the
word profile's carrier facts and a successful index lookup.
`BitSeq.machine n x` reads the signed integer modulo the machine
word size. `machine_bitlist` relates the two bit-list orders after cleaning.

### Which machine conversions implement the compiled sequence operations?

Import [Word.Transfer.Thms](../../../Silmaril/Logic/Lem/Library/Word/Transfer/Thms.lean).
The [definitions](../../../Silmaril/Logic/Lem/Library/Word/Transfer/Defs.lean)
call the checked reader, writer and resize binding. The sequence allocation
and the machine type table can be different.

* `project_represent` recovers every machine word of positive width.
  In the other direction `represent_project` returns exactly the raw
  result of `resizeBitSeq (Just n)` for every input and positive `n`.
  The proof uses the length, signed value and normalization of the entire
  result. `exact_iff` says that this round trip preserves the input
  exactly when it is already clean and already has that length.
* `project_canonical` and `represent_canonical` identify the two
  compiled functions with the forward and inverse maps of `machineEquiv`.
  `no_zero_equivalence` rules out **any** bijection to `BitVec 0` at
  length zero. Cleaning preserves two distinct signs there.
* `recast_signed` identifies conversion through a resized sequence
  with machine sign extension at any two positive widths. By
  `recast_unsigned_iff`, zero extension gives the same result exactly
  when the result is no wider than the input or the sign bit is clear.
  In a widening, the bit just above the input distinguishes the casts.

`Conversion.standard` recovers a symbol from a Standard specification
job and scoped lookup. It proves the following comparisons for every
type assignment in both induced target models, after transporting the
Isabelle value back. `Conversion.targets` works directly on the catalogue
models at any positive width profile, including HOL4's `dimindex`.

| Machine_word symbol | Compiled Word computation | Agreement |
|---|---|---|
| `proverWordFromInteger` | Write the integer at the machine width, then project | Always |
| `signedIntegerFromWord` | Read the represented word | Always |
| `unsignedIntegerFromWord` | Read the represented word | Exactly when the sign bit is clear |
| `bitlistFromWord` | Read at the machine width, then reverse | Always |
| `signExtend` | Represent, resize, then project | Always |
| `zeroExtend` | Represent, resize, then project | Exactly under the cast criterion above |
| `lNot`, `lAnd`, `lOr`, `lXor` | Apply the sequence operator, then project | Always |
| `arithShiftRight`, `shiftLeft`, `shiftRight` | Shift at the machine width, then project | [Exact conditions for each shift](#bitwise-operations) |
| `signedDivide` | Represent both operands, apply `bitSeqDiv`, then project | [Divisibility and sign for nonzero divisors, modular criterion at zero](#which-divisions-agree) |

The comparison for signed division quantifies over every Num profile
for the sequence computation. Its selection supplies the matching
reader and writer. The machine side always uses the native operation
from the specified job.

The [tests](../../../Silmaril/Logic/Lem/Library/Word/Transfer/Tests.lean)
use two distinct dimensions in one mathematical profile.
The [HOL4](../../../tests/lem/library/words/WordLawsScript.sml) and
[Isabelle2026](../../../tests/lem/library/words/WordLaws.thy) replays
prove the following laws directly about the generated definitions.

* `resize_multiple` works at every strictly positive natural width.
  It expresses the old signed value as the new one plus an integer
  multiple of 2 raised to that width. The induction reads the low
  bit first and treats the last retained bit as the new sign.
* `resize_signed` and `write_signed` identify the exact integer
  returned by the reader with the native signed interpretation after
  wrapping. The cleaned prefix fits below the sign bit, so the result
  lies in the signed range.
* `project_represent`, `represent_project` and `exact_iff` give
  both round trips and the condition for preservation of the whole
  input constructor. Redundant sign bits and the length tag matter.
* `resize_cast` and `resize_unsigned_iff` prove the same two cast
  laws as the Lean comparison. Widening the four-bit word 15 to a
  byte through the generated sequence functions gives 255. Zero
  extension gives 15.

The machine widths are arbitrary HOL4 type dimensions and Isabelle
type lengths in class `len`. Neither proof assumes a clean input or
an existing finite length. The release runner audits these conclusions
alongside the claims. Each kernel checks its own equations.
Run `lake build --wfail +Silmaril.Logic.Lem.Library.Word.Transfer.Tests`.

### Bitwise operations

The [compiled bitwise laws](../../../Silmaril/Logic/Lem/Library/Word/Bodies/CombineLaws.lean)
cover the original [combiner and aliases](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L120-L148).
The combiner imports the actual paired-list export from
[Standard](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Boundary/Linked.lean).
Its `padded_zip` theorem applies to any operator, even an asymmetric
one. The replay compares the helper's entire declaration, recursive
binding and termination directive with the release text.

* `combine_eq` proves that the compiled function cleans both inputs,
  pads the shorter prefix with its own sign, combines the bits in
  source order, then cleans the result. The result is unbounded when
  either length is absent. Otherwise it has the larger length.
* `Bitwise.replayed` identifies the original value binding and gives
  its lowering and meaning. `bitSeqAnd`, `bitSeqOr` and `bitSeqXor`
  have no separate signature. Their operators use the [Bool
  catalogue](../../../Silmaril/Logic/Lem/Library/Boolean/Defs.lean).
  `Bitwise.cross_target` compares satisfaction of each equation for
  every candidate on two independently allocated tables.
* `Bitwise.project_eq` uses the compiled integer reader to compare
  with the machine operator at any observation width. Neither input
  has to be normalized, bounded or tagged with that width.
  `Conversion.standard` also gives the comparison for the actual
  installed machine symbol. For shifts it uses sequences with the
  same finite length as the machine word.

The replay checks an order-sensitive operation on ragged prefixes.
It also replaces XOR with OR and verifies that the alias still
typechecks but fails the term comparison. Both native kernels check
`paired_bits`, `bitwise_sequence` and `bitwise_operators` on the
generated functions. The projection proof uses Lean's bit-vector
model of the machine operations.

The [bitwise comparison](../../../Silmaril/Logic/Lem/Library/Word/SequenceLogic.lean)
concerns the reference operations. Complement, conjunction, disjunction
and XOR commute with projection at **any** common width, even for inputs
of different or unbounded lengths. The following results use a sequence's own finite width.

* Arithmetic right shift agrees for every count.
* Left shift keeps the sequence's old sign. At positive width it agrees
  exactly when the shifted machine word has that sign.
* A positive logical right shift acts like an arithmetic shift with the
  top bit cleared. It agrees with the machine logical shift exactly when
  the sign is clear, the count is at most one, or the width is at most one.
  For example, shifting the four-bit representation of −1 right by two
  gives 7 in Word and 3 in Machine_word.
* `setBit_machine` updates only positions below the sign and only with a
  nonempty original prefix. With an empty prefix the padding has length
  exactly the requested position, so the subsequent
  [list update](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L767)
  has no effect. Two sequences equal after cleaning can therefore
  differ after setting the same bit. Structural equality and this
  operation require access to the original representation.
