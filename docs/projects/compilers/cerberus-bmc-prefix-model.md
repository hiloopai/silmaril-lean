# One sampled PNVI model of the prefixed reader

The comparison Load selects the prefix Store of 18. The result Load
selects the no-arm Store of 31. Both read the same four bytes. These are
decoded observations of one fresh invocation of the [wrapped Core
reader](cerberus-bmc-observed-prefix.md) at Cerberus
[`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`][pin].
The [model packet][packet] belongs to the process that also produced
all five earlier-stage streams in this run.

## Derived view

The table below is derived from [model.sexp][raw]. The selector declaration
ID is 2147484129. Each application has the Load's Event as its argument.
Event identity consists of the AST ID and its nullary constructor
declaration ID within this invocation. Constructor enumeration order agrees
with aid order here. The two orders need not agree.

| Aid | Action | Event AST / declaration | Active | Clock | Primitive | Selector result AST / declaration |
|---:|---|---|---|---:|---|---|
| 0 | Create as initial Store | 1322 / 2147484105 | yes | 0 | unspecified | |
| 1 | initializer Store | 1351 / 2147484103 | yes | 1 | 17 | |
| 2 | prefix Store | 1286 / 2147484107 | yes | 2 | 18 | |
| 3 | comparison Load | 1331 / 2147484108 | yes | 1 | 18 | 1286 / 2147484107 |
| 4 | yes Store | 1402 / 2147484109 | no | 1 | | |
| 5 | no Store | 1320 / 2147484110 | yes | 3 | 31 | |
| 6 | result Load | 1321 / 2147484111 | yes | 1 | 31 | 1320 / 2147484110 |

The single read-write allocation has ID 1, base term 390, evaluated
base 67488, size and alignment 4. Each active action has pointer
provenance 1, index 67488, byte offset 0 and inclusive Event endpoints
[67488, 67491]. All actions have non-atomic signed-int access types.
The inactive Store keeps its identity, false mask and clock. The observer
projects no location, payload value or selector for it. The raw model
printer can still assign functions on that Event. The extracted return is
specified 31. There are 36 active ordered pairs including the initial
write, and two ordinary report edges, 2→3 and 5→6.

## Reproduce and inspect

Use the [original build instructions](cerberus-bmc-observed-prefix.md#what-was-run)
and a fresh directory. The [runner][runner] applies the original six
overlays and then the [model observer][overlay] to a fresh archive.
The flags, CAT, input, prepared library and local Core construction
are unchanged. The caller supplies a fresh random session ID for each
process. At the pre-filter cut the observer writes `stage.id` and saves
the owner and action objects. At extraction it requires physical identity
of the ordered action objects with the memory model's list. This check
relies on initial-first order in this profile.

```bash
tools/cerberus-bmc/capture-prefix.sh /tmp/cerb-pin /tmp/prefix-observed --model
T=Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded
lake build --wfail +$T.Observed.Projection.Model.Audits +$T.Observed.Projection.Audits +$T.Observed.Audits +$T.Calls.Thms
I=Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed
lake build --wfail +$I.Audits +$I.Queue.Audits +$I.Queue.Relations.Audits +$I.Queue.Complete.Audits +tests.cerberus.BmcObservedPrefix
G=Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic
lake build --wfail +Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder.Audits +$G.Smt.InstalledOrder.Audits +$I.Queue.Complete.Order.Extract.Audits +$I.Queue.Complete.Order.Audits
lake env lean -DwarningAsError=true -DautoImplicit=false tests/cerberus/BmcObservedPrefix.lean
```

The [enumerator][enum] checks with no assumptions. The hook observes
the first SAT iteration at solver depth 2 after [Generic extraction][extract]
and before the blocking assertion. It uses the same Z3 model, completion
off, and exclusive output files. A second extraction would fail the
one-sample exporter. The process exited successfully. No conclusion
about uniqueness or the status of the final non-SAT check follows.

* `model.sexp` is the direct observer serialization. Its scope repeats the
  nonce, full owner symbol, iteration 0 and depth 2 on sources, selector
  applications and pairs. The observer checks the Event inventory and
  signature, action fields, raw and installed guard agreement, loaded
  payload wrapping and PNVI constructor decompositions. It evaluates the
  index subtraction, both Event endpoints, all clocks, applications of
  the actual inverse declaration and both pair functions. The report
  comes from the extracted witness. No graph is read.
* The gzip files preserve the observer's raw text dumps of the Generic
  assertion list, the 1714 installed solver assertions and the model.
  The [manifest][hash] covers uncompressed bytes. These are Z3 printer
  outputs. The [complete certificate](#all-1714-installed-assertions)
  interprets every assertion in the installed dump. Queue installation remains an observation.
* The [input hashes][inputs] cover C, CAT and the executable. The observer
  has a [separate digest][patchhash]. The [original manifests][base]
  also describe the matching versions, runtime, shared libraries, preceding
  overlays and five independently regenerated streams. Those streams and
  stderr compare byte for byte, so their content is stored once. Stderr
  includes the existing Z3 4.13.3 warning about `model_compress`.
* The runner checks both processes against each other and the recorded
  data. Only the nonce is substituted in temporary model comparisons.
  A second clean build reproduced all these observations, with different
  executable digests (`afd8314a…` and `390a3838…`). The build paths
  differed. There is no binary reproducibility or authentication claim.

## What Lean checks

The [packet test][test] first replays both registered arms and checks
the ordered projection. It joins the metadata base to the Create pointer
DAG's address child, verifies the provenance numeral and signed-int types,
and runs `Initializer.executeSlot` with the observed lookup slice, empty
ambient environment, fuel 256 and a separate Raw seed (next ID 6, last
address 109). The model-side location uses the observed allocation,
initializer operand and the supported signed 32-bit bounds. Those bounds
are supplied profile facts. Raw allocation numbers and PNVI indices
are separate.

[The decoder][defs] uses `Generic.Receipt.checkStatic`'s typed site
bijection, covering inactive positions too. It checks row roots, IDs,
roles, activity, operands and spans against the checked inventory.
`targets` inverts the returned Event over the entire carrier. Only then
does `resolves` require a unique active Store, the right declaration
and the reader's own argument. Non-reading positions receive a local
self selector. [Every clock][clk] comes from the sample. The decoder
recomputes the full active matrix and its noninitial RF restriction and
compares both as multisets. It runs BaseWitness and the cached ordinary
RC11 checks on those same choices.

[The public theorems][thms] apply to accepted tables over checked
single-slot chains. `selected` proves unique inversion. `footprint` and
`equations` derive the full-byte observation and the [ordered location
equations][loc] with the [RF bit][rf] in each recorded active pair.
`witness` proves satisfaction and round-trip decoding for the repository's
finite witness script. It uses ordered-slot coherence via
`activeReadAgreement` and `readSources` to force the last prefix writer
(or initializer) and the taken arm. `endpoints` connects those sites
to the observed Event applications. The local script fixes scalar
metadata before compiling. It differs from the native assertions.

The executable constructs a successful certificate for the recorded bytes.
It also redirects the guard selector to Create while updating both RF
tables consistently. That candidate passes the base check and fails
ordinary CAT. Other controls damage scope, application arguments, clocks,
locations, roles, activity evidence or the report. Reordering the model
tables succeeds.

The RF and location results start at decoded inputs. Process provenance, observer
fidelity, Z3 evaluation, file parsing and this concrete acceptance run
remain outside the proofs. There is no proof of native encoding equivalence,
schedule realization, solver correctness, completeness or arbitrary C inputs.

## Two installed address roots

The [pinned encoder][addresses] installs base and maximum equations
for every action with an address. The Store with aid 4 is inactive,
yet both equations are unguarded. The [display][display] assigns
`_502_546!107` the value `null_pnvi`. It gives the Event base 67484
and maximum 67487 but omits the result of `get_addr(null_pnvi)`.
There is no second active span.

| [Installed][installed] slot | [Generic][generic] slot | Decoded address equality |
|---|---|---|
| 490 | 311 | E4 base equals the selector applied to the displayed pointer |
| 497 | 318 | E4 maximum equals the let-bound address constructed from the selector's index plus 3 |

All slots are zero based. [Installed.certified][installed-thms] is a
closed kernel check of a [sparse transcription][installed-defs]. Lean
reads the two complete printed expressions and seven define-fun forms
at display positions 34, 94, 96, 103, 104, 132 and 133. It checks the
pointer constant, clock, base, guard, aid, kind and maximum, including
the formal argument, sort, ordered ite branches and fallback of each
function. The maximum root retains the let and its address constructor.
The variable is available only in the body. Both sides of each equality
denote addresses.

The restricted signature reconstructs the seven Event names, the two
observed EventType values and the [pointer][ptr-sort] and [address][addr-sort]
datatypes. It does not recover a native declaration table. The pointer
selector is field 1 of constructor 0. The index is field 0 of the sole
address constructor. The interpretation uses `Body1.Pointer.address`
and `SameLoc.Address`. An allocated pointer supplies its own address.
Each completion chooses one address for null and one for the function
constructor. The displayed definitions stay fixed.

For every such completion `c`, `base_iff certified c` and
`max_iff certified c` each give truth of that installed root iff
`c.nullIndex = 67484`. The [proof][installed-proof] evaluates the
decoded terms, then uses constructor injectivity and integer arithmetic.
`completions` supplies one extension with null index 67484 satisfying
both and one with 0 falsifying both. Both set the unused function index
to 0. No value for the hidden native selector was observed. The other
131 displayed bodies and unprinted ordinary functions such as `sc!185`
are outside this interpretation. No assignment to them is required.

### Attachment and limits

The executable [packet regression][test] decompresses the three files
from this session and parses ordered S-expressions, preserving bars,
child order and duplicate positions. `connected` transports the certificate
to the input lookups of any successful check. It establishes the counts
(1,714 installed, 1,532 Generic, 138 definitions) and the entire Generic
block starting at 179. Selected trees must agree exactly, modulo whitespace.
Even changing both streams to the same well-typed tautology fails.
The test compares all seven displayed aids, kinds, clocks, activity and
active endpoints as a multiset with the already checked observer rows.
The printed terms carry no session nonce or native AST identity. Their
association to the process relies on the existing fixture and manifest.

The closed theorem starts at the reified text. File IO, decompression,
matching the transcription to the complete files and comparing the observer
rows run outside the kernel. Following the [earlier seven-root certificate][seven],
the occurrence check is separate from satisfaction under a single shared
interpretation. That earlier six-Event receipt has different ordinals and
cannot supply this selector.

## Ordered certificate for 525 assertions

[Queue.certified][queue-thms] checks one explicit interpretation of the
selected signature. It proves successful interpretation of 28 complete
displayed definitions, preservation of their bodies on **all** argument
tuples and truth of every selected assertion. [Queue.coverage][queue-thms]
proves that the indices are exactly the following increasing list and that
the other 1,189 indices form its complement in the 1,714 installed positions.

| Installed slots, inclusive | Count | Checked trees |
|---|---:|---|
| 179–423 | 245 | address, data and control dependencies, PO and asw |
| 465–471, 479–485 | Thread IDs identify E0 as initial. Static kinds identify E3 and E6 as loads and the other five as stores, even when inactive. |
| 426–457 | 32 | guarded coherence clock inequalities and clock facts |
| 458–506 | 49 | aid, tid, guard, action kind, base, maximum and memory order |
| 514–562 | 49 | same location, including inactive pairs |
| 563–611 | 49 | critical section relation |
| 612–660 | 49 | sb-or-RF clock implications with inverse applications |
| 661–709 | 49 | SC clock implications |
| 1711–1713 | 3 | alignment and bounds |

Slots 490 and 497 are evaluated again using the same PNVI completion and
counted once. The [relation certificate](#ordered-relation-certificate-for-1526-assertions)
extends this result to 710–1710.

### Signature, interpretation and proof

This first cut uses the [reifier][queue-defs] over Bool,
unbounded Int, seven Events, the [six action kinds and sixteen memory
orders][kinds], Addr_PNVI and Ptr_PNVI. It admits only the enumeration
constants needed here. NA has ordinal zero. The symbol profiles are
reconstructed from the printed declarations, applications and pinned
datatypes. Each definition in this cut takes zero, one or two Event arguments. Its
body sees only its own formals and builtins. Other declarations, recursive
references, duplicate names, malformed calls and missing ordinary names
fail. Simultaneous let bindings use the outer scope for every right-hand
side. Both arms of each ite and unused bindings must typecheck. The depth
limits are 24 for roots and 40 for bodies.

The selected [display][display] indices are 4, 7, 8, 34, 37, 38, 40, 53,
81, 93–96, 102–105, 112, 114, 119, 123, 126, 129 and 131–134, 137.
This first table omits the other 110 bodies. Calls retain the
elaborated body with a fresh argument frame. `preserves` proves lookup
and application agree with body denotation at every declared tuple.
`Term.eval` interprets the sorted syntax independently of the truth check.
`sound` turns a successful check into elaboration and true denotation for
each occurrence. The [closed proof][queue-proof] uses kernel reduction
on the [expanded printer trees][queue-packet], with no solver, diagnostic
truth values or native decision procedure.

The one unprinted ordinary function, [sc!185][sc-clock], is Event → Int
and is set to constant zero. The printed psc function is always false.
For `get_addr`, allocated pointers project their own address, null gets
67484 and the function constructor gets 0. These choices complete this
signature only. The hidden native values are unknown. `observations`
proves that changing just the null index to zero preserves the same
seven readout rows while invalidating the field block. The executable
checks that precisely 490 and 497 fail among the selected roots.

### Attachment and sample agreement

`accepted` transports the proof to the original installed lookups of any
successful `Packet.attach`. It retains the earlier ordered check, compares
every selected tree and definition at its exact slot before let elimination,
and checks that the display leaves sc!185 unprinted. It also pins the twelve
literal true occurrences and the repeated tester pairs 106/112 and 121/127
in the scalar prefix by syntax only. The attachment does not freeze every
unselected tree. Exact file identity relies on the [manifest][hash].
Decompression, parsing the files and running the comparison are executable
checks outside the closed theorem.

The kernel readout covers aids, thread IDs, Load/Store kinds, NA, guards,
clocks, active pointer provenance, indices, offsets, endpoints and the
evaluated writer aid on each active Load. E4 has no sampled cell. The
[packet test][test] matches the rows by evaluated aid against the scoped
observer sample, resolving returned Event identities in that sample.
It compares all 36 ordered active pairs using the printed same-location
function and the read test with inverse result. It checks both selections
2→3 and 5→6 without using payload equality. These comparisons are external
to the kernel readout proof. Loaded payloads and the returned integer
remain outside the ordered certificate. This gives no full-queue, native
solver, scheduling or arbitrary-model guarantee.

## Ordered relation certificate for 1,526 assertions

[Relations.certified][relations] extends the 525-position certificate by
exactly 1,001 installed occurrences from the same packet. It interprets
46 complete printed bodies together with one SC clock. Every selected
root elaborates and evaluates to true under the unchanged `Queue.chosen`.
[Relations.coverage][relations] proves equality of the union as indexed
trees, the exact increasing sequence 179–423, 426–506 and 514–1713,
and its **188-position complement**. The scalar prefix 0–178, RF
payload implications 424–425 and loaded values 507–513 are covered by
the [complete certificate](#all-1714-installed-assertions) below.

### Printed dependencies

The [new display rows][relation-defs] have two Event arguments and
Boolean result. No new sort, primitive or unprinted choice is needed.
The table below lists all 18 additions by original display index.
Case lists retain their printed order and fallback.

| Display indices and symbols | Printed bodies |
|---|---|
| 97 conflict!166 | 17 false cases, otherwise true |
| 108 fr!175, 111 eco!174, 116 hb!177, 121 rfstar!182 | 1, 15, 15 and 8 true cases respectively, otherwise false |
| 122 hb!145, 125 scb!170, 128 mo!176 | 15, 15 and 6 true cases respectively, otherwise false |
| 98 hbf!172, 101 psc_f!168, 110 rs_prime!181, 113 sw_prime!179, 118 sw!178 | constant false |
| 120 fhb!173, 124 race!165, 127 rs!180, 130 sb_neq_loc!171, 136 psc_base!169 | constant false |

The new roots also call ten earlier definitions at 93, 94, 103, 112,
114, 129, 131, 132, 134 and 137. All 28 original bodies remain in
the enlarged table. The other 92 printer definitions are outside this
proof. `Preserves` covers all tuples of each selected declaration, even
pairs that the assertions never demand.

[The extension proof][agreement] traces each earlier lookup to its
defining row or the single SC binding. `extension` proves lookup agreement
for included displays that decode successfully and introduce no numeral
names. `weaken` transfers successful reification with exactly the same
typed term, by induction on fuel and under arbitrary local scopes. In
particular, simultaneous right-hand sides keep their outer environment.
Numeric names must stay free because atom lookup precedes the numeral
fallback. `conservative` instantiates both facts for this packet. The
earlier truth proof therefore transfers without evaluating those roots
again in the kernel.

### Order and semantics

The [five kernel checks][grids] use the existing typed interpreter and
`Queue.sound` on complete trees. [Composition][relation-proof] joins
their results with the old roots, inserting them before the trailer.

| Installed slots | Content in printer order |
|---|---|
| 710–926 | Three groups of seven negations, then race, conflict, psc and psc_f |
| 927–975 | psc_base |
| 976–1024 | scb |
| 1025–1318 | sb_neq_loc, hbf, fhb, eco, fr and mo |
| 1319–1710 | hb!177, sw, sw_prime, rs, rs_prime, rfstar, sb and hb!145 |

Each of the twenty grids contains 49 ordered pairs. Eighteen use
descending coordinates. In the [candidate split][candidates], fr starts
with 14 pairs headed by E6 and E3. The mo grid starts with the 25 pairs
over E5, E4, E2, E1 and E0. Each appends the remaining pairs equated
to false. E4 stays in the static writer domain. In the sb equations,
E0 has an explicit initial-to-noninitial disjunct even for inactive E4.
The [last grid][assembly] relates the distinct hb symbols. Their case
lists differ despite agreeing on every pair. Self-applications in the
hb!177 and rfstar equations use fixed displayed functions. No least
fixed point or scheduler property follows from these equations.

`linked` attaches installed slot i to Generic slot i−179 throughout the
new block, using the earlier full Generic equality. It retains all earlier
attachments, including the repeated scalar syntax. The [packet test][test]
compares complete S-expressions before let elimination. It rejects
synchronized swaps and duplicates, truncation, peer capture, a changed
inner disjunction, loss of the inactive initial edge, a reordered hb
body and a false mo interpretation. The decimal reader permits leading
zeros. Exact tree comparison still distinguishes changed token spellings.

`observations` checks both null choices against the seven rows and
retains the failing field block for the alternative. The executable
compares the two readouts and active matrices to the scoped sample and
finds exactly slots 490 and 497 false with the alternative. The kernel
proof starts from the reified trees. Gzip, file parsing, comparison to
the recorded bytes and native process provenance stay external. This
relation proof alone gives no recovery of hidden solver values, native
encoder correctness, arbitrary-model result or full-queue satisfaction.

## All 1,714 installed assertions

[Complete.certified][complete] closes the remaining 188 positions in a
single interpretation. The [ordered list][all-roots] has first coordinates
exactly `List.range 1714`. Every row resolves to a typed Boolean term and
evaluates to true under `model` and `Queue.chosen`. The theorem also gives
the lookup statement for every `Fin 1714`. Its proof takes no input from
a solver, a sample readout or an executable assertion check.

| Added slots | Whole trees checked |
|---|---|
| 0–92 | 16 minima, 16 maxima, 16 sizes, 12 unsigned flags and powers 0 through 32 |
| 93–178 | Conversion, comparison, guard, allocation and return constraints including all repetitions |
| 424–425 | The two [well-formed RF implications][wf-rf], including their six simultaneous let groups |
| 507–513 | Two read and five write payload equations including the initial Create and inactive Store |

The [composition proof][all-proof] uses the preceding 1,526 proofs.
`conservative` proves lookup extension and equality of the entire
resolved term at each earlier position. `prior_evaluation` transfers
its denotation for any choice of the PNVI and SC fields.
The [new reductions][all-checks] evaluate only the missing blocks for
truth. Separate kernel checks establish order and the sample projection.

### What completes the interpretation

[Complete.display][complete] checks display indices 0–137, successful
decoding, name uniqueness including quoted aliases, and invocation
agreement with every decoded body on **all** tuples of its declared
domain. [The table][all-display] adds 92 definitions. They include
the 60 machine constants, 12 Int and 12 Loaded_Int constants, the
exponent function, four allocation functions, rval, wval and mod0.
Each body is checked with its own formals and no ordinary globals.
Integer, integer-pair and address frames extend the Event profiles.
The nested exponent body has 32 cases and returns 1 otherwise.
All 137 directly referenced definitions and the unused binary mod0
are retained. Changing just the latter can leave all roots true
while breaking the display attachment.

The ordinary table also includes one SC clock, the 20 absent dlt
and 19 absent r constants set to zero, and the two [sequence
flags][seq-vars] set to false. The names are explicit. In particular
`r_396_552!113` at display 31 keeps its printed value −2147483650.
Integers are unbounded. The queue uses unary and binary minus,
binary and ternary addition, multiplication, comparisons and 20
integer mod applications. There is no division term. Nonzero divisors
use Euclidean remainder. At zero the interpretation chooses zero
consistently. The printed mod0 body is also zero on every pair.
Its name alone would not identify a solver operation.

Allocated pointers project their own address. The earlier off-constructor
indices 67484 for null and 0 for the function alternative are unchanged.
The [loaded datatypes][payload-defs] follow the pinned [C type spine][c-types],
[loaded wrappers][loaded-get] and [base and array sum][loaded-sort].
An off-constructor outer projection gives a base specified zero or
a specified constant array of base specified zero. Base projections
default to specified zero or specified null. A payload getter defaults
to zero or the same constant array. The C type projection defaults to
signed int. These choices form one shared interpretation throughout.

### Resolution and equality

The [resolver][all-resolve] reuses deterministic elaboration for trees
without indexed tests or overloaded getters. For the remaining trees
it enumerates both field signatures of each printed `get_Int` and
`|get_(Array Int _base_Loaded_ty)|` occurrence and accepts exactly
one complete Boolean typing. Field zero returns the payload and
field one returns Ctype. All RHSs see the outer scope. A repeated
binder use shares its resolution. Both ite branches and unused
bindings must typecheck. Resolution never uses the truth value.
In each RF root the comparisons constrain a!20 to Int and select
constrains a!2 to an integer-indexed array. The equality branch
uses the base writer payload in this sample.

Arrays in the executable representation are constant arrays with
finite updates. [The proofs][array-proof] give read after write and
extensional equality over **all Int indices**. Equality checks the
union of written keys plus the defaults. A fresh integer outside
both supports recovers equality of defaults in the reverse direction.
Raw arrays, their loaded wrappers and the outer payloads have
function-based meanings. `equality` covers every supported sort and
`congruent` checks every admitted unary operator. Neither array variables
ranging over arbitrary functions nor a general theory of arrays are
needed. There are two select occurrences and no store applications
in this queue. The regressions also exercise updates and overwrites.

### Attachment and sample

[Complete.linked][complete] transports the closed result to inputs
accepted by [the exact comparison][all-packet]. It compares every
installed and displayed tree, including original tokens, let groups,
duplicates and defaults. Generic is the 1,532-tree slice starting at
179. The [packet test][test] reads the gzip files and checks this
premise externally. It exercises synchronized swaps, a same-valued
pointer substitution, a missing duplicate, changed inactive evidence,
overload ambiguity, wrong sorts, shadowing and the two null completions.
The alternative still reproduces the readout but fails exactly 490
and 497. File IO, byte provenance, parsing the actual bytes and the
reconstructed signature remain distinct from the kernel theorem.

`observations` separately checks the seven rows, six active payloads,
36 active ordered pairs and specified return 31. The [RF predicate][rf]
tests the reader role and inverse Event result. E3 selects E2 and
E6 selects E5. At 512 the inactive E4 write still has an unguarded
equation. Its printed conversion yields −2147483650, which agrees
with wval and contributes no sampled cell. The executable compares
the projected fields by evaluated aid with the scoped observer, resolving
its Event identities and comparing the reported edges as well. The
observer records unspecified status without a C type and reports a
return value without proving native term identity with the printed
return symbol. The comparison respects those limits.

This proves satisfaction for one completion of the reified printer
trees. It does not recover hidden model choices, establish native
encoder or solver correctness, or give a general source execution,
scheduling or completeness theorem.

## Which writer can an active load select?

[InstalledOrder.latest][order-thms] works for any finite source-ranked
inventory meeting [Profile and Equations][order-defs]. Create at rank 0
and the explicit initializer at rank 1 are active writes. All
events except Create are on one ordinary thread. All rows
are non-atomic loads or stores. On active pairs require one common
location in both directions, no ASW, and PO exactly for increasing
ordinary pairs. Later guards may be arbitrary. Source rank is independent
of clock values and enumeration order.

The hypotheses use the following semantic projection of this packet's
zero-based slots. The [relation trees][relation-defs] retain the actual
pivot permutations and candidate filters.

| Slots | Order obligations |
| --- | --- |
| 424–425 | For each active read, its total inverse Event selects an active write with same_loc(read, write). Payload is separate. |
| 465–471, 479–485 | Thread IDs identify E0 as initial. Static kinds identify E3 and E6 as loads and the other five as stores, even when inactive. |
| 426–457 | Create clock zero, all ordinary clocks positive even on inactive rows and reads. Distinct active writes at the same location cannot tie. |
| 1613–1661, 1319–1367 | Guarded sb includes initial-to-ordinary edges. Ordinary hb uses the direct sb or sw step and the recursive left step through an active pivot. This uses hb!177, distinct from the final export. |
| 1270–1318, 1221–1269, 1172–1220 | Guarded mo from strict integer write clocks, fr from inverse RF then mo with unequal endpoints, eco from RF, mo, fr and the two compositions with RF. |
| 724–730 | No active diagonal of hb followed by eco through an active pivot. |

Every increasing active pair has sb and hence hb. Each backward RF,
mo or fr edge would give a forbidden diagonal. Disjoint roles, strict
clocks and the fr disequality exclude loops. If an active write intervened
between a selected source and its read, integer totality and the ban on
backward mo would put the intervening write later in mo. Then fr would
point backward from the read. This proves strict precedence and absence
of intervening active writes, hence uniqueness, even with equal payloads.
The initializer excludes Create even for an empty prefix. No least fixed
point for hb or separate equation for sw is needed. Inactive reads and
nonreads have no selected-source guarantee. [passes][order-thms] adds
only the selected value obligations to derive finite RC11 acceptance
for the supplied choices.

### From ordered roots to order equations

[Extract.equations][extract-thms] derives the equations over variable
typed function bodies and completion choices for this seven-Event
printer. Its four premises are

* [Admits][extract-defs], which checks the table inventory and agreement
  with 20 typed bindings, including arities. The bodies can vary. For
  the two overloaded roots it conservatively requires lookup agreement
  on every spelling in the trees, including binders and operators.
* `attachedOrder rs = true`, which checks all 1,714 occurrence labels in
  order and the complete trees at the 300 positions above. This counts
  286 order roots and 14 partition roots. The comparison precedes let
  substitution and preserves repeated occurrences.
* `Satisfied fs c (select rs)`, which requires resolution and truth at
  those positions only. The other 1,414 trees need no truth premise.
* [project fs c = some u][order-project], which reads the same
  interpretation at all seven Events and 49 pairs. It checks aid
  assignment, memory orders, supported thread IDs and load/store forms,
  base integer payloads and field availability. It accepts no expected
  selector or CAT verdict as input.

[Resolution][extract-resolve] checks the typed templates with symbolic
bodies. A [small tactic][extract-reduce] submits reflexivity proofs to
the kernel. The grouped mo and fr grids include explicit false cells.
The eco binder order has to recover the correct pivot in each composition.
[Lookup transport][extract-lookup] extends the deterministic resolutions
and preserves the full overload search for RF. Truth at each occurrence
then applies to the same typed term by injectivity of `some`.

[Cell inversion][extract-cells] turns disjunctions into searches through
active pivots and uses the static partition to justify the candidate
filters. Both full RF roots resolve with the payload condition intact.
For an active load, substituting its inverse Event into the nested calls
gives the writer role, location **from read to writer**, and writer
activity. Inversion also retains the [typed payload condition][extract-terms]
from the same occurrence.

### Selected scalar values from 302 roots

[Extract.interpreted][extract-thms] uses the same 300 roots. For each
active read it relates the read to **the writer chosen by this model**.
The [projection proof][extract-projection] uses the static role roots and
the successful vertex lookup to recover `rval` for the load and `wval`
for its selected store. Both must be base integers. Substituting the
inverse Event into the nested writer call identifies the correct row.

The [scalar lemma][extract-scalar] applies to any index. With a base
writer the indexed value in a!4 is the whole value, so both tests
in a!14 use the same unspecified bit. The array and pointer alternatives
remain in the original typing. The read's obligation depends on the
writer.

| Writer payload | Required read payload |
| --- | --- |
| Specified integer n | Specified n, even if n lies outside the interpreted limits |
| Unspecified | A specified integer between the interpreted limits, inclusive |

[Extract.allows][extract-thms] specializes this result to
[ValueFacts.Allows][value-facts]. [attachedValues][extract-defs] adds
the exact signed int minimum and maximum trees at installed slots 2
and 18. Their display positions are 75 and 10. [The proof][extract-values]
uses satisfaction of both equalities to derive −2147483648 and
2147483647 from the same table. The 302 labels are strictly increasing.
All 1,714 labels are checked and the other 1,412 trees require no truth
premise. No extra signature bindings or model choices are needed.

The [packet test][test] widens each limit separately. The original 300
roots can all hold while the signed value check and just the changed
endpoint assertion fail. It also tests exact syntax, overload ambiguity,
inactive reads, asymmetric locations, changed clocks and a stale writer
with an equal payload. That writer passes the RF value test and fails
the order constraints.

### Active one-slot profile from 188 roots

[Extract.structureOf][extract-thms] derives both [Profile][order-defs]
and [Geometry][extract-defs] for any admissible function table and
completion with successful projection. It needs the exact 1,714 labels,
attachment of 188 complete original trees, and satisfaction of just
those trees. Fourteen are the thread and kind rows shared with the
order proof. The other 174 are as follows.

| Installed positions | Count | Consequence |
| --- | ---: | --- |
| 99, 115, 130, 156, 173, 174 | 6 | Pointer links including both full guarded argument conjunctions |
| 326–374 | 49 | PO at increasing ordinary ranks except (4,5) |
| 375–423 | 49 | ASW false, independently of sw |
| 472–478 | 7 | Exact mask in rank order, true, true, true, true, b, ¬b, true |
| 486–499 | 14 | Base and inclusive maximum for every site |
| 514–562 | 49 | Each ordered same_loc bit from its own [location formula][loc] |

[ProfileAdmits][extract-defs] extends the 20 binding checks with ASW,
maximum address, allocation base, flag, four pointers and two Loaded_Int
arguments. It checks names, arities and typed body lookup. It imposes
no expected outputs. [The typed templates][site-terms] resolve against
these open bodies. The deterministic resolution proof transports them
to the full table. This structural result uses no RF, coherence or
signed limit assertions.

The [projection][extract-projection] and the 14 static rows recover
E0 as initial, E1–E6 as ordinary thread 0, and all seven non-atomic
forms even when disabled. E0 and E1 are live stores. Their identification
as Create and initializer follows the fixed site assignment of this
packet. The guard equations exclude co-activity of E4 and E5, so the
missing PO edge between them does not constrain the active order.
Create has no PO edge to E1. The sb equation supplies that edge.

[Pointer inversion][site-geometry] gives allocated(1,B) at every active
site for the interpreted base B. The guard in each conditional link
is the same flag used in the activity mask. Thus each active span is
B.index through B.index + 3 inclusive. There is no constraint here that
the disabled pointer must share B. The [pair proof][site-profile]
uses address equality for read/read, the disjunction of containments
for write/write, and the reader base within the writer span in both
mixed directions. For example 548 gives (2,3) and 560 gives (3,2).
Neither direction is inferred from symmetry or RF. Overlap alone
would not identify an allocation.

[Extract.transport][extract-thms] interleaves the structural and
selected-value supports in [476 strictly increasing positions][site-cert],
with the partition counted once. The other 1,238 positions need no
truth premise. [Order.captured][order-capture] restricts the full
certificate and applies this implication to the independently projected
model. This yields Profile, the order equations, latest sources and
finite script satisfaction with the same selectors and clocks. Concrete
reduction checks projection availability and the two read roles.
The operand proof below supplies the sample selectors.

The [packet tests][test] change ASW(0,3) alone. All 302 earlier
assertions remain true and projection succeeds, but Profile fails
and slot 420 detects the change. They also move E6 to a disjoint
span and recompute the location bits. Of the structural rows only
99 then fails. Other checks cover both flag values, altered initialization,
individual directed edges, missing rows and true replacement trees.
The shifted-base alternative exercises the structural support alone.

### Selected operands from 487 roots

[Extract.operands][extract-thms] quantifies over an arbitrary admissible
table, completion and successful projection for this fixed seven-site
inventory. [Attachment and restriction][operand-cert] check the original
1,714 labels and all 487 selected trees in strictly increasing order.
The other 1,227 positions need no truth premise. The 476 earlier positions
include both signed limits, both full RF implications and the guarded
pointer **and argument** conjunctions at 115 and 130.

| Added slots | Consequence in the same interpretation |
| --- | --- |
| 113, 128 | When the corresponding arm is enabled and its argument is specified, fetch its Int into n(560) or n(548) respectively |
| 168, 170 | Fetch n(513) for the specified initializer argument 17 |
| 507, 508 | E3 and E6 payloads equal the first and last primitive load bindings |
| 509–511 | E0 is unspecified signed Int, E1 equals the initializer conversion and E2 is specified 18 |
| 512, 513 | E4 and E5 equal the conversions of their respective arguments, even when inactive |

[OperandAdmits][extract-defs] extends the 30 earlier typed bindings with
19 nullary bodies. They cover the loads, initializer argument, unsigned
bit and three groups of five Int symbols. Eight are displayed and eleven
use completion entries in the recorded table. The implication assumes
no particular defaults. [Resolution][operand-terms] preserves lookups
including absent names throughout the original trees. It checks the
indexed testers, overloaded getter, let scopes and both adjustment paths
on symbolic bodies. Payload equality is inverted through the base and
integer constructors, retaining specifiedness and any unspecified type.

[The value proof][operand-proof] uses 2 and 18 to obtain the signed
interval −2147483648 through 2147483647. The enabled conjunction fixes
the argument to specified 23 or 31. Its fetch then fixes the integer.
Those literals and 17 fit, so `Conversion.inRange` needs no width,
remainder or signedness equation. Independently, latest-write uniqueness
fixes E2 → E3 and either E4 → E6 or E5 → E6 from ranks and the mask.
The selected scalar agreement gives specified 18 and specified 23
if the interpreted flag is true, 31 otherwise. `primitiveLoads`
transfers these facts to the named loads. The comparison is outside
this implication. [Order.capturedOperands][order-capture] now uses the
stronger decision result below to specialize the flag.

The [conversion tree][all-roots] first tests whether the argument
is specified. If so, the range test examines the separate SSA integer.
With E4 disabled, 130 and 128 leave both the argument and its fetch
free. In the [recorded interpretation][all-display] the argument is
specified 71, n(548) is −2147483651 and the unsigned bit is false.
The integer falls below the lower limit. The signed adjustment takes
r(552) = −2147483650 because it is at most the upper limit. Thus 512
requires this specified payload even though E4 issues no active write.
An unspecified argument instead produces unspecified signed Int.

The [executable packet][test] changes only E4's wval result to 23 and
finds exactly 512 false across all 1,714 roots. Synchronizing n(548)
with that change passes the 487, as does a matching unspecified pair.
Changing E5, E6, the last load and n(560) together to 32 fails only
113 on this support. A different table with the opposite flag, updated
pointers, relations and selector, and reload 23 passes all 487 with
the original aids. These are alternate interpretations for tests.
They carry no claim of preserving the displayed definitions or of
satisfying the omitted comparison and return equations.

### Installed decision from 494 roots

[Extract.decision][extract-thms] extends the conditional result to
**every** admissible table and completion satisfying the 494 selected
occurrences on the same successful projection. It derives flag false,
E4 inactive, E5 active, E6 selecting E5 and the specified primitive reload
31. [Order.capturedDecision][order-capture] applies this to the full
certificate. No sample activity bit is used to obtain the flag.

[Attachment and restriction][decision-cert] interleave the following
seven original positions with the 487. Slot 156 stays in the earlier
support exactly once. All 1,714 position labels are checked. The other
1,220 trees need no truth premise. The table shows the order of proof,
which differs from the installed order.

| Slot | Consequence |
| --- | --- |
| 157 | Bind the inner arguments to the primitive guard load and specified 17 |
| 155 | Both are specified, enabling the integer fetches of 18 and 17 |
| 158 | The inner equality yields specified 0 and the second conjunct binds the outer right argument to specified 0 |
| 145 | Both outer fetches yield 0 |
| 159 | The outer equality yields specified 1 |
| 134 | Fetch 1 from the specified test result |
| 135 | Negating equality of that integer with 1 yields false |

The guard load comes from E2 → E3, the prefix store at 511, the RF
payload agreement and the primitive binding at 507. All four facts come
from the earlier implication before the flag is determined. The
[comparison proof][decision-proof] works for specified in-range integers
z and k. When the range includes 0 and 1, the two comparisons and final
negation give the Boolean equality of z and k. Slots 2 and 18 supply
the limits here. No equation fixing signedness, widths, remainders or
the sequence bit is needed for this path.

[DecisionAdmits][extract-defs] adds 27 nullary bindings to the previous
49. The ten displayed bodies are five Loaded_Int arguments or results
and their five Int fetches. The other seventeen are the eight pairs
of width and remainder symbols and seq_1!141. [Typed resolution][decision-terms]
uses the same first load, limits, unsigned bit and branch binding.
It preserves negative lookups and checks every alternative, including
both getter sorts, simultaneous let scopes, adjustment terms and
the unspecified fallback. The unused sequence arm must still type
check. The [printed trees][all-roots] are compared before substitution.

The [packet tests][test] use the alternate true-arm projection above.
With the original comparison bindings only 135 fails. For each of
the other six positions, a separate change to comparison bindings
makes exactly that position false. Every run checks the signature,
inventory, projection, successful typing of all 494 and truth of the
other 493. These executable counterexamples show the contribution of
each added occurrence relative to this support. They do not prove
global minimality or preserve every displayed definition.

Changing the literal to 18 and synchronizing its bindings can make
the altered selection true, but attachment rejects it. An unspecified
E4 store remains possible on the false arm. Without 157 an unspecified
inner argument can propagate through both comparisons and disable the
fetches, in which case flipping seq_1 changes the outcome at 135.
The enabled specified comparison ignores that bit.

### Named installed result from 497 roots

[Extract.namedReturn][extract-thms] derives a successful typed lookup of
`|ret_read_g_484{104}!144|` as **specified 31**. It takes an admissible
typed table, any completion, exact attachment, satisfaction of the
selected occurrences and successful projection on that interpretation.
Neither the return value nor the branch, argument, fetch or reload is
an input to this theorem.

[Return attachment][return-cert] keeps the ordered 494 and inserts
exactly 98, 100 and 176. All 1,714 labels are checked, leaving 1,217
other trees outside the truth premise. The proof uses the rows in
dependency order.

| Slot | Consequence |
| --- | --- |
| 508, already included | The selected E5 → E6 reload gives `load__506_570!142` as specified 31 |
| 100 | Copy the entire Loaded_Int to `_507_571!132` |
| 98 | Specifiedness rules out the first disjunct and the typed getter gives `n_457_572!133 = 31` |
| 176 | The outer let binds the adjustment and unspecified signed int simultaneously. The inner let wraps the in-range number. The specified branch binds the exact return name to that value |

[ReturnAdmits][extract-defs] adds seven typed nullary bindings. The
argument, number and result are displayed at indices 33, 0 and 76.
The two width and remainder pairs (573–576) are unprinted. The witness
uses zero defaults for them. [The generic conversion proof][return-proof]
allows arbitrary values for all four. It transports any specified
in-range last load through the three equations. Here the earlier bounds
at 2 and 18 imply that 31 fits. Neither signedness nor the adjustments
affect that conversion. No out-of-range conversion law follows.
The complete let tree, both branches and both potential getter sorts
are resolved with positive and negative lookup agreement.

[Order.capturedReturn][order-capture] restricts the full certificate and
uses the same projection. The result lookup follows from the equations
without reading the sample as a premise. When the larger sample succeeds,
`Returned.sampleResult` identifies its final field with specified 31.

The [packet tests][test] keep the E6 reload at 31 and change just the
result to 32, then also the number, then also the argument. These make
exactly 176, 98 and 100 false respectively among 497 well-typed roots.
An unspecified argument and result also fail only 100 because 98 permits
an unspecified argument. Other controls vary all four adjustments, break
a let scope, redirect the named equality to an equal-valued load and
select stale E2 for E6. The stale selection retains all three new truths
but fails RF. The alternate tables test relative independence, without
preserving all printed definitions or proving global minimality.

### Remaining source obligations

Successful projection still checks the aid permutation, NA orders,
field availability and base-integer payload shape. Setting every aid
to zero preserves the 487 trees' truth and prevents projection.
The installed sites and bindings still need an independent map to
the typed Core sites, operand literals, representable range and
initialized slot. Deriving source activity still requires relating the
installed SSA comparison to the source decision. The installed
result alone implies neither a Core procedure return nor termination.
No inactive Core payload is required.
The RF condition gives no value
guarantee for an inactive read. It establishes neither the source C type
of an unspecified writer nor PNVI provenance.

[Checked.installedSources and installedReplay][order-core] specialize
to the checked typed reader for arbitrary store prefixes and either
arm. Here the mask and scalar metadata are fixed by the source. The
guard selects the last prefix store or the initializer, and the reload
selects the enabled arm. An independently proved canonical replay
supplies comparison facts for uniqueness and payloads. With read
bounds the original selectors and clocks satisfy the local script.
With the two runtime converter checks the active selectors and operands
agree with a Core run from the initialized reader entry, for any supplied
labels. Its memory trace is one Store per prefix element followed by
Load, Store, Load. Initialization precedes this run. Replay agreement
does not identify all clocks with canonical ones.

The [packet test][test] joins the typed site receipt to the projection,
compares the guard mask, active payloads, PO, ASW and active location
cells, and checks the pulled-back equations, bounds and converter
recognizers before the separate sample acceptance check. Mixed E4
location cells need not agree. This executable application of the
theorem leaves byte parsing, native generation and general derivation
of source guards and payloads from installed terms open. No solver or
scheduler correctness follows.

[return-cert]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/ReturnCertificate.lean
[return-proof]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Return.lean
[decision-cert]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/DecisionCertificate.lean
[decision-terms]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/DecisionTerms.lean
[decision-proof]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Decision.lean
[operand-cert]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/OperandCertificate.lean
[operand-terms]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/OperandTerms.lean
[operand-proof]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Operands.lean
[extract-defs]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Defs.lean
[extract-thms]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Thms.lean
[extract-resolve]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Resolve.lean
[extract-reduce]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Reduction.lean
[extract-lookup]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Lookup.lean
[extract-cells]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Cells.lean
[extract-projection]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Projection.lean
[extract-terms]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Terms.lean
[extract-scalar]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Scalar.lean
[site-terms]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/SiteTerms.lean
[site-geometry]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Geometry.lean
[site-profile]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/SiteProfile.lean
[site-cert]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/ProfileCertificate.lean
[extract-values]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Values.lean
[value-facts]: ../../../Silmaril/Cerberus/Bmc/BaseWitness/Defs.lean
[extract-cert]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Extract/Certificate.lean
[order-defs]: ../../../Silmaril/Cerberus/Bmc/WitnessSmt/InstalledOrder/Defs.lean
[order-thms]: ../../../Silmaril/Cerberus/Bmc/WitnessSmt/InstalledOrder/Thms.lean
[order-capture]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Thms.lean
[order-project]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Order/Defs.lean
[order-core]: ../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Generic/Smt/InstalledOrder/Thms.lean

[complete]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Thms.lean
[all-roots]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Roots.lean
[all-proof]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Certificate.lean
[all-checks]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Checks.lean
[all-display]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Display.lean
[payload-defs]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Payload.lean
[all-resolve]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Defs.lean
[array-proof]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Arrays.lean
[all-packet]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Complete/Packet.lean
[wf-rf]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L895-L948
[seq-vars]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1873-L1878
[c-types]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L60-L183
[loaded-get]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L832-L879
[loaded-sort]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L1215-L1244
[relations]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Relations/Thms.lean
[relation-defs]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Relations/Defs.lean
[agreement]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Relations/Agreement.lean
[grids]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Relations/Grids.lean
[relation-proof]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Relations/Certificate.lean
[candidates]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2385-L2402
[assembly]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2488-L2499
[queue-defs]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Defs.lean
[queue-packet]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Packet.lean
[queue-proof]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue.lean
[queue-thms]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Queue/Thms.lean
[kinds]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L447-L495
[sc-clock]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2417-L2429
[installed-defs]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Defs.lean
[installed-thms]: ../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed/Thms.lean
[installed-proof]: ../../../Silmaril/Proofs/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Installed.lean
[seven]: cerberus-bmc-reverse-ordinary.md#seven-installed-pnvi-roots
[installed]: ../../../tests/cerberus/fixtures/prefix-model-v1/installed.txt.gz
[generic]: ../../../tests/cerberus/fixtures/prefix-model-v1/generic.txt.gz
[display]: ../../../tests/cerberus/fixtures/prefix-model-v1/interpretation.txt.gz
[addresses]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L828-L834
[ptr-sort]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L566-L616
[addr-sort]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L239-L266
[pin]: https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[packet]: ../../../tests/cerberus/fixtures/prefix-model-v1
[raw]: ../../../tests/cerberus/fixtures/prefix-model-v1/model.sexp
[hash]: ../../../tests/cerberus/fixtures/prefix-model-v1/model.sha256
[inputs]: ../../../tests/cerberus/fixtures/prefix-model-v1/inputs.sha256
[patchhash]: ../../../tests/cerberus/fixtures/prefix-model-v1/model-patch.sha256
[base]: ../../../tests/cerberus/fixtures/prefix-v1
[runner]: ../../../tools/cerberus-bmc/capture-prefix.sh
[overlay]: ../../../tools/cerberus-bmc/prefix-model-v1.patch
[test]: ../../../tests/cerberus/BmcObservedPrefix.lean
[defs]: ../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Observed/Projection/Model/Defs.lean
[thms]: ../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Observed/Projection/Model/Thms.lean
[enum]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1150-L1168
[extract]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2506-L2689
[clk]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L950-L968
[loc]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L855-L946
[rf]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L676-L683
