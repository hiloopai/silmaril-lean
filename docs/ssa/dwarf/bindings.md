# Concrete DWARF bindings and calls

Use [Bindings.Defs](../../../Silmaril/Dwarf/Bindings/Defs.lean) for
execution and [Bindings.Thms](../../../Silmaril/Dwarf/Bindings/Thms.lean)
for the public contracts. Both use `Silmaril.Dwarf.Bindings`.
The [client](../../../Silmaril/Dwarf/Bindings/Examples.lean) checks a
register against an IR assignment, including two locals named `x`, an
inline expansion and a call whose return address is outside its block.

See [nested inline and lexical scopes](#nested-inline-and-lexical-scopes) for compiler-mapped instances.
See [checking a trace](#checking-a-trace) to validate their call sites, lines and storage together.

See [file-scope definitions and declarations](#file-scope-definitions-and-declarations) for globals.

See [call-site pointees](#call-site-pointees) for by-reference arguments.

For decoded units, start with [complete function slices](#complete-function-slices), [local projection](#projecting-a-local-from-a-checked-unit)
and [inheritance](#multi-hop-inheritance). Then choose
[section locations](#from-section-bytes-to-a-machine-check),
[constants](#concrete-constants), [calls and coordinates](#calls-and-coordinates-from-info)
or [call-time evidence](#call-time-targets-and-arguments).

## Checking a snapshot

1. Supply a complete slice of concrete local definitions from the address
   space under test. A `DieId` pairs an object number with a section-relative
   offset in `.debug_info`. In `Entity`, preserve the concrete DIE as well as
   the resolved source identity. Translate IR identities into the same
   vocabulary using an independently established compiler map.
2. `lookup rows pc key` checks `ValidBindings` before searching by concrete
   DIE, source DIE, or exact nonempty name (§2.15). `lookup_iff` characterizes
   success by unique membership in the original slice. `lookup_active`
   proves coverage by **every** enclosing scope. A name query does not
   implement a source language's shadowing or name resolution rules.
3. `validate rows pc key recover truth` runs the debug-side recovery on the
   selected concrete row. Supply the expected observation from IR execution
   in the same thread, dynamic activation and instant. Logical frames run
   from the innermost inline instance out to the physical subprogram.
   The reference must identify the specific instances, data object and
   kind, as well as the complete value. Choose a value type whose equality
   captures the intended observation, e.g. a width-indexed bit vector.
4. `validate_iff` equates success with `Correct`. The theorem cannot
   establish independence of the reference, completeness of the input,
   identity translation or synchronization of snapshots. Checking one
   snapshot gives no guarantee for other PCs or executions.
   For symbolic proofs, `correct_iff_of_lookup` reduces correctness to
   agreement once the lookup and recovery are known. The client proves
   exactly which register invariant suffices for every natural-number input.

For calls, `lookupCall` searches a recorded instruction or return address.
`call_active` proves scope membership for the instruction query. There is
no such requirement on the return address. `validateCall_iff` characterizes
agreement with an independent direct-call event on site identity, caller
frames, callee and tail flag at the **queried** address. It says nothing
about an unqueried address, omitted calls, or completeness flags.

### Source attribution

Use `Coordinates.resolve` for the attributes of a declaration or a
concrete call (including an inline expansion). Resolve the file number
in the unit **supplying** the attributes. Return an error if the file
cannot be identified. Compare with an independent source map using
`compareWith`. `Coordinates.compare_iff` requires agreement on identity,
declaration versus call, file and positive line number. With
`withColumn := true` it also requires a positive matching column.
Line-only comparisons require `none` for the reference column.

`FilePolicy.section214` follows §2.14 of both versions. File number
zero is unspecified. DWARF 5 §6.2.4 also gives the primary source
file number zero in the line table. Select `.dwarf5Primary` explicitly
for producers using this convention in DIEs, e.g. Clang 19. Missing
file attributes still fail. See [issue 210713.1](https://dwarfstd.org/issues/210713.1.html)
for the discrepancy. This option does not change the line machine.

### Failure and partial information

Results are `Except Problem`. Pass normalization failures through the
`rows` argument. A missing optional attribute means known absence.
Never drop an undecoded candidate, substitute an empty range list for
unreadable ranges, or send a partial observation as `.ok`.

| Problem | Meaning |
| --- | --- |
| `invalid` | A structural check failed, or the caller detected malformed input. |
| `unsupported` | A feature is outside the selected profile. |
| `absent` | No row in the supplied slice matches. |
| `ambiguous` | More than one matching row or unresolved alternatives. |
| `unavailable` | Required evidence is missing. |
| `incomplete` | Only part of a value or description is known. |
| `conflict` | Competing concrete storage or target attributes, or incompatible representations. |
| `mismatch` | Two complete observations disagree. |

For a valid slice, `lookup_ambiguous` and `lookupCall_ambiguous` prove
that ambiguity is equivalent to two distinct matching rows.

The first failure wins. `compare_iff` rules out accepting even identical
errors as evidence. A successfully recovered zero is an ordinary value.

## Version and feature boundary

Sources are [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf), its
[pinned errata](errata.md), and
[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf). This is a semantic profile
over resolved input. Structural checks on these records do not certify
the encoding or applicability of attributes in an object file.

| DWARF 5 | DWARF 4 | Checked profile |
| --- | --- | --- |
| §§2.14–15, 3.3.8, 3.4.1 | §§2.14–15, 3.3.8 | Declaration and call coordinates with explicit precision, file policy and unit-local resolution. Empty names do not identify an entity. |
| §2.17.2–3 | §2.17.2–3 | Half-open absolute PC intervals. Reversed or overlapping ranges fail. Equal endpoints are empty, including zero (erratum [211022.1](https://dwarfstd.org/issues/211022.1.html)). No ordering assumption. |
| §§3.3, 3.3.8, 3.5 | §§3.3, 3.3.8, 3.4 | One physical subprogram with nested concrete lexical blocks and inline instances. Lexical blocks constrain coverage without adding a logical frame. |
| §3.9 | §4.1 item 11 | Whole scope, constant byte offset within the first bounded entry, or explicit reduced ranges. Preserve producer order after removing list control entries. See the §3.9 corrections for the first entry and the range-list class. |
| §3.4.1 and Table 7.5 | — | Optional call and return PCs, tail flag and reference-class call origin. Missing return PC is permitted, including for tail recursion or optimized-out calls per the §3.4 erratum. Missing PC never implies an address or a call kind. An indirect origin points to a pointer object and cannot confirm a direct target. |
| §4.1 | §4.1 | Concrete local variables, formal parameters and named constants, with optional resolved name. Scope membership alone gives no storage, lifetime or value guarantee. |

Each nonempty child interval must fit inside one ancestor interval at
each level. Split intervals crossing adjacent entries before applying this
sufficient check. Constant offsets beyond the first interval are outside
the profile. Ancestry cannot repeat a DIE. Each slice rejects duplicate
row identities, row/ancestor collisions and conflicting descriptions of
a shared scope. Consistency checks are pairwise and intended for small
slices. Binding and call slices are checked independently.

For the core API, the caller resolves version, tags, forms, references, inherited attributes,
address sizes, base selections, relocations and ranges. The core has
no section reader or object-format dependency. It does not cover global
lookup, imports, common blocks, namelists, call
arguments, target expressions, GNU DWARF 4 call-site extensions or split
units. The client uses synthetic resolved entries. No compiler producer
or end-to-end decoding claim follows from these checks.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Examples
```

## Machine locations

Import [Local.Defs](../../../Silmaril/Dwarf/Bindings/Local/Defs.lean) or
[Local.Thms](../../../Silmaril/Dwarf/Bindings/Local/Thms.lean). The optional
integration uses the [Location](location.md) evaluator and target profile.
The core Bindings API stays independent of the evaluator.

Supply `validateLocal` with a slice, query, storage map by concrete DIE,
machine snapshot, optional independent frame base and an observation of
type `Observation Location.Expected`. The snapshot supplies the PC.
The reference supplies the identity, logical frames, width, expected bits
and optional layout. `validateLocal_iff` requires uniqueness of the
binding, active ancestry and at least one applicable description.
**Every** simultaneous copy must agree. `locationScope_iff` proves
that converting the reduced scope preserves coverage.

Multiple local identities can be ambiguous. Overlapping copies of a
single local are legal (DWARF 4/5 §2.6). A machine fault retains its
specific cause. A gap gives `unavailable`, an absent piece gives
`incomplete`, and a comparison of complete but unequal values or
layouts gives `mismatch`. A supplied frame base must be justified
independently. Use Location's frame-plan checks to validate its derivation.

Run the [integration client](../../../Silmaril/Dwarf/Bindings/Local/Examples.lean).

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Local.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Local.Examples
```

## Projecting a local from a checked unit

Use [Projection.Defs](../../../Silmaril/Dwarf/Bindings/Projection/Defs.lean)
and [Projection.Thms](../../../Silmaril/Dwarf/Bindings/Projection/Thms.lean)
to connect the [Info catalog](info.md) to the machine check.

1. Decode the section with `Info.decode`. Collect the checked units in
   an `Info.Catalog`. Use `cat.checkLinks` separately if every reference
   in the catalog must be checked.
2. Select one concrete local by object number and section offset. Call
   `projectLocal cat profile tables id`. It checks the structure of
   every catalog unit, locates exactly one DIE, walks parent links and
   reconstructs a `Binding`. For a name query, project **all** candidate
   DIEs, preserving any error, then pass the slice to `lookup`.
3. For an identity query, `validateDie` also checks machine address
   width and calls `validateLocal`. Supply an interpreter for the
   concrete `DW_AT_location` or `DW_AT_const_value` attribute. The
   interpreter receives the unit and DIE as well as the actual form
   and value. If both are missing, the result is `unavailable`.
   If both are present, it is `conflict`.
   Never infer a location from the expected source value.

`projectLocal_sound` gives unit well-formedness and
`Projection.Describes`. Its `OwnedBy` derivation follows the concrete
ancestry to the physical subprogram without referring to a recursion
budget. `Projection.parent_sound` and `Projection.origin_sound`
connect individual steps to Info's unique lookup and reference relations.
`Projection.target_identity` pins the object and offset.
`Projection.defining_sound` excludes nonzero declaration flags.
`Projection.code_sound` requires valid intervals within the unit's
address space. An exclusive high endpoint can equal the address limit.
`concreteStorage_sound` identifies the exact attribute passed to the
interpreter. `validateDie_sound` combines projection with independent
machine agreement. These are soundness results. Decoder completeness
and correctness of supplemental lookups remain separate obligations.

### Projection profile

* DWARF 4/5 §§2.13, 3.3.8 and 4.1. Require a local definition with a
  concrete parent. Follow a linear chain of origin or specification
  links. Reject cycles, competing edges and mismatched tags.
  There is no check that the abstract parameter belongs to the claimed
  abstract subprogram. Check both source identities against the IR map. An inline
  instance links to a subprogram. Concrete names take precedence over
  source names. This profile excludes inherited reduced scopes, implicit
  children, general attribute inheritance and declaration-only locals.
* §2.17.2. Direct addresses and positive or zero constant high-PC
  displacements use unbounded arithmetic with an address-width check.
  Disjoint absolute lists, indirect addresses and non-inline strings
  require explicit `LocalTables` services. Defaults reject these inputs.
  Inline names must be valid UTF-8. Parent scopes need explicit code
  coverage. No heuristic borrows a parent's coverage for an unknown child.
* The integration consumes `.debug_info` DIEs. It does not discover
  candidates, process split/type-section identities, prove tag-specific
  applicability, validate unrelated references, recover omitted optimized
  entities or check that the expected width matches the DWARF type.
  It inherits the Info, Bindings and Location profile limits.

The [client](../../../Silmaril/Dwarf/Bindings/Projection/Examples.lean)
starts from synthetic section bytes. It uses the Info unit decoder
and the Location expression reader for the register description.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Projection.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Projection.Examples
```

### Multi-hop inheritance

The [inheritance API](../../../Silmaril/Dwarf/Bindings/Inheritance/Thms.lean)
is also exported by Projection. `Projection.chain cat t` returns targets
from the nearest reference to the last declaration, excluding `t`.
`chain_sound` gives a `Follows` derivation through unique Info resolutions
and distinct object/offset identities for the entire path, including
`t`. An inline root requires an abstract origin. A repeated identity
gives `invalid`, competing origin/specification edges or duplicate
destinations give `ambiguous`, and an exhausted traversal gives
`incomplete`. A name on the first DIE cannot mask a bad later edge.

The terminal DIE supplies the source identity in the local and its
logical frames. `provider_iff` identifies the first DIE carrying a
name, type reference or declaration coordinate component. Resolve the
attribute in **that** unit. Local projection uses this rule for names,
including an explicit empty name. Code ranges, sibling and parent links,
storage, start scope and declaration flags are concrete. The strict
single-hop `source` query remains available. Nothing here proves the
compiler's identity map or adds implicit children.

## Calls and coordinates from Info

For DWARF 5 §3.4.1, supply every candidate concrete site by ID to
`projectCalls cat profile tables ids`. `projectCalls_sound` shows the
output preserves the entire ID list in order, each site has a concrete
ancestry, and all rows pass `ValidCalls`. A bad candidate or duplicate
identity fails the slice. Pass the result to `validateCall` with a
recorded instruction or return address and an independent event.
`validate_projected_call` gives a unique projected site, direct origin
and agreement with the event. It requires no completeness flag and
cannot establish that the candidate list exhausts the program.

`Projection.direct_origin` gives the actual reference, a unique catalog
resolution and a subprogram tag. This uses the correction to Table 7.5
([171103.1](https://dwarfstd.org/issues/171103.1.html)). Variables,
parameters and members denote indirect targets. A missing origin
reference can coexist with a target expression. Competing target
attributes conflict. Use [Transfer](#call-time-targets-and-arguments)
to evaluate the target at the instruction. `Projection.callAddress_sound`
requires a present attribute and representable address. Either PC may be
missing. This profile does not project DWARF 4 GNU call-site extensions,
check argument passing or infer a dynamic callee from a declaration.

Use `validatePoint` on a declaration or a concrete call anchor.
Choose the DIE actually supplying the coordinate tuple. The file resolver
receives that DIE's unit ID. `validatePoint_sound` identifies the
selected DIE, unit, projected coordinates and independent point at the
requested precision. The primary-file interpretation is reserved for
version 5. Projection does not merge attributes across an origin chain.
The integration client tests an instruction-only tail call, a return-only
call, wrong and unresolved callees, and file index zero without a column.

## From section bytes to a machine check

Import [Sections.Defs](../../../Silmaril/Dwarf/Bindings/Sections/Defs.lean)
for execution or [Sections.Thms](../../../Silmaril/Dwarf/Bindings/Sections/Thms.lean)
for proofs. Given checked units in `cat` and an object-indexed function
`sections : Nat → Info.Sections`, the little-endian path is

```lean
let src := SectionInputs.ofSections cat sections
validateDie cat profile src.tables src.storage id machine frameBase truth
```

The same `src.tables` works with `projectLocal` and `projectCalls`.
The default cursor starts at section offset zero. For multiple address
or list contributions, supply a `cursor` function that selects the
right header for each unit and keeps section-relative offsets. Supply
a CU-relative `typeAt` resolver when typed expressions need one.
A missing CU low PC leaves the initial list base unknown. Indexed
lists require the corresponding CU base attribute. No missing input
is replaced by zero.

* DWARF 4 §§2.5–6, 2.17, 7.5, 7.7 and DWARF 5 §§2.5–6, 2.17, 7.5,
  7.7, 7.25–29. The adapter dispatches to Info for indirect/indexed
  strings and to Location for expressions, addresses and lists.
  It accepts direct section offsets in both versions and standard
  indexed forms in version 5. The full reader profiles and errata
  are in the [Info](info.md) and [Location](location.md) guides.
* `SectionInputs.checked_location` connects successful validation to an
  actual location attribute, resolved claim in the CU context, active
  ancestry, independent identity and value, and every simultaneous
  copy. `claim_sound` distinguishes literal expression bytes from a
  list reference and its selected cursor. `name_sound` connects
  out-of-line names to Info's string relation. `ranges_sound` preserves
  every decoded interval in order. Use `Location.sameScope b.locationScope actual`
  and `SectionInputs.sameScope_iff` to compare a binding's reduced scope
  with independent compiler intervals at every PC, even if subdivided
  differently.
* The section adapter rejects constant-value storage. See [concrete constants](#concrete-constants), or use a custom
  interpreter with `validateDie` for a separately justified constant
  representation. Error categories are shared with Bindings. For
  detailed byte-level diagnostics run the individual readers directly.
  Object and contribution selection, relocation, type resolution,
  decoder completeness and reference independence remain external.

The projection client checks a register expression by kernel reduction.
The [executable list client](../../../examples/dwarf/Bindings.lean)
exercises legacy and indexed range/location lists, a recovered zero,
a gap, the exclusive endpoint, a missing register and an unsupported
opcode. The executions supply regression evidence. No execution result
is used as a proof.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Projection.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Projection.Examples
lake env lean -DautoImplicit=false -DwarningAsError=true --run examples/dwarf/Bindings.lean
```

## Concrete constants

Use [Constants.Defs](../../../Silmaril/Dwarf/Bindings/Constants/Defs.lean)
or [Constants.Thms](../../../Silmaril/Dwarf/Bindings/Constants/Thms.lean)
for DWARF 4/5 §§4.1 and 7.5. The little-endian profile requires a
concrete `DW_AT_const_value` without `DW_AT_location`. Supply
`validateConstant cat profile tables id pc spec machine truth` with
the PC and complete observation from the same IR event and the object
width and interpretation from an independent type or ABI map.

* Fixed data1/2/4/8 and v5 data16 use the supplied signed, unsigned
  or raw mode. Signed mode interprets the form's high bit as the sign
  bit. Raw mode requires equal widths. Sdata, udata and v5
  implicit_const carry mathematical integers, accepted only in numeric
  modes. Numeric fit is checked before conversion to two's complement.
* Block, block1/2/4 preserve every byte. Short blocks are incomplete.
  Excess bytes, out-of-range numbers and incompatible widths conflict.
  Strings, zero-width objects and objects exceeding Location's bit
  limit are unsupported. The profile does not infer types, check
  endianity overrides or support alternate byte orders.
* `Constant.encode_sound` proves width and byte or numeric preservation.
  `validateConstant_sound` ties that representation to the actual
  attribute, absence of physical storage, matching PC, active ancestry,
  full expected width, identity and value. An optional expected layout
  must describe an implicit value. A known constant needs no machine
  memory or register reads.

The [client](../../../Silmaril/Dwarf/Bindings/Constants/Examples.lean)
checks a signed parameter from DWARF 4 section bytes and the form
boundaries by kernel reduction.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Constants.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Constants.Examples
```

## Call-time targets and arguments

Use [Transfer.Defs](../../../Silmaril/Dwarf/Bindings/Transfer/Defs.lean)
and [Transfer.Thms](../../../Silmaril/Dwarf/Bindings/Transfer/Thms.lean)
for DWARF 5 §§2.5–6, 3.4.1–2 and 7.5. In namespace
`Silmaril.Dwarf.Bindings`, call

```lean
Transfer.validate snapshot profile candidateIds key truth
```

* Supply a machine snapshot **immediately before** the transfer.
  Justify its entry registers, memory, CFA and optional frame base
  independently. Supply every candidate site for the address query.
  Obtain `truth : Result Transfer.Event` from a separate execution or
  compiler model. Unknown evidence is an error.
* Search by instruction or return address. All recorded PCs must
  agree. The event PC must equal the machine PC and belong to every
  enclosing scope, even for a return-only site. A missing return PC
  in the DIE imposes no condition on the event's return address.
  The event also identifies the site, caller frames and tail flag.
* Direct transfers require the subprogram identity. An indirect
  transfer requires an independently observed destination address and
  agreement on the optional pointer-object identity.
  `DW_AT_call_target` and `DW_AT_call_target_clobbered` are exclusive.
  Neither may accompany a direct origin in this profile. A pointer
  reference alone supplies no address.
* Supply one `Transfer.Argument` for each immediate child in producer
  order. The tag must be `DW_TAG_call_site_parameter`. Check agreement
  on the concrete DIE and optional `DW_AT_call_parameter` reference.
  Supply complete bits and a physical register or memory layout from
  the calling convention. Check every active `DW_AT_location` copy.
  When present, `DW_AT_call_value` must also equal the independent
  unsigned bit pattern exactly. There is no implicit truncation.
* Values and targets use Location's generic expression term. There is
  no implicit final dereference. Empty descriptions are incomplete.
  Other description kinds are unsupported by default. Set
  `Snapshot.registerTargets := true` to interpret a bare register
  location as the current register contents for **targets only**.
  This opt-in convention is useful for Clang 19. It does not assert
  that a register location is a standard scalar expression.

`Transfer.validate_sound` gives `Transfer.Correct`, including unique
selection in the supplied slice, active ancestry, agreement with
every recorded address and the event, and the actual target and
argument descriptions. `argument_ids` proves that the ordered
comparison cannot skip or invent a child. `formal_sound` and
`Projection.indirect_origin` give the reference, resolved DIE and
allowed tag. A reference does not establish that a formal belongs
to the dynamic callee or that a pointer object's stored value equals
the target. Those associations require independent evidence.

This checks one transfer. It gives no instruction attribution for
a return-only record beyond the supplied event and scope check,
no guarantee about values after a call or across unwinding, and
no proof of producer completeness or preservation across clobbers.
Parameter types, names, pointee descriptions (`DW_AT_call_data_*`),
implicit arguments and GNU DWARF 4 call-site extensions are outside
the profile. Pointee descriptions and unrecognized children are
rejected. A missing layout, argument or required return observation
is incomplete. Contradictory target attributes conflict. Missing
registers and memory retain their specific machine faults.

The [client](../../../Silmaril/Dwarf/Bindings/Transfer/Examples.lean)
starts from v5 section bytes and includes a clobbered target, a
pointer reference, a physical argument and a formal reference.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Transfer.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Transfer.Examples
```

## Complete function slices

Use [Graph.Thms](../../../Silmaril/Dwarf/Bindings/Graph/Thms.lean)
and [Slice.Thms](../../../Silmaril/Dwarf/Bindings/Slice/Thms.lean).
Both are available through Sections.Thms. For DWARF 4/5 §§2.3,
2.13, 3.3, 4.1 and 7.5, and DWARF 5 §3.4, this profile covers
**explicit DIEs inside one physical subprogram**.

```lean
let pin ← Projection.target cat physicalId
let rows ← Slice.collect cat profile inputs.tables pin
lookup (.ok rows.locals) pc (.source sourceId)
```

Keep the original `pin` to detect changes to the unit or root. The
catalog, including supplemental objects, and table services must be
fixed separately. The pin compares structural contents. It is neither
a digest of the executable nor a certificate of correct decoding.

1. `Graph.subtree` checks each unit, requires a unique root and an
   isolated compilation unit in `.debug_info`, then scans physical
   parent edges and checks closure. `subtree_exact` proves membership
   equivalent to inductive reachability (`Below`) in the original
   unit. The root is included. Origin and specification references
   never add children. A changed pin conflicts. Overlaps and duplicate
   unit matches are ambiguous.
2. `Slice.collect_complete` proves that for each role, `rows.ids`
   has strictly increasing offsets and contains exactly the
   `Graph.Candidate` identities. Variable, formal parameter and
   constant tags are split by their **own** declaration flag.
   Declarations are inventoried separately, even if they carry a
   scope-specific location. No storage, PC or name test can remove a
   definition. Standard call sites are projected independently.
3. Every projected row must end at the pinned physical frame.
   For inherited data each linked object must be an immediate
   child of the innermost frame's distinct source subprogram.
   An abstract lexical parent is unsupported. A different source
   function conflicts. This sufficient check can reject legal
   inheritance patterns. It cannot tell apart mislabeled parameters
   of one abstract function without independent identity evidence.
4. `Slice.findLocal` searches definitions only.
   `findLocal_ambiguous` characterizes ambiguous queries after
   collection. Pass the complete locals to `validateLocal` or
   `rows.ids .call` to `Transfer.validate` using the same catalog.
   Both still require independent machine and IR evidence.

A bad projected row fails the entire slice. Subprograms require
concrete code. No automatic declaration-to-definition join,
source-language visibility, implicit inline child, nested function
lookup or producer completeness follows. The graph scan, identity
resolution and pairwise checks favor small units over speed.

The [client](../../../Silmaril/Dwarf/Bindings/Slice/Examples.lean)
derives a membership consequence symbolically. Executable guards
test wrong origins, ambiguous source IDs, changed pins and exact
DIE inventories. No guard result is used as a proof.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Slice.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Slice.Examples
```

## File-scope definitions and declarations

[Globals.Defs](../../../Silmaril/Dwarf/Bindings/Globals/Defs.lean)
and [Globals.Thms](../../../Silmaril/Dwarf/Bindings/Globals/Thms.lean)
cover direct compilation-unit children in DWARF 4/5 §§2.13, 4.1
and 7.5. Use the CU root as the pin, retaining its entire unit.
File-static and externally visible variables are both candidates.

```lean
let rows := Globals.collect cat profile inputs.tables root
Globals.find rows false (.source declarationId)
```

Use `true` to search non-defining declarations. Use `false` to
search definitions. A definition may identify a terminal declaration
through specification links. All linked entries must be declarations
of the same tag at file scope. Matching names alone cannot establish
that connection. `collect_complete` proves that the list contains
exactly the variable and constant children of the CU root in strictly
increasing offset order. `find_sound` gives the requested role and
unique match. `find_ambiguous` characterizes ties.

For a definition, use `Globals.validate cat profile inputs root key mode machine truth`.
Supply a `Globals.Event` with the independent PC, concrete and source
identities, kind, value and **required** layout. Use the relocated
symbol or compiler allocation map for the expected memory address.
For a constant use the implicit-value layout and an independently
chosen numeric or raw mode. The section adapter or constant
interpreter reads only the concrete storage claim. `validate_sound`
gives `Globals.Correct`, including the complete slice, a definition,
matching PC and value, and agreement of all live copies and layouts.
Equal contents at a different address fail the layout check.

The address domain bounds the PC. It carries no lifetime or
visibility claim. This profile excludes namespace/class members,
function statics, abstract origins, reduced scopes, segments,
automatic linkage resolution and scoped declaration overrides.
Never treat a scoped declaration with its own location as equivalent
to the file-scope definition. Reference resolution can cross units.
Search completeness covers only direct children of the selected CU.

The [client](../../../Silmaril/Dwarf/Bindings/Globals/Examples.lean)
tests name collisions, a specification, conflicting links, wrong
addresses, PCs and values. It proves that successful storage
validation identifies a definition.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Globals.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Globals.Examples
```

## Call-site pointees

[CallData.Defs](../../../Silmaril/Dwarf/Bindings/CallData/Defs.lean)
and [CallData.Thms](../../../Silmaril/Dwarf/Bindings/CallData/Thms.lean)
extend the strict Transfer profile for DWARF 5 §3.4.2. Both paths
use the same site, address, target and physical argument checks.
The new checker obtains its candidates from the pinned physical
function and accepts independent evidence for each concrete parameter.

```lean
CallData.validate snapshot profile functionPin key truth facts
```

`truth` is the same independent `Transfer.Event`. For each argument
DIE, `facts` returns a `Result (Option CallData.Pointee)`. Supply
the address, byte count and unsigned bit pattern from the IR and
allocation model at the instant of transfer. The ABI profile requires
a plain full-width pointer and a contiguous pointee between one byte
and the machine word size. The pointer itself must pass the physical
layout and value check.

* Compare `DW_AT_call_data_location` with the reference address and
  `DW_AT_call_data_value` with the reference contents. Each present
  attribute is checked. If location is omitted, the passed pointer
  supplies the address. In either case, read exactly the requested
  bytes from the independent machine snapshot and compare their
  little-endian value. Do not insert an extra load into either
  expression.
* When both attributes are absent, `.ok none` makes no pointee
  claim. A requested comparison gives `unavailable`. When either
  attribute is present, missing evidence gives `incomplete`.
  Unknown inputs and machine faults propagate. A wrong pointer
  width conflicts. A wrong address or value gives `mismatch`.
* `validate_sound` yields `CallData.Correct`, with the complete
  candidate slice, unique call, transfer facts and a data obligation
  for every ordered child/argument pair. `Transfer.ArgumentsTrue`
  requires equal lengths, so pairing cannot silently truncate either
  list. Unqueried entries in the evidence map have no effect.

The strict `Transfer.validate` still rejects data attributes.
The opt-in profile supports generic expressions lowered by Location
to an address term. Explicit object-address operators, composite
data, register pointees, adjusted or tagged pointers and GNU v4
call sites are outside the profile. No claims about clobbers, safe
post-call evaluation, validity of a C++ reference or lifetime follow.

The [client](../../../Silmaril/Dwarf/Bindings/CallData/Examples.lean)
checks explicit address and value claims, missing bytes and missing
evidence. It proves that absence of evidence cannot validate a data
value attribute.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.CallData.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.CallData.Examples
```

## Nested inline and lexical scopes

Import [Inline.Defs](../../../Silmaril/Dwarf/Bindings/Inline/Defs.lean)
or [Inline.Thms](../../../Silmaril/Dwarf/Bindings/Inline/Thms.lean).
This opt-in profile covers DWARF 4/5 §§2.13, 2.17, 3.3.8 and 4.1,
plus DWARF 4 §3.4 and DWARF 5 §3.5. The stricter Slice API still
requires direct source-subprogram ownership of each linked object.

```lean
let rows := Inline.collect cat profile inputs.tables functionPin evidence
lookup rows pc (.source objectId)
```

Supply independent `Inline.Evidence` for the physical function and
every concrete scope on a candidate's path. Key it by the **concrete**
DIE. Each level identifies the physical CU, immediate concrete parent
within the function, source CU, source DIE and independent instruction
intervals. CU identities include object, section space and contribution
start. A source DIE offset alone cannot identify its unit. Establish
this map from compiler information independently of the origin attributes
and code ranges under test. Return an error for missing or ambiguous maps.

* Inline boundaries require an actual origin chain to a subprogram.
  They introduce a logical frame and a new source scope. Lexical blocks
  add no frame. Their mapped source block must be an immediate child
  of the enclosing source scope in the same unit. Each inherited data
  object must belong directly to the innermost mapped source scope.
  Concrete-only objects need no invented abstract counterpart.
* Some producers omit a concrete block's origin. Set `externalBlock`
  for **that block only** when an independent compiler map identifies
  the different source block. The checker verifies its tag and parent.
  Without that opt-in the mapping is incomplete. A recorded edge cannot
  be overridden. Never infer a missing edge from a range or name.
* `align_sound` constructs an inductive `Inline.Path`.
  `active_iff` proves that at **every PC** activity at all concrete
  levels equals coverage in the independent map. Location's endpoint
  comparison permits different subdivisions of the same address set.
  `collect_complete` retains every explicit descendant definition,
  including those with no recoverable value. Multiple live instances
  of one source remain ambiguous. Use the instance ID when independently
  known. No row is selected by the expected value.

Code coverage is checked for the root and ancestors of explicit data
definitions. This does not enumerate childless inline scopes, recreate
omitted children, or establish a live value. Unsupported projections
fail the slice. Divergent source parent chains can be legal DWARF
outside this profile. Check call coordinates and storage separately.

The [client](../../../Silmaril/Dwarf/Bindings/Inline/Examples.lean)
tests two nested frames, lexical mapping, wrong CUs, ambiguous
source queries, changed ranges and the exclusive endpoint.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Inline.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Inline.Examples
```

## Checking a trace

Use [Trace.Defs](../../../Silmaril/Dwarf/Bindings/Trace/Defs.lean)
to run the checker and [Trace.Thms](../../../Silmaril/Dwarf/Bindings/Trace/Thms.lean)
for the contracts. This combines the inline profile above with
DWARF 4/5 §§2.14, 3.3.8 and 6.2, and the supported
[location descriptions](location.md) and [location lists](location-lists.md).

```lean
Trace.validate input (.source objectId) samples
```

1. Construct `Trace.Input` from the pinned function, catalog, scope
   evidence and section providers. Independently identify the physical
   CU, its line contribution offset and the relocated bytes belonging
   to that object. The checker compares the CU and `DW_AT_stmt_list`
   (section offset) and decodes at that offset. Address size and
   DWARF version must match. The profile requires a maximum of one
   operation per instruction.
2. For each `Trace.Sample`, supply an independent PC, synchronized
   machine state, optional frame base and source file and line. Supply
   one call point per concrete inline DIE, innermost first. These are
   inline call coordinates, distinct from DWARF 5 §3.4 call-site
   entries. Each point can additionally require a column. File numbers
   use the physical CU's table and the [explicit file policy](#source-attribution).
3. Supply the concrete and source identities of each frame and the
   object, its kind, width, value and **physical layout**. The checker
   reselects the binding at each PC. A source key can follow different
   concrete instances. A concrete key stays with one instance.
   At least one storage description must apply. Every applicable
   description must agree with the supplied value and layout, so even
   equal values in different registers cannot mask a wrong assignment.
   Simultaneous copies in distinct layouts cannot pass this profile.

`validate_sound` proves `Trace.Correct` for a nonempty list. The
contract includes the complete inline slice, a [Line](line.md)
encoding at the specified offset and `Trace.At` for each sample.
The current line needs a unique covering interval between consecutive
matrix rows, an exact file key and a nonzero line. It excludes column,
discriminator and statement flags. File keys retain path components.
Resolving paths against the linked image remains external under
[erratum 210628.1](https://dwarfstd.org/issues/210628.1.html).

Setup errors precede sample checks. For a sample error, `first_failure`
proves the zero-based index, PC, reason and correctness of all
preceding samples. A missing layout or call point is incomplete.
Multiple candidates or covering line sequences are ambiguous. A
location gap is unavailable. Unsupported descriptions, conflicts,
mismatches and machine faults do not count as observations.

The caller must establish the identity map, CU and section provenance,
source expectations, frame base, layout, value and activation independently.
The theorem checks agreement with these inputs. It proves neither
execution order nor storage truth between samples.

### Running the inline tests

The [Lean client](../../../Silmaril/Dwarf/Bindings/Trace/Examples.lean)
moves one parameter across registers with equal contents, then reaches
a gap. The [compiler test](../../../tests/dwarf/Bindings/nested.py)
builds a [nested function](../../../tests/dwarf/Bindings/nested.c)
and a [separate driver](../../../tests/dwarf/Bindings/main.c) in a
temporary directory. Run on x86-64 Linux with `gcc-14` (14.2), `clang-19` (19.1),
Python 3.13, pyelftools and GDB with permission to single-step a child.

```sh
lake build --wfail +Silmaril.Dwarf.Bindings.Trace.Examples
lake env leanchecker --fresh Silmaril.Dwarf.Bindings.Trace.Examples
lake env python3 tests/dwarf/Bindings/nested.py
```

The fixture pins one CU and the DIE offsets for each compiler and
version. These manually supplied identities are assumptions specific
to these builds. Expected instruction ranges come from the fixed code
shape relative to the ELF symbol. The driver supplies 7 and 11. GDB
reads only the PC and raw argument registers at two consecutive NOPs.
The two invocations of `mid` each inline `leaf`. They share a source
local but have different callers and registers. A stale instance or
caller fails. Querying the shared name is ambiguous with the physical
caller's local. For the eliminated `unused` result, GCC retains an
explicit object without storage (`unavailable`). Clang omits the
concrete object (`absent`). Neither observation alone proves why a
producer omitted information.

Clang needs the per-block external mapping, [GNU flags](info.md) in v4
and the primary-file-zero convention in v5. The script rejects changed
instruction bytes and does no DWARF search for replacement identities.
The compiler runs and executable guards are regression tests. The
theorems above are checked separately by kernel replay.
