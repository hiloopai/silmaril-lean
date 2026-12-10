# Linking canonical Lir bag contracts on x86-64

`Silmaril.Machine.Link.SysVBag.compose_vs_link` gives the same public semantic
guarantee for two deployments of one canonical Lir method. The first validates
an artifact built from the composed Lir bag. The second links separately
validated units and discharges their imports. The deployments may place the
same public symbol at different addresses. A call admitted at either entry has
a finite first return, satisfies the System V return convention, and produces
an observation allowed by the canonical guarantee. When that guarantee is
single-valued for the logical request, `Spec.observations_agree` gives equality
of the sets of observed returns. The logical request can include the initial
abstract state. [Public theorems](../../../Silmaril/Machine/Link/SysVBag/Thms.lean)

## Proof handoff from a higher-level bag

The proof ladder starts from a client contract and an abstract bag that meets
it. Concrete high-level bags refine the abstract behavior. An optional typed
driver IR can give the caller's control and action imports their own model.
Its import environment supplies the replies, ordered effects, and world
updates that each continuation assumes. Use `Refines.trans` to chain behavioral
refinements and `Contract.Correct.of_refines` to transfer the client contract.
The machine layer consumes the resulting low-level method proof for the
installed Lir bag. [Driver refinement](../../../Silmaril/Machine/DriverBag/Thms.lean) ·
[Typed driver and action imports](../databases/sqlite-lemon-driver-bags.md)

`Canonical.Contract.of_refinement` requires coverage in the admission
direction. For **every** memory admitted by `Canonical.pre req mem`, supply a
related upstream input satisfying its logical precondition. The upstream
validation then supplies `Lir.Bag.MethodContract` for the exact installed
function, watch table, and encoded arguments. Its postcondition may be
relational. For each actual Lir receipt sequence, result and final memory,
show that the upstream postcondition entails the guarantee for
`Canonical.observe`. The driver instance uses `LirValidation.sound` once
the represented state meets `spec.requires`. The checked handoff applies
`Compiles.sound` to the resulting `Canonical.Contract`. [Machine theorem](../../../Silmaril/Machine/Link/SysVBag/Thms.lean) ·
[Checked driver handoff](../../../Silmaril/Machine/Link/SysVBag/Handoff/Checks.lean)

The proof dependencies run from the contract towards assembly. Return
refinement matches lower returns to higher returns, in the opposite direction.
Progress carries a higher admitted total call to a represented lower entry
using each layer's separate progress proof. A compiler lowers concrete syntax
from a higher IR to Lir and assembly. A validator checks a selected pair of
artifacts against the corresponding semantic relation. Either path can
supply the same refinement evidence.

Logical import semantics justify the permitted replies and effects. The Lir
installation separately binds watched calls to actual provider functions and
preserves ordered receipts. At SysV, `Compiles.entry` relates the machine
arguments and memory to the admitted Lir input, `ExportAt` binds the placed
entry, and `Spec.Sub` checks that a concrete provider satisfies the required
call contract. The ABI, loading, frame, and provider discharge proofs belong to
the machine deployment. [SysV interface](../../../Silmaril/Machine/Link/SysVBag/Defs.lean)

## Bind the two deployments

- `FunctionBag.LinkWitness` supplies the structural cut and its discharged
  ports. `Lir.Bag.ofInventory_flatten` preserves numbered Lir bodies, and
  `Lir.Bag.Run.internalize` replays a concrete routed Lir run in a larger bag
  in the same installation. Include every function of each hidden provider.
  The replay keeps values, memory, and the order of surviving receipts. The
  Lir rule covers the provider paths expressible by the existing `Lir.Bag.Run`.
  [Structural cut](../../../Silmaril/Semantics/FunctionBag/Defs.lean) · [Lir theorems](../../../Silmaril/Machine/CBackend/Lir/Bag/Translation/Thms.lean)
- `Total.Linked` keeps the ABI-checked link, layout, absolute symbols, and
  relocated image. `ExportAt` identifies the public symbol with its resolved
  address, ABI tag, and executable bytes owned by its unit. Use
  `abiLink_of_relocation` with the exact prepared object list and the
  `Relocation.link` equation from `Validate.Validated` or `ValidatedProfile`.
  The validator's section-in-executable evidence and the actual entry state's
  `Loaded` proof supply different parts of artifact and runtime binding.
  [Unit and placement theorems](../../../Silmaril/Machine/Link/Unit/Thms.lean) · [Artifact validator](../../../Silmaril/Machine/Link/Validate/Defs.lean)
- `Internalizes.imports` converts a matching structural cut to
  `Total.Linked.Imports`. Its premises tie the caller and target owner to unit
  slots, the port symbols to ELF names, and the required spec to the provider
  spec at the resolved address. Any remaining absolute import needs named ABI
  evidence and an independent total contract via `Total.Linked.Externals`.
  [Binding definitions](../../../Silmaril/Machine/Link/SysVBag/Defs.lean) · [Total link interface](../../../Silmaril/Machine/Link/Total/Defs.lean)

## Prove the body obligations

The composed Lir bag supplies `Canonical.Contract` at its installed entry.
Each build supplies its `View` and `Compiles` validation. This relates admitted
arguments and memory to Lir, establishes concrete target progress from a
canonical run, and relates every admitted target return to an actual canonical
return. The view projects the result, ordered events, and data observations
chosen by the application. The existing Lemon `Validation.sound` and this
validation share `Lir.Bag.MethodContract.transfer`. Existing Lemon callers can use their original import paths and entry contracts. [Transfer interface](../../../Silmaril/Machine/CBackend/Lir/Bag/Translation/Defs.lean) · [Lemon validation](../databases/sqlite-lemon-validation.md)

The separate deployment supplies `Unit.TU.TotalAt` for each unit at its actual
placement. The local proof receives its relocated section slice in the common
context and may use total contracts only for its declared import assumptions.
`Total.Linked.compose` uses the linker’s per-unit image and symbol theorems,
then inducts on provider rank to derive every export contract. A recursive SCC
can be packaged within one ranked unit with its own body-level termination
proof. `Contract.link_compose` supplies step-indexed safety for cyclic units. [Total composition](../../../Silmaril/Machine/Link/Total/Thms.lean) · [Step-indexed contracts](../../../Silmaril/Machine/Link/Contract/Thms.lean)

`Spec.Total.invoke` uses a provider's total guarantee after the decoded call
retires and its return slot and arguments satisfy the concrete ABI. It
continues at the actual return and retains the provider's ordered observations.
Internalized entries are unwatched; the existing native watched-call rule
retains an invocation receipt for an external boundary. The execution uses
`Str9FsXN.step`, the INTEGER-register ABI and the public `Ffi.Return`. Its
write footprint includes bounded stack scratch and declared data. A writable
frame preserves the loaded immutable image by
`Spec.Admitted.loaded_of_writesWithin`. Applications still prove local data
invariants and handoff admissions, including that each concrete call site
reaches its selected provider. [Execution theorems](../../../Silmaril/Machine/Abi/SystemV/Execution/Thms.lean)

For the tokenizer/parser/driver pipeline, use the Lir method contract from
each provider as the source of its canonical guarantee, supply a common
observation type and the placed entry and import rows, and prove the body
rules at the chosen installation. The abstract driver protocol and the
machine pairing can be developed independently. The current profile covers
the fixed INTEGER register arguments and concrete instructions in the model.
Validation relates selected artifacts and admitted entries, with relocation,
runtime loading, and caller admission checked at their respective interfaces.
[Typed driver bags](../databases/sqlite-lemon-driver-bags.md) · [System V ABI](../systems/systemv-abi.md)

## Checks

`SysVBag.Checks` checks a PC32-relocated call and its structural import
discharge. It rejects a cross-ABI tag and a nondecreasing provider order.
Its executable model check retires the caller and provider through both
returns and checks RIP, RSP, and RAX. The Lir fixture proves that hiding the
corresponding kind of boundary preserves the return and drops its receipt.

```sh
targets='+Silmaril.Machine.Link.SysVBag.Checks +Silmaril.Machine.Link.SysVBag.Audit +Silmaril.Machine.Link.SysVBag.Handoff.Checks +Silmaril.Machine.CBackend.Lir.Bag.Checks'
lake build --wfail $targets
lake env lean -DwarningAsError=true -DautoImplicit=false Silmaril/Machine/Link/SysVBag/Audit.lean
make check CHECK_TARGETS="$targets"
```
