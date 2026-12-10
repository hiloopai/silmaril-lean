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
declaration ID within this invocation. Constructor enumeration order
differs from aid order.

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
  outputs for inspection. Lean parses the observer record and earlier
  streams, without interpreting the printer text or proving queue installation.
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

The kernel results start at decoded inputs. Process provenance, observer
fidelity, Z3 evaluation, file parsing and this concrete acceptance run
remain outside the proofs. There is no proof of native encoding equivalence,
schedule realization, solver correctness, completeness or arbitrary C inputs.

[pin]: https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[packet]: ../../tests/cerberus/fixtures/prefix-model-v1
[raw]: ../../tests/cerberus/fixtures/prefix-model-v1/model.sexp
[hash]: ../../tests/cerberus/fixtures/prefix-model-v1/model.sha256
[inputs]: ../../tests/cerberus/fixtures/prefix-model-v1/inputs.sha256
[patchhash]: ../../tests/cerberus/fixtures/prefix-model-v1/model-patch.sha256
[base]: ../../tests/cerberus/fixtures/prefix-v1
[runner]: ../../tools/cerberus-bmc/capture-prefix.sh
[overlay]: ../../tools/cerberus-bmc/prefix-model-v1.patch
[test]: ../../tests/cerberus/BmcObservedPrefix.lean
[defs]: ../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Observed/Projection/Model/Defs.lean
[thms]: ../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Observed/Projection/Model/Thms.lean
[enum]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1150-L1168
[extract]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2506-L2689
[clk]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L950-L968
[loc]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L855-L946
[rf]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L676-L683
