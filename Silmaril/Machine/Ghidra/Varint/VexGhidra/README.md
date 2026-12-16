# From overlapping VEX blocks to p-code

For arbitrary modeled instructions or blocks, see [Automatic translation](Auto/README.md).
The guide separates proved profiles from physical exporters.

Start with [Hom.Integration](Hom/Integration.lean). Its theorems compare
the outcomes reachable with some finite fuel before and after translation.
Block splitting can change the number of steps. The result sets include
exhaustion at zero fuel for active machines. Returned caller state includes
memory bytes and the event history.

## Which theorem applies?

| Input and evidence | Conclusion |
| --- | --- |
| Successful raw normalization, semantic certificate, bounded local VEX–Codec relation | `Hom.normalized` compares any observations agreeing on related outcomes at boundary PCs. |
| Same normalization evidence and either successful automatic translation | `Hom.normalizedCodec` compares the original VEX program with Codec at every PC. |
| Successful graph projection certificate and automatic translation | `Hom.graphCodec` obtains normalization safety from the graph checker. |
| Certified call normalization and successful independent decoding on both sides | `Hom.independentCalls` compares full results, including errors and the continuation validator. |

The [composition example](../../../../Proofs/Machine/Ghidra/Varint/VexGhidra/Hom/IntegrationChecks.lean)
certifies a graph split at PC 1 and proves that the normalized assignments
and return translate automatically. `graphCodec` transports outcomes for
every layout, entry, guest and caller. The retained constant write cannot
read the intermediate RIP. The [nested-call example](NormalizeCalls/README.md#example)
proves both decodes succeed and applies `independentCalls` to a changed
program, including the concrete five-step and six-step successful runs.

## Boundaries and supporting results

* [Hom](Hom/README.md) proves exact syntax inverses for nine canonical
  forms, sequential composition and symmetric bounded path simulation.
  The automatic projection retains eight data registers, initializes Codec
  flags to zero and projects faults. Broader packet laws in
  [Hom.Packets](Hom/Packets.lean) transport successful named-entry results.
* [Normalize](Normalize/README.md) proves shape, disjointness and
  idempotence. Semantic preservation requires a local certificate or
  successful conservative checks. Shape alone is insufficient.
* [Graph](Graph/README.md) models ordered CFGBase edits. Projection checks
  agreement on a restricted graph and IRSB domain. Differential tests
  against pinned upstream methods provide finite evidence.
* [Calls](Calls/README.md) uses explicit continuation metadata and
  architectural linkage. Independent execution shares primitives and
  the validator with the IRSB model. Its typed p-code language is distinct
  from Codec and from arbitrary Ghidra lifts.
* [NormalizeCalls](NormalizeCalls/README.md) transports call-machine
  results under local semantic obligations. Normalization does not
  guarantee decoder admission.

These results concern the stated interpreters. They do not certify arbitrary
machine bytes, unrestricted angr behavior or termination of every program.

## Replay

From the repository root with Python 3.9+ and the pinned Lean toolchain on PATH:

```sh
python3 tools/ghidra-varint/vex-ghidra/replay_bridge.py
```

The script builds all five topics and their local import closure in a temporary
directory with Lean warnings treated as errors (Lake's `--wfail` policy).
It checks forbidden proof tokens, audits the public theorem axioms and runs
fresh kernel replay including the existing packet closure and examples.
Allow several minutes and tens of GiB of RAM for the packet proofs.

Add `--upstream` to reproduce the Graph differential checks and compare
the regenerated Calls lift byte for byte. This requires network access,
curl and CPython 3.13 with venv on Linux x86-64. No upstream source or
generated build products are retained.
