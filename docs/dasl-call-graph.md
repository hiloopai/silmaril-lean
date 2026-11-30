# DASL call graph v1

The call-graph object records sites and target policies for an artifact, a model
and a scope. The Lean API is in
[`Silmaril.Formats.Dasl.CallGraph.Thms`](../Silmaril/Formats/Dasl/CallGraph/Thms.lean).
The v1 schema uses the repository's ordered inline DASL arrays, as does the
separate [WAC composition schema](dasl-wac-graph.md).

## Interchange

The root is `["silmaril/call-graph/v1", [provenance, nodes, sites]]`.

| Row | Representation |
| --- | --- |
| Provenance | `[artifactSha256, modelId, scopeId]` |
| Node | `[nodeId, label]` |
| Site | `[callerNodeId, siteId, kind, targetMode, targetNodeIds]` |

Every leaf is a string. The digest has 64 lowercase hexadecimal digits. The
site kinds are `call`, `tail`, `import` and `unknown`. The target modes are
`finite` and `open`. Nodes are strictly increasing by node ID, sites by the
pair `(callerNodeId, siteId)`, and every target array by target ID. String
ordering is lexicographic on UTF-8 bytes (equivalently on Unicode scalar values),
with no normalization. Every caller and listed target must refer to a node,
including hints in open rows. The node, site and target tables may be empty
subject to those reference checks.

IDs are opaque to the codec. An ELF producer can use a 16-digit lowercase hex
link-time VA for the site ID and use `va:<16hex>`, `plt:<16hex>` or
`import:<qualified-symbol>` for nodes. A producer can record a tail transfer or
an import with an open target policy when resolution is outside its model.
`unknown` is the explicit kind for unclassified transfers. The model projection
must agree with the row's kind. Use the scope description to identify uncovered
code, and retain a row for each covered transfer even when its target is unknown.

`Graph.WF` specifies canonical order, digest spelling and reference integrity.
`Graph.check_iff` connects the Boolean check to `WF`. `fromDasl?` checks the
exact v1 shape and returns `CheckedGraph`, while `toDasl` encodes that subtype.
The kernel checks `dasl_roundtrip` and `wire_roundtrip`. The wire theorem applies
whenever the existing bounded [DASL codec](atproto-dasl.md) emits bytes. The wire
reader checks canonical DRISL CBOR and then runs the graph decoder.

## Coverage over modeled prefixes

`CallModel` supplies admitted prefixes of modeled calls for given artifact
bytes, an artifact-specific scope predicate, and a total projection from each
modeled call to `(caller, site, kind, target)`. `none` explicitly records an
unresolved target. `projectTrace` filters by the model's scope and maps the
remaining calls in order, retaining multiplicity. `project_mem_trace` gives
membership for every in-scope call. `outsideTrace` exposes the projected calls
excluded by that scope. `projectTrace_append` distributes the projection over
concatenation.

`Refines g model artifact` requires graph well-formedness, agreement with the
repository's SHA-256 of the artifact bytes and the model and scope IDs, and
coverage for each in-scope call in every admitted prefix. The coverage judgment
requires an exact caller, site and kind. A missing row fails coverage. A finite
row requires the projected target to be resolved and present in its list. An
open row accepts any target, including an unlisted or unresolved target. Its
listed targets are hints.

`Refines.prefix_covered` lifts the refinement to the projected trace.
`Refines.widen` transports the certificate to a graph with the same provenance
whose policies contain the old ones at the same keys and kinds. `Widens.trans`
composes these graph widenings. Finite target lists are therefore upper bounds
for the particular artifact, model and scope under a refinement certificate.
The certificate is one-way. It provides no witness that any listed target can
occur. For machine-level coverage a separate model or adapter must justify its
admitted prefixes, call observations and scope against the machine semantics.
Decoded graph provenance is metadata, and the codec checks its shape only.

## Bridge and checks

Run the Lean bridge from the repository root. It reads and writes JSON with
the exact array/string shape above. The binary file is the canonical DASL
wire object. `verify` compares the full decoded graph, including provenance,
with the checked graph from JSON.

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Dasl.CallGraph.Examples'
scripts/dasl-call-graph encode graph.json graph.dasl
scripts/dasl-call-graph decode graph.dasl exported.json
scripts/dasl-call-graph verify graph.json incoming.dasl
python3 -I scripts/check-dasl-call-graph.py scripts/dasl-call-graph
```

A Lean producer can call `wireEncode?` on its `CheckedGraph` directly. For a
concrete incoming byte array, a proof of `wireDecode? bytes = some expected`
establishes equality with the expected checked graph. The executable bridge and its
fixture exercise JSON parsing, binary I/O and decoded graph equality; these
execution results rely on the Lean runtime and file contents. They establish
format agreement for the tested inputs. The roundtrip and prefix theorems are
kernel-checked independently of the CLI. The [Lean fixture](../Silmaril/Formats/Dasl/CallGraph/Examples.lean)
covers missing sites, finite target rejection, open target acceptance and scope.
The [wire fixture](../scripts/check-dasl-call-graph.py) checks independent bytes,
byte-for-byte re-export and rejection of malformed and noncanonical inputs.
