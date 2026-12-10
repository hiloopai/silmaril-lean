# Tiles Protocol: Data Passing

An abstract Lean model of the DASL *Tiles Protocol: Data Passing* specification: the
`addDataHandler`, `removeDataHandler`, `listen` and `sendData` operations exchanged between a tile
and its host, over structured-cloned payloads. It builds on the Web Tiles foundation
([web-tiles.md](web-tiles.md)) and, for its examples, on the MASL DRISL representation
([../dasl-masl.md](../../dasl-masl.md)).

## Source

Robin Berjon, [Tiles Protocol: Data Passing][tp-data], DASL, status "Hot New Stuff", last updated
2026-07-17. The source is `tp-data.md` in the public `darobin/dasl.ing` repository:

| | |
| --- | --- |
| Commit | `8d93f22f10d42988b67c1004ac8151dbd3d68e0c` (2026-07-17, the last commit touching the file) |
| Blob | `a96e32de761298cf137e2b0a7db3ee2269f1864e` |
| SHA-256 | `1a4ab2ea305afd7ca495aaaef3351828c4ab3bb2de1f41f5b55f241aeb6834ea` |

On 2026-12-08 the Markdown served at <https://dasl.ing/tp-data.md> had the same SHA-256, and the
published HTML page still showed "last updated 2026-07-17".

## Normative rules and the rest

The section "Data Loading Protocol" is normative. It states:

1. The protocol is loaded from `/.well-known/web-tiles/data.js` (`modulePath`, under the prefix
   that *Tiles Protocols* reserves, `modulePath_eq`).
2. The module exports `addDataHandler(handler)`, `removeDataHandler(handler)`, `listen()` and
   `sendData(payload)` (`Op`).
3. `addDataHandler` sets the handler up to receive data from the host; the handler gets the
   structured clone of what the host sent (`Binding.deliver`, `Binding.cloneDown`).
4. `removeDataHandler` removes the handler from the list of functions that receive payloads
   (`Registry.Lawful.not_mem_remove`).
5. `listen` tells the host the tile is ready. Tiles should always call it when ready; some hosts
   cannot otherwise tell that a tile has loaded (`Up.ready`, `ReadyFirst`).
6. `sendData` sends a payload to the host, structured-cloned on the way (`Binding.send`,
   `Binding.cloneUp`).

Not normative:

* **The JavaScript example.** Its `try`/`catch` shows that importing the module can fail; that is
  the only reason `Acquire` is partial. The `alert` calls are not modelled. The example is
  replayed in `Silmaril.Formats.WebTiles.Data.Examples`.
* **The Web Runtime Context Notes.** The section "only gives guidance for web runtimes". Its
  three message shapes (`tiles-protocol-up-data-ready` with no payload,
  `tiles-protocol-down-data-payload` and `tiles-protocol-up-data-payload`) are in the separate
  `WebRuntime` namespace, with encoders and decoders, and are not used by the abstract operations.

## What the specification guarantees, and what it does not

| Topic | Stated | Not stated (left as a parameter or out of scope) |
| --- | --- | --- |
| Handler identity | add makes a handler a recipient; remove makes it not one | what identity is (JavaScript function identity is the natural reading; here, equality of the `Handler` type); adding twice; removing an absent handler |
| Delivery | handlers receive a structured clone of the host's value | whether all handlers share one clone; invocation order; a handler that throws; a handler that adds or removes handlers during dispatch |
| Ordering | none | whether payloads arrive in order, at most once, or at all; whether payloads sent before `listen` are dropped, buffered or delivered |
| Errors | the example treats a failed import as possible | clone failures (`DataCloneError` in a browser); what `sendData` returns or throws |
| Lifetime | none | how long registrations last; repeated `listen`; teardown |

The model takes each open point as a parameter instead of choosing one:

* **Cloning.** `Binding.cloneDown` and `Binding.cloneUp` are functions into `Except Err`. A failed
  clone appears as `Obs.cloneFailed` and calls no handler (`deliver_error`); the model does not
  say whether the runtime throws. At the value level every handler receives an equal value.
* **Registry.** `Registry` is abstract. `Registry.Lawful` contains only the membership rules
  above. `multiplicity_unspecified` and `order_unspecified` exhibit lawful registries (`set`,
  `multi`, `newestFirst`) that call a twice-added handler once or twice and two handlers in
  either order.
* **Acquisition.** `Acquire` is a partial lookup by path, supplied by the context.
* **Transport.** `Channel` is a relation between the sent and the received sequence. The
  binding handles a payload when it arrives, so buffering before `listen` belongs to the channel
  or host. `Channel.reliable`, `Channel.lossy` and `Channel.reordering` are assumptions that
  theorems take as hypotheses.
* **Reactions.** `Reaction` lets a handler call `sendData` only, so the open question of
  snapshot versus live dispatch never arises.

## Modules

| Module | Contents |
| --- | --- |
| `Silmaril.Semantics.WebTiles.Data.Defs` | `Op`, `Up`, `Registry` and `Registry.Lawful`, `Binding`, `Obs`, `Event`, `Binding.run`, `Channel`, `ReadyFirst`, `WebRuntime` |
| `Silmaril.Semantics.WebTiles.Data.Thms` | the theorems below |
| `Silmaril.Proofs.Semantics.WebTiles.Data` | their proofs |
| `Silmaril.Formats.WebTiles.Data.Defs` | the DRISL instance: `Payload` is the MASL `Value`, with `transparentClone` and `linkFreeClone` |
| `Silmaril.Formats.WebTiles.Data.Examples` | kernel-checked examples |

## Theorems

* Registry: `mem_add_iff`, `mem_remove_iff`, `mem_remove_add_iff`, `mem_add_remove_iff`,
  `mem_remove_absent_iff`, `mem_add_comm_iff`; `set_lawful`, `multi_lawful`,
  `newestFirst_lawful`; `multiplicity_unspecified`, `order_unspecified`.
* Dispatch: `send_ok`, `send_error`, `op_no_call` (no operation calls a handler, so `sendData`
  does not loop back), `mem_deliver_call_iff`, `deliver_error`.
* Runs: `run_append`; `mem_run_call` (every call comes from a host payload, at a point where the
  handler was registered, with that payload's clone).
* Rule interactions: `called_after_add`, `not_called_after_remove`, and `call_after_ready`
  (under `ReadyFirst`, the ready signal precedes every handler call).
* Transport: `callsTo_run_deliveries` and, for a handler registered once, `callsTo_reliable`
  (exactly the clones, in order), `callsTo_lossy` (a sublist) and `callsTo_reordering` (a
  permutation).
* Web runtime guidance: `decodeUp_encodeUp`, `decodeDown_encodeDown`, `decodeUp_encodeDown`,
  `decodeDown_encodeUp`.

## Examples

`Silmaril.Formats.WebTiles.Data.Examples` uses DRISL payloads built like the MASL examples. It
checks the source example end to end (ready, the handler receives `{ name: "Robin" }`, the host
receives `{ response: "How do you do?" }`), the failed-import branch, a payload that arrives
before registration and calls nothing, removal, removal of an absent handler, the two
multiplicity and two order choices, both cloning parameters on a payload with a CID link in both
directions, and the web runtime message shapes.

The DRISL instance treats CID links as opaque values. CAR, CAS, RASL, FISL and STAR are not
imported.

## Remaining gaps

* No JavaScript, `postMessage`, iframe or worker semantics; the web runtime notes are message
  shapes only.
* No heap: object identity, aliasing, transferables and the structured clone algorithm itself
  are abstracted to a function on values.
* Handlers that change the registry during dispatch, and handlers that throw, are not modelled,
  because the specification does not say what happens.
* The host side is a sequence of arriving payloads; host policies beyond `ReadyFirst` and the
  three channels are not modelled.

## Checks

The pinned devcontainer was built and the touched modules were built with warnings as errors:

```sh
docker build --network host --target development -f .devcontainer/Dockerfile -t silmaril-dev .
docker run --network host --rm -v "$PWD":/src:ro silmaril-dev bash -lc \
  'cp -a /src /tmp/repo && cd /tmp/repo && \
   lake build --wfail Silmaril.Semantics.WebTiles.Data.Thms Silmaril.Formats.WebTiles.Data.Examples'
bash scripts/check-layout.sh
```

[tp-data]: https://dasl.ing/tp-data.html
