# wiki-web: the browser verifier

`www/index.html` and `www/app.js` verify a published P10 wiki store in a browser, with
`wiki_web.wasm` (this crate, raw wasm ABI in `src/abi.rs`) doing all authentication, walking,
replay and check rebuilding. The page trusts only the anchors pinned in `app.js`, its own code
and `wiki_web.wasm`; the blocks server and `evidence.json` are untrusted.

| Script | What it does |
| --- | --- |
| `build-wasm.sh` | builds `wiki_web.wasm` (release, wasm32, no imports, paths remapped) and prints its path |
| `test.sh` | builds it and runs `node --test tests/app.test.mjs` (no npm dependencies) |
| `run.sh <store> <out>` | serves the store on 127.0.0.1 (`python3 -m http.server`) and verifies it in headless Chromium (`playwright cli`), clean and with one flipped byte |

`WIKI_WEB_STORE=<store> cargo test -p wiki-web` runs the same verification natively, with
wiki-host's fuel-bounded re-execution.

## Bounds

Discovery (`fetchAll` in `app.js`, limits in `LIMITS`):

- `evidence.json` is a hint set: at most `maxEvidenceBytes` are read and at most `maxHints` CIDs
  taken from it. Anchors and what authenticated anchor blocks link are fetched before hints.
- Each body is streamed. A declared `Content-Length` over `maxBlockBytes` is refused before
  reading; otherwise the read is cancelled once it passes `maxBlockBytes` (typed
  `blockTooLarge`) or the bytes read in total pass `maxTotalBytes` (typed `aggregateBytes`, which
  stops discovery). At most `maxObjects` blocks are requested (typed `objectLimit`) and at most
  `maxConcurrent` fetches are in flight.
- A DRISL block's links are followed only after `web_block` authenticates its bytes against the
  CID it was fetched as (hash and profile, `Store::read`). Bytes that do not authenticate are a
  typed `unauthenticated` discovery failure; they still go to `web_verify`, which reports them as
  `corrupt`.

Re-execution (`reexecute`): each checker run gets a fresh Web Worker. The module's memory
maximum is capped at `maxMemoryBytes` (1 GiB, wiki-host's `MAX_MEMORY_BYTES`) by rewriting only
its memory section, so `memory.grow` past it fails inside the module as under wiki-host's limiter.
The worker is terminated after `timeLimitMs` of wall-clock time: a typed `timeout`, never a
verdict. Browsers have no fuel metering, so this bound is time, not deterministic fuel.

## What "verified" means

A check is *signed* only when `wiki_web.wasm` verifies a judgment for that exact check record: one
the snapshot lists, naming the check's CID, issued by the pinned issuer (whose record, and so its
Ed25519 public key, the issuer CID pins) that the root's pinned policy trusts, vouching in the
check's claim's theory, with a signature that verifies (`verify_judgment`, `verify_strict`).
Otherwise the request is `kind: "unsigned"`, the report carries a typed `signature` failure, and
`compare` answers `unsigned: true` with `signed: null` and `agrees: false` even when the replay
rebuilds the recorded check byte for byte (`recorded.checkAgrees`); the page shows it as an
unsigned replay and never counts it as a signed match. An admission label computed elsewhere is not
evidence of a signature.

The page reports `status: "verified"` only if `wiki_web.wasm` verified the bundle (every block
authenticates, walks complete, replays admit what the snapshots list), discovery had no typed
failure, every snapshot check is a *signed* check and re-executes to the signed record's exact
CID (from an exact-input response only: `Session::compare` refuses a `diagnosticByName` response
as a typed `resolution` failure, for signed and upgrade runs alike), and the pinned
malicious upgrade's refusal is demonstrated: `summary.upgrade.status` is `"demonstrated"` only if
every pinned upgrade was examined and, on a recorded rejected witness in its corpus, the signed
check re-executes to `rejected`, the current epoch says `rejected` and the candidate `accepted`
(`refused: true`), with no case lacking a verdict. An absent upgrade, a run error, a timeout or a
failed comparison is `"not-demonstrated"`, never refusal evidence. Each case carries
`authorizedBySignedDecision`: whether a verified pinned transition decision authorizes that
upgrade. A refused upgrade must not be authorized.

The page also pins the installed epoch 1 → 2 transition decision (`ANCHORS.transitions`).
`wiki_web.wasm` verifies it: a `transitionV1` whose Ed25519 signature holds under the issuer
record it names, whose policy trusts that issuer, governs its `before` epoch and is a pinned root
policy, whose successor policy governs `after` under the same logic and is a pinned root policy,
which binds the upgrade, a certificate for that upgrade and the successor's corpus, and whose
outcome is `accepted`. `summary.transition.status` is `"authorized"` only if every pinned
decision verifies, and the overall verdict requires it. The browser does not rerun the
conformance corpus; the native scenario does.
`run.sh` asserts the verdict, clean discovery, the upgrade refusal and that the epoch-2
transition (generation 0, successor policy = the v2-epoch2 root's policy) carries a verified
signed decision, each independently.

This is fixture evidence for one store, not a soundness proof of admission or upgrade validation.
