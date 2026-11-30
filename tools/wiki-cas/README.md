# Wiki admission, prover arenas and checker upgrades (P10)

This tool imports a pinned
Lean project revision into canonical content-addressed records, checks proofs with a
content-addressed WebAssembly kernel, admits signed check records under a pinned policy, and
upgrades the checker only through the current checker. Nothing here is a published wiki contract.

| Crate | What |
| --- | --- |
| `arena` | `arenaV1`: dense one-based arenas (Ethane addressing: Ref 1..N, zero invalid, explicit import table) for Lean kernel terms; binder names erased; `leanexport` reader/writer; check request/response |
| `checker` | nanoda_lib 0.4.32 (vendored, one visibility change) as a deterministic import-free wasm module; `malicious` and `successor` test variants |
| `host` | runs a checker module under wasmi with fuel and a resource profile (module, memory, table, request and response limits) after checking its raw BLAKE3 CID; exact-input checks, plus a separate diagnostic by-name mode |
| `core` | logic/theory/claim/witness/check/judgment/policy/epoch/transition/snapshot records, Ed25519 judgments and transition decisions, `admit`, `validate_upgrade`, `ActiveEpoch` installs, closure walk, snapshot replay |
| `store` | storage-scope lifetimes: claims, nested scopes, pins, collecting vs retention-only backends; store-bound scope and plan handles |
| `cli` | `wiki-fixture`: P08 Git import of both fixture commits, checkout from the store, Lean build/export, records, checks, admission, signed checker transitions, lifetimes, evidence |
| `vectors` | Silmaril Hydrogen Lexicon vectors (emitted by Silmaril's Lean encoders) replayed in Rust; the 126-container depth bound |
| `web` | browser verifier: bounded authenticated discovery, block hashes, snapshot replay, signed transition decisions, checker re-execution in a Web Worker (`web/README.md`) |

Cargo fetches the Covalence crates from the public repository at the revision in the workspace manifest.

```sh
cargo test --locked --workspace                    # host tests build the three wasm variants
for v in v1 successor malicious; do checker/build-wasm.sh $v /tmp/wasm-$v; done   # canonical, reproducible bytes
cargo run --locked -p wiki-cli --bin wiki-fixture -- --fixture fixture --work /tmp/p10-work --out /tmp/p10-out \
  --wasm-v1 /tmp/wasm-v1/wasm32-unknown-unknown/release/wiki_checker.wasm \
  --wasm-successor /tmp/wasm-successor/wasm32-unknown-unknown/release/wiki_checker.wasm \
  --wasm-malicious /tmp/wasm-malicious/wasm32-unknown-unknown/release/wiki_checker.wasm
```

The scenario needs elan with `leanprover/lean4:nightly-2026-10-30` (the fixture's historical pin, which ships
`leanexport`). It writes `/tmp/p10-out/blocks/<cid>` and `evidence.json`, and exits nonzero
if any acceptance assertion fails. `fixture/README.md` covers the Lean fixture and the
independent kernels (bundled nanoda, `leanchecker`, `cov-kernel-checker`).

Two runs write byte-identical `blocks/` and `evidence.json`.
`WIKI_WEB_STORE=/tmp/p10-out cargo test --locked -p wiki-web` verifies that store natively, and
`web/test.sh` runs the page's node tests. Then `web/run.sh /tmp/p10-out <out-dir>` serves the
store, and headless Chromium verifies it. That run writes `screenshot.png`, `result.json` and a
one-flipped-byte `corrupt.json`. The page pins the snapshot, policy, issuer, malicious-upgrade
and transition-decision CIDs in `web/www/app.js`. If a toolchain or dependency pin
changes the checker bytes, rebuild the store and review the new anchors before updating them.
`web/README.md` lists the verifier bounds and what "verified" requires.

Trust notes:
- Judgments in the fixture are signed by `core`'s TEST issuer, whose seed is public. It is never a
  production key.
- `validate_upgrade` checks conformance on a pinned corpus: the current and candidate code are
  run on every witness of the candidate corpus, and the manifests, state and corpus are bound. Its
  `Conformance` report is executable evidence, not a proof of SelfEdit's `UpgradeAdequate`, and
  it authorizes nothing by itself.
- A checker epoch changes only through `ActiveEpoch::install`: it needs the conformance report and
  a signed `transitionV1` decision by an issuer the active policy trusts, bound to that report,
  the active policy, the generation (no replay) and the successor policy, with outcome
  `accepted`. The scenario installs epoch 2 this way at generation 0 and shows that a rejecting
  decision, a decision by an issuer outside the policy and the installed decision replayed each
  leave the epoch unchanged. The browser verifies the pinned decision's signature and bindings;
  it does not rerun the conformance corpus.
- Every lemma a check uses must be admitted: the claim of every theorem dependency, whether or not
  the theory lists it and whether or not the policy requires fresh dependencies. Dependencies
  must be closed under the imports of the sentence, the proof and each dependency.
- Theories are primitive: axioms only, closed under imports, under the epoch's logic. The epoch's
  manifest must declare the claim's logic.
- Checks resolve imports by exact CID: an import outside the request's environment gets no verdict
  (`Unresolved`), never a same-name substitute. A separate diagnostic by-name mode
  (`Checker::diagnose`) can show what the kernel says (the scenario shows the type mismatch of
  v1's R_swap proof for v2's claim); its responses are never check records or admission evidence.
- DRISL records are bounded at 126 nested containers (`vectors/README.md`).
- Unresolved inputs, fuel exhaustion, resource exhaustion and traps without a kernel panic are
  never verdicts.
- All of this is fixture and conformance evidence, not a soundness proof.
