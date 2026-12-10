# VL v5.21.0 schema regression for `encodeFullChannelDef`

Opt-in regression test validating actual Lean encoder output against the
pinned `vega-lite@5.21.0` JSON schema.  Not wired into default CI.

## What it tests

`EmitFixtures.lean` calls `encodeFullChannelDef` with one representative
input per supported `FullChannelDef` constructor (13 cases total: 12
positives, 1 deliberate negative), renders each through the library's
total `Silmaril.Formats.Json.render`, and prints NDJSON to stdout.

`validate.mjs` reads that NDJSON, wraps each encoding in a minimal VL
spec, and validates it against the schema shipped in the `vega-lite`
npm package (pinned at `5.21.0` in `package.json`).  The validator fails
closed: it rejects malformed records, missing or duplicate case IDs,
unexpected channels or validity flags, and wrong total counts.

## Running

From the repo root (requires built VegaLite modules):

```sh
# One-time: install validator deps (node_modules is gitignored)
( cd tests/formats/vega-lite-schema && npm ci )

# Emit fixtures, then validate (preserves Lean exit status)
lake env lean --run tests/formats/vega-lite-schema/EmitFixtures.lean \
  > /tmp/vl-fixtures.ndjson \
  && node tests/formats/vega-lite-schema/validate.mjs < /tmp/vl-fixtures.ndjson
```

## Schema provenance

| Field | Value |
|-------|-------|
| Package | `vega-lite@5.21.0` |
| File | `build/vega-lite-schema.json` |
| SHA-256 | `232e45dd9e4c0bee6343980bde40ef0666898a884dde6d244e2647c1e12d26fd` |
