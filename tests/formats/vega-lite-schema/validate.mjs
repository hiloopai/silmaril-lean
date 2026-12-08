/**
 * Validate actual Lean encoder output against the pinned vega-lite@5.21.0
 * JSON schema.  Fails closed: rejects malformed records, missing or
 * duplicate case IDs, unexpected record shapes, and wrong case counts.
 *
 * Usage (from repo root):
 *   lake env lean --run tests/formats/vega-lite-schema/EmitFixtures.lean \
 *     > /tmp/vl-fixtures.ndjson \
 *     && node tests/formats/vega-lite-schema/validate.mjs < /tmp/vl-fixtures.ndjson
 *
 * Input: NDJSON on stdin, one line per case:
 *   {"case":"<id>","channel":"<ch>","expectValid":<bool>,"encoding":<json>}
 *
 * Schema: vega-lite@5.21.0 build/vega-lite-schema.json (installed via npm).
 */

import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

// Resolve packages from the script's own node_modules (supports running
// from any cwd, e.g. repo root).
const require = createRequire(import.meta.url);
const Ajv = require("ajv");
const addFormats = require("ajv-formats");

// ── Manifest: exact expected case IDs, channels, and validity ───────────

const MANIFEST = [
  { case: "fieldBase_single",     channel: "color",   expectValid: true  },
  { case: "fieldBase_array",      channel: "color",   expectValid: true  },
  { case: "valueWithField",       channel: "color",   expectValid: true  },
  { case: "valueWithField_absent",channel: "color",   expectValid: true  },
  { case: "valueWithDatum",       channel: "color",   expectValid: true  },
  { case: "valueWithValues_single",channel: "color",  expectValid: true  },
  { case: "valueWithValues_array", channel: "color",  expectValid: true  },
  { case: "valueWithValues_absent",channel: "color",  expectValid: true  },
  { case: "valuePlain_string",    channel: "color",   expectValid: true  },
  { case: "valuePlain_null",      channel: "color",   expectValid: true  },
  { case: "param_empty_false",    channel: "color",   expectValid: true  },
  { case: "opacity_numeric",      channel: "opacity", expectValid: true  },
  { case: "neg_numeric_color",    channel: "color",   expectValid: false },
];

const EXPECTED_IDS = new Set(MANIFEST.map((m) => m.case));
const MANIFEST_BY_ID = Object.fromEntries(MANIFEST.map((m) => [m.case, m]));

// ── Schema setup ────────────────────────────────────────────────────────

const schemaPath = require.resolve("vega-lite/build/vega-lite-schema.json");
const schema = JSON.parse(readFileSync(schemaPath, "utf8"));

const ajv = new Ajv({ allErrors: true, strict: false, validateFormats: false });
addFormats(ajv);
const validate = ajv.compile(schema);

function wrapSpec(channel, encoding) {
  const enc = {
    x: { field: "x", type: "quantitative" },
    y: { field: "y", type: "quantitative" },
  };
  enc[channel] = encoding;
  return {
    $schema: "https://vega.github.io/schema/vega-lite/v5.json",
    data: { values: [{ x: 1, y: 2, Origin: "USA" }] },
    mark: "point",
    encoding: enc,
  };
}

// ── Read stdin (portable: fd 0) ─────────────────────────────────────────

let input;
try {
  input = readFileSync(0, "utf8").trim();
} catch (e) {
  console.error(`error: cannot read stdin: ${e.message}`);
  process.exit(2);
}

if (!input) {
  console.error("error: empty stdin — no fixture output received.");
  console.error("Pipe EmitFixtures output to this script.");
  process.exit(2);
}

// ── Parse and validate structure ────────────────────────────────────────

const lines = input.split("\n");
const errors = [];
const seen = new Set();
let pass = 0;
let fail = 0;

for (let i = 0; i < lines.length; i++) {
  const lineNum = i + 1;
  const raw = lines[i].trim();
  if (!raw) continue;

  // Every non-empty line must be valid JSON.
  let c;
  try {
    c = JSON.parse(raw);
  } catch (e) {
    errors.push(`line ${lineNum}: malformed JSON: ${e.message}`);
    continue;
  }

  // Every parsed record must have the expected shape.
  if (typeof c !== "object" || c === null || Array.isArray(c)) {
    errors.push(`line ${lineNum}: expected JSON object, got ${Array.isArray(c) ? "array" : typeof c}`);
    continue;
  }
  if (typeof c.case !== "string" || !c.case) {
    errors.push(`line ${lineNum}: missing or empty "case" field`);
    continue;
  }
  if (typeof c.channel !== "string" || !c.channel) {
    errors.push(`line ${lineNum}: record "${c.case}": missing or empty "channel" field`);
    continue;
  }
  if (typeof c.expectValid !== "boolean") {
    errors.push(`line ${lineNum}: record "${c.case}": "expectValid" must be boolean, got ${typeof c.expectValid}`);
    continue;
  }
  if (!("encoding" in c)) {
    errors.push(`line ${lineNum}: record "${c.case}": missing "encoding" field`);
    continue;
  }

  // Case ID must be in the manifest.
  if (!EXPECTED_IDS.has(c.case)) {
    errors.push(`line ${lineNum}: unexpected case ID "${c.case}" (not in manifest)`);
    continue;
  }

  // No duplicates.
  if (seen.has(c.case)) {
    errors.push(`line ${lineNum}: duplicate case ID "${c.case}"`);
    continue;
  }
  seen.add(c.case);

  // Channel and expectValid must match the manifest.
  const m = MANIFEST_BY_ID[c.case];
  if (c.channel !== m.channel) {
    errors.push(`line ${lineNum}: case "${c.case}": channel is "${c.channel}", manifest expects "${m.channel}"`);
    continue;
  }
  if (c.expectValid !== m.expectValid) {
    errors.push(`line ${lineNum}: case "${c.case}": expectValid is ${c.expectValid}, manifest expects ${m.expectValid}`);
    continue;
  }

  // ── Schema validation ───────────────────────────────────────────────

  const spec = wrapSpec(c.channel, c.encoding);
  const valid = validate(spec);
  const ok = valid === c.expectValid;

  if (ok) {
    pass++;
    console.log(`  ✓ ${c.case} (${c.channel}): ${valid ? "valid" : "rejected"} as expected`);
  } else {
    fail++;
    console.log(`  ✗ ${c.case} (${c.channel}): expected ${c.expectValid ? "valid" : "invalid"}, got ${valid ? "valid" : "invalid"}`);
    if (!valid && validate.errors) {
      const relevant = validate.errors
        .filter((e) => e.instancePath.includes(`/${c.channel}`))
        .slice(0, 3);
      for (const e of relevant) {
        console.log(`      ${e.instancePath}: ${e.message}`);
      }
    }
  }

  // For the negative case: assert the encoding IS valid on the intended
  // alternate channel (opacity accepts numbers), confirming the rejection
  // is channel-specific, not a structurally broken encoding.
  if (!c.expectValid && c.channel === "color") {
    const altSpec = wrapSpec("opacity", c.encoding);
    const altValid = validate(altSpec);
    if (altValid) {
      console.log(`    (baseline: same encoding valid on opacity — rejection is channel-specific)`);
    } else {
      errors.push(`case "${c.case}": negative baseline failed — encoding rejected on opacity too (not channel-specific)`);
    }
  }
}

// ── Check for missing cases ─────────────────────────────────────────────

const missing = [...EXPECTED_IDS].filter((id) => !seen.has(id));

// ── Report ──────────────────────────────────────────────────────────────

console.log();

if (errors.length > 0) {
  console.log("Structural errors:");
  for (const e of errors) console.log(`  ✗ ${e}`);
  console.log();
}

if (missing.length > 0) {
  console.log(`Missing cases (${missing.length}/${MANIFEST.length}):`);
  for (const id of missing) console.log(`  ✗ ${id}`);
  console.log();
}

const total = pass + fail;
console.log(`${total}/${MANIFEST.length} cases validated: ${pass} passed, ${fail} failed`);

if (errors.length > 0 || missing.length > 0 || fail > 0 || total !== MANIFEST.length) {
  if (total !== MANIFEST.length) {
    console.log(`error: expected ${MANIFEST.length} cases, got ${total}`);
  }
  process.exit(1);
}
