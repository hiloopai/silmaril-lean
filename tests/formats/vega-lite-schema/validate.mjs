/**
 * Validate actual Lean encoder output against the pinned vega-lite@5.21.0
 * JSON schema.
 *
 * Usage:
 *   cd tests/formats/vega-lite-schema && npm ci
 *   lake env lean --run tests/formats/vega-lite-schema/EmitFixtures.lean \
 *     | node tests/formats/vega-lite-schema/validate.mjs
 *
 * Input: NDJSON on stdin, one line per case:
 *   {"case":"<id>","channel":"<ch>","expectValid":<bool>,"encoding":<json>}
 *
 * Schema: vega-lite@5.21.0 build/vega-lite-schema.json (installed via npm).
 */

import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import Ajv from "ajv";
import addFormats from "ajv-formats";

// Resolve the schema from the installed vega-lite package.
const require = createRequire(import.meta.url);
const schemaPath = require.resolve("vega-lite/build/vega-lite-schema.json");
const schema = JSON.parse(readFileSync(schemaPath, "utf8"));

const ajv = new Ajv({ allErrors: true, strict: false, validateFormats: false });
addFormats(ajv);
const validate = ajv.compile(schema);

// Wrap a channel encoding in a minimal valid VL spec.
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

// Read stdin.
const input = readFileSync("/dev/stdin", "utf8").trim();
if (!input) {
  console.error("No input on stdin. Pipe EmitFixtures output to this script.");
  process.exit(2);
}

const lines = input.split("\n");
let pass = 0;
let fail = 0;

for (const line of lines) {
  let c;
  try {
    c = JSON.parse(line);
  } catch {
    continue; // skip non-JSON lines
  }
  if (!c.case || !c.channel || c.expectValid === undefined) continue;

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
}

console.log(`\n${pass + fail} cases: ${pass} passed, ${fail} failed`);
if (fail > 0) {
  process.exit(1);
}
