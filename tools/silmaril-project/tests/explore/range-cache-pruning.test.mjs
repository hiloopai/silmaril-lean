import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { runInNewContext } from "node:vm";

const worker = await readFile(new URL("../../src/project/explore-sw.js", import.meta.url), "utf8");

test("range cache enumerates keys once per validated database version", async () => {
  const blocks = new Map(), events = new Map();
  let scans = 0, version = "first", ignoresRange = false;
  const cache = {
    match: async (key) => blocks.get(key)?.clone(),
    put: async (key, response) => { blocks.set(key, response); },
    keys: async () => {
      scans++;
      return [...blocks.keys()].map((url) => new Request(url));
    },
    delete: async (key) => blocks.delete(key.url),
  };
  runInNewContext(worker, {
    self: { addEventListener: (name, fn) => events.set(name, fn) },
    URL, Headers, Response,
    caches: { open: async () => cache },
    fetch: async (request) => ignoresRange
      ? new Response(new Uint8Array(8), { headers: { "Content-Length": "8" } })
      : new Response(new Uint8Array(4), {
        status: 206,
        headers: {
          ETag: `"${version}"`,
          "Content-Range": `bytes ${request.headers.get("range").slice(6)}/8`,
        },
      }),
  });
  async function read(wantedVersion, range, expectedStatus = 206) {
    const request = new Request(`https://example.test/project.sqlite?__sil_v=${wantedVersion}-8&__sil_part=0`, {
      headers: { Range: `bytes=${range}` },
    });
    let pending;
    events.get("fetch")({ request, respondWith: (response) => { pending = response; } });
    const response = await pending;
    assert.equal(response.status, expectedStatus);
    return response;
  }

  await read("first", "0-3");
  await read("first", "4-7");
  assert.equal(scans, 1);
  assert.equal((await read("first", "0-3")).headers.get("x-silmaril-cache"), "hit");
  version = "second";
  await read("second", "0-3");
  await read("second", "4-7");
  assert.equal(scans, 2);
  assert.equal(blocks.size, 2);
  assert.ok([...blocks.keys()].every((key) => new URL(key).searchParams.get("__sil_v") === "second-8"));
  ignoresRange = true;
  const rejected = await read("third", "0-3", 200);
  assert.equal(rejected.headers.get("content-length"), null);
  assert.equal((await rejected.arrayBuffer()).byteLength, 0);
  assert.equal(blocks.size, 2);
});
