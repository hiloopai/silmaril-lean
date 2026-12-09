import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import vm from "node:vm";

const script = readFileSync(new URL("../../src/project/explore/shards.js", import.meta.url), "utf8");
const buildId = "a".repeat(64);
const DB_META = { sha256: "b".repeat(64), size: 900, buildId };
const page = { version: 1, buildId, id: "formats", total: 1, rows: [{ name: "bytes" }] };
const boot = { version: 1, buildId, dbSha256: DB_META.sha256, dbSizeBytes: 900,
  views: {}, projectMeta: {}, quickSearch: [], summary: {statusGroups: []} };
function client(fetch, query = "", protocol = "https:") {
  const env = { DB_META, fetch, window: {}, location: {protocol, hash: ""}, PARAMS: new URLSearchParams(query),
    VIEWS: new Map([["formats", {}]]), $: () => null };
  vm.runInNewContext(script, env);
  return env.window.ExplorerShards;
}
const ok = value => ({ok:true, json: async () => value});

test("matching requests share one read; a stale generation falls back and can be retried", async () => {
  const calls = [];
  const api = client(async url => { calls.push(url); return ok(calls.length === 1 ? {...page, buildId:"old"} : page); });
  assert.equal(await api.view("formats"), null);
  const [a,b] = await Promise.all([api.view("formats"),api.view("formats")]);
  assert.equal(a, b);
  assert.deepEqual(a, page);
  assert.equal(calls.length, 2);
  assert.equal(calls[1], "data/views/formats.json?v=" + buildId);
  assert.equal(await api.view("../bootstrap"), null);
});

test("a file or explicit DB never uses the generated site's data", async () => {
  for (const [query,protocol] of [["?db=other.sqlite","https:"],["?load=full","https:"],["","file:"]]) {
    let reads = 0;
    const api = client(async () => { reads++; return ok(boot); },query,protocol);
    assert.equal(await api.bootstrap(), null);
    assert.equal(await api.view("formats"), null);
    assert.equal(reads, 0);
  }
});

test("switching sources while a fetch is in flight discards its response", async () => {
  let finish;
  const api = client(() => new Promise(resolve => { finish = resolve; }));
  const pending = api.view("formats");
  api.disable();
  finish(ok(page));
  assert.equal(await pending, null);
  assert.equal(await api.view("formats"), null);
});

test("a missing, corrupt or mixed bootstrap never prevents SQLite fallback", async () => {
  for (const response of [{ok:false}, ok(null), ok({...boot,dbSha256:"old"}), ok({...boot,dbSizeBytes:899}),
    {ok:true,json:async()=>{throw Error("invalid JSON")}}]) {
    assert.equal(await client(async () => response).bootstrap(), null);
  }
});
