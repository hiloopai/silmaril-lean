import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { runInNewContext } from "node:vm";
import test from "node:test";

const transport = await readFile(new URL("../../src/project/explore/vfs-transport.js", import.meta.url), "utf8");
const origin = "https://example.test";
const pin = runInNewContext(transport + "\nsnapshotUrl", { URL, location: { origin } });
const response = (url, root) => ({ url, headers: new Headers(root ? { "x-cas-release-root": root } : {}) });

test("a same-origin release root pins the entire database path", () => {
  for (const pathname of ["/project.sqlite", "/nested/project.sqlite?x=1"]) {
    const db = origin + pathname;
    assert.equal(pin(db, response(db, "/_cas/releases/bafyre123/")), origin + "/_cas/releases/bafyre123" + pathname);
  }
});

test("absent, untrusted and malformed release roots leave the database URL alone", () => {
  const db = origin + "/project.sqlite";
  for (const root of [null, "https://evil.test/_cas/releases/a/", "//evil.test/", "/_cas/releases/../",
    "/_cas/releases/%2e%2e/", "/_cas/releases/a/extra/", "/_cas/releases/a/?x=1", "/_cas/releases/a"]) {
    assert.equal(pin(db, response(db, root)), db);
  }
  const foreignDB = "https://other.test/project.sqlite";
  assert.equal(pin(db, response(foreignDB, "/_cas/releases/a/")), db);
  assert.equal(pin(foreignDB, response(foreignDB, "/_cas/releases/a/")), foreignDB);
});
