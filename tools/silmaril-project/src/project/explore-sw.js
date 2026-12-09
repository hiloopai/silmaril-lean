// Written by sil project explore. Store exact, validated ranges across visits.
"use strict";
const CACHE = "silmaril-explore-db-pages-v3";
const pruned = new Map();
self.addEventListener("install", () => self.skipWaiting());
self.addEventListener("activate", (e) => e.waitUntil((async () => {
  try {
    for (const k of await caches.keys()) if (k.startsWith("silmaril-explore-db-pages-") && k !== CACHE) await caches.delete(k);
  } catch { /* Cache Storage may be unavailable. Claim clients anyway. */ }
  await self.clients.claim();
})()));

function strongETag(value) {
  return /^"[\x21\x23-\x7e\x80-\xff]*"$/.test(value || "") ? value : null;
}
function versionOf(etag, size) {
  // Preserve every byte of the opaque ETag, including punctuation.
  return etag.slice(1, -1) + "-" + size;
}
function sourceKey(url) {
  const u = new URL(url);
  for (const p of ["__sil_v", "__sil_part", "__sil_range"]) u.searchParams.delete(p);
  return u.href;
}

async function prunePreviousVersions(cache, key, version) {
  const source = sourceKey(key);
  const previous = pruned.get(source);
  if (previous?.version === version) return previous.done;
  // A version has already been validated against the fetched response. Share
  // its first pruning pass across concurrent reads and serialize version changes.
  const done = Promise.resolve(previous?.done).catch(() => {}).then(async () => {
    for (const k of await cache.keys()) {
      if (sourceKey(k.url) === source && new URL(k.url).searchParams.get("__sil_v") !== version) await cache.delete(k);
    }
  });
  const current = { version, done };
  pruned.set(source, current);
  try { await done; }
  catch (error) {
    if (pruned.get(source) === current) pruned.delete(source);
    throw error;
  }
}
self.addEventListener("fetch", (e) => {
  const req = e.request;
  if (req.method !== "GET") return;
  const key = new URL(req.url);
  const version = key.searchParams.get("__sil_v");
  const range = req.headers.get("range");
  const want = /^bytes=(\d+)-(\d+)$/.exec(range || "");
  if (!version || key.searchParams.get("__sil_part") !== "0" || !want) return;
  key.searchParams.set("__sil_range", range);

  e.respondWith((async () => {
    // Immutable release URLs already have HTTP caching. Avoid persisting a
    // separate Cache Storage entry for every range of every published release.
    const pinned = /^\/_cas\/releases\/[a-z0-9]+\//.test(key.pathname);
    const cache = pinned ? null : await caches.open(CACHE).catch(() => null);
    const hit = cache && await cache.match(key.href).catch(() => null);
    if (hit) {
      const h = new Headers(hit.headers);
      h.set("content-range", h.get("x-content-range"));
      h.set("x-silmaril-cache", "hit");
      return new Response(hit.body, { status: 206, headers: h });
    }
    const r = await fetch(req);
    const cr = /^bytes (\d+)-(\d+)\/(\d+)$/.exec(r.headers.get("content-range") || "");
    const etag = strongETag(r.headers.get("etag"));
    const enc = r.headers.get("content-encoding");
    const same = cr && etag && versionOf(etag, cr[3]) === version;
    if (r.status !== 206 || !same || cr[1] !== want[1] || cr[2] !== want[2] || (enc && enc !== "identity")) {
      if (!r.status) return r;
      // A host that stops honoring Range could otherwise send the whole DB to
      // the synchronous XHR. Send the response metadata so its guard can report the failure.
      r.body?.cancel().catch(() => {});
      const headers = new Headers(r.headers);
      headers.delete("content-length");
      return new Response(null, { status: r.status, headers });
    }
    if (cache) {
      try {
        const body = await r.clone().arrayBuffer();
        if (body.byteLength === +want[2] - +want[1] + 1) {
          const headers = { "x-content-range": cr[0], "content-type": r.headers.get("content-type") || "application/octet-stream", etag };
          // Cache.put refuses 206 responses. Store as 200 and reconstruct on a hit.
          await cache.put(key.href, new Response(body, { headers }));
          await prunePreviousVersions(cache, key, version);
        }
      } catch {
        // Quota or cache failures leave the validated network response usable.
      }
    }
    return r;
  })());
});
