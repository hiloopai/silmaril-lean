# Vendored files of the explorer

`sil project explore` writes these next to the page (`explore-assets/vendor/…`, and
`explore-mermaid.js`), so the page makes no request to a CDN. Each file is byte-identical to the
upstream release file: the SHA-384 values are the Subresource Integrity hashes the page checks
before it runs them (the same hashes the page pinned when it loaded them from the CDNs).

| file | upstream | license | SHA-384 (SRI) |
|---|---|---|---|
| `sql.js-httpvfs/index.js` | [sql.js-httpvfs 0.8.12](https://www.npmjs.com/package/sql.js-httpvfs/v/0.8.12) `dist/index.js` | Apache-2.0 | `sha384-5qk6GQWgVBG/l7V06WbohoowHyJEIsLh6E/83WVlhQDFH8EKMe1yAWpEmemrSUgn` |
| `sql.js-httpvfs/sqlite.worker.js` | sql.js-httpvfs 0.8.12 `dist/sqlite.worker.js` | Apache-2.0 | `sha384-BrR3wW39f7nMD+hl+U8cK/5koOrbeue14Qauqf765b5XI6FVLJ4X9MXtcJQwNLAf` |
| `sql.js-httpvfs/sql-wasm.wasm` | sql.js-httpvfs 0.8.12 `dist/sql-wasm.wasm` | Apache-2.0 / MIT | `sha384-CwaF51S8nw9DzEnqyuX2TtKOMgGc+3pdu8lNwsR0A95D6qEFmY6iEyTn4d4PiHGK` |
| `sql.js/sql-wasm.js` | [sql.js 1.12.0](https://www.npmjs.com/package/sql.js/v/1.12.0) `dist/sql-wasm.js` | MIT | `sha384-1fHJox8K973mCCD3PTAOc0ljrAGXD2VeK8zf+vNIdx55pWPULNlpxKMkU8bF4nUd` |
| `sql.js/sql-wasm.wasm` | sql.js 1.12.0 `dist/sql-wasm.wasm` | MIT | `sha384-R/MwdqDq6/VfWyY+p8u2RAFr+3gVOgzxeJqDeDxCnpQaVqOc9tEFLu4wdQfoDpb5` |
| `cytoscape/cytoscape.min.js` | [cytoscape 3.30.2](https://www.npmjs.com/package/cytoscape/v/3.30.2) `dist/cytoscape.min.js` | MIT | `sha384-IWROdLKRsN1UuJywMlWl7/blXQ8GEooN2n7dzTxfEPd7ybYIKCUJ2Ol/1Gpf3YV4` |
| `dagre/dagre.min.js` | [dagre 0.8.5](https://www.npmjs.com/package/dagre/v/0.8.5) `dist/dagre.min.js` | MIT | `sha384-2IH3T69EIKYC4c+RXZifZRvaH5SRUdacJW7j6HtE5rQbvLhKKdawxq6vpIzJ7j9M` |
| `cytoscape-dagre/cytoscape-dagre.js` | [cytoscape-dagre 2.5.0](https://www.npmjs.com/package/cytoscape-dagre/v/2.5.0) `cytoscape-dagre.js` | MIT | `sha384-u69h9ebXeSjlg6q/rb1zKTRAGu/h8deCl0409xpS/QJctMKnc4M9Fzkm01VOQdeF` |
| `marked.js` | marked 18.0.11 | MIT | (bundled into the view runtime) |
| `mermaid.min.js` | Mermaid 11.17.2 | MIT | (written as `explore-mermaid.js`) |

To check a file: `openssl dgst -sha384 -binary <file> | openssl base64 -A`. To change a version,
replace the file from the npm tarball, update its hash here, in `explore-app/src/data/runtime.ts`
(the shell loads the scripts) and in `explore/core.js` (the runtime fetches the worker and WASM),
and review `explore/vfs.js`'s worker adapter against the new upstream source.

The fonts of the app shell (Inter and JetBrains Mono, both SIL Open Font License 1.1) come from
`@fontsource-variable/inter` 5.3.0 and `@fontsource-variable/jetbrains-mono` 5.3.0 and are
bundled by `explore-app` (`npm run build`).
