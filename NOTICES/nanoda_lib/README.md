# nanoda_lib notices and provenance

The wiki checker vendors [ammkrn/nanoda_lib](https://github.com/ammkrn/nanoda_lib)
0.4.32 from commit `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`, tree
`48e5d1442ba31b5bb3b2100eda5ce5d3ec0a916b`. The upstream Git archive has
SHA-256 `96e22932dc590d24dd6ca353d5c2a06b07346b0955cd732fa485913ab2681a3f`.

Upstream is licensed Apache-2.0. [LICENSE-APACHE](LICENSE-APACHE) reproduces its
license text unchanged. Upstream supplies no NOTICE file.

The sole source patch makes `parse_export_file` public in `src/parser.rs` so the
wasm checker can read exports from memory. The source carries a modification
notice and the vendored [provenance record](../../tools/wiki-cas/vendor/nanoda_lib/VENDORED.md)
records the original and patched file hashes.
