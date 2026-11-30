# nanoda_lib (vendored)

- Project: https://github.com/ammkrn/nanoda_lib
- Commit: 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 (0.4.32, committed 2026-11-07), tree
  48e5d1442ba31b5bb3b2100eda5ce5d3ec0a916b; `git archive` of the commit has sha256
  96e22932dc590d24dd6ca353d5c2a06b07346b0955cd732fa485913ab2681a3f.
- Copied: 2026-11-22, the full tree of that commit (`git archive | tar -x`).
- License: Apache-2.0, `LICENSE` unchanged. Upstream has no NOTICE file.
- Local delta (one): `src/parser.rs` makes `parse_export_file` `pub` instead of `pub(crate)`,
  with a modification notice above it. Upstream's only way to build an `ExportFile` reads a
  file path or stdin, which wasm32-unknown-unknown lacks; wiki-checker parses from memory.
  `src/parser.rs` sha256: upstream d84b01b2a3ac5b5598e63e5b06d31d6fed3ca18859086eee97fd3e07b6fd6748,
  patched b5b34544f4871eb61d0fe640ff7e58d03b215e3056f40297984045af76e4c1cb. Every other Rust source file is
  byte-identical to the commit (`diff -r` against the Cargo git checkout).
- Formatting: the local rustfmt configuration preserves upstream source formatting
  under workspace-wide formatting checks.
- Wiring: `nanoda_lib = { path = "vendor/nanoda_lib" }` in ../../Cargo.toml; excluded
  from the workspace members.
- Retire when upstream exposes parsing from a reader; then drop the patch and this copy.
