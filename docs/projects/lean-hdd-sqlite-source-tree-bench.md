# Pinned SQLite source-tree benchmark

This benchmark-only follow-up runs on branch `codex/hdd-sqlite-source-tree-bench`.
The bounded Stage 1 implementation and green review target remain in PR #7443.
Generated sources, build outputs and `.olean` files remain outside the repository.

## Toolchain and limits

The container was built with

```sh
docker build --network host -f .devcontainer/Dockerfile \
  --target development -t silmaril-lean-pinned-bench .
```

It installs the repository-pinned `leanprover/lean4:nightly-2026-11-05`
toolchain, Lean commit `67dafde474fbaf278d6d7f822068549bf6e532fa`. Benchmark
containers used `--network host`, two CPUs, an 8 GiB memory limit, and one Lean
thread per process. The shared prototype theorem target was prebuilt with
`lake build --wfail +Silmaril.Machine.HDD.FilesystemPrototype.Thms`.

The retained machine-readable records are under `/work/out/hdd-sqlite-source-tree`.

## Stage 1 flat module

The seven-file Stage 1 input was generated and compiled at both page sizes.

| Page size | Generated source | Generation | Flat `.olean` | Flat compile | Root import `.olean` | Root import | Selective import `.olean` | Selective import | One-file shard `.olean` | One-file compile |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 512 B | 20,929 B | 0.572 s | 43,864 B | 0.322 s | 1,360 B | 0.209 s | 1,360 B | 0.203 s | 13,312 B | 0.225 s |
| 4 KiB | 19,095 B | 0.463 s | 34,400 B | 0.322 s | 1,360 B | 0.209 s | 1,360 B | 0.227 s | 13,312 B | 0.232 s |

The root and selective imports have the same generated module closure. The
current prototype emits one flat module, so selective lookup does not avoid
loading the other six files. The one-file shard is an independent generated
module and measures the locality cost for one selected path.

## Larger shard

The `src/` prefix contains 154 tracked files and 8,641,510 source bytes. At 4 KiB
pages the prototype generated 17,601,746 Lean source bytes in 0.562 s. Clean
compilation completed in 94.673 s and produced 10,269,720 `.olean` bytes.

Full-tree Lean compilation was not attempted. The full tracked input remains
112,957,738 bytes and includes the ten test databases. No generated dataset,
cache or `.olean` output is committed.

The generation measurements describe this prototype's bare generator. They do
not imply the same module or shard format as the separate HDD generator used by
task c64475bc / PR #7442.
