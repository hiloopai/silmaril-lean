# Time to prove `file => BLAKE3 digest`: 4 KiB, 1 KiB and 512-byte page layouts

Driver for [the page-layout project](../../../docs/projects/formats/blake3-page-layouts.md). It measures the
end-to-end Lean time to obtain `hashFold compress32 file.toBytes = digest` for one file in each
layout, from generated source to the checked root module.

## Method

* **Same file, same digest.** Every configuration encodes the same input; the generator checks its
  reference digest against the input (`Store.json`) and the kernel checks the root theorem.
  The real fixture is the pinned SQLite 3.54.1 `libsqlite3.so` (1,208,128 bytes, SHA-256
  `1efaf671…d660`, BLAKE3 `bc000205…f6bd`) rebuilt with `tools/hdd-sqlite/build.sh`; the small
  input is 102,523 seeded random bytes.
* **Timed scope.** Generation (`blake3_layout.py`, including its Python BLAKE3 reference for the
  certificate literals) plus a cold build of every generated module into a fresh output directory
  (`build_store.py`). Shared library modules (`Silmaril.Crypto.Blake3.Layout.Thms`,
  `Silmaril.Machine.HDD.Pages.Thms`, and for the baseline `…Page.Include.Elab`) are built before and
  not timed. The HDD store needed by the bridge is generated and built before the timed build and
  reported separately (it is the existing fixture's cost, not this proof's).
* **Budget.** `--jobs J` processes of `lean -j1` at once, the same `J` for every layout and mode in
  a comparison (20 unless noted; sweep B uses 8). A module starts when its children are built.
  `lean -j1` is used because the generated modules gain little from more threads: one module
  holding the whole file built in 19.6 s with `-j20` and 21.9 s with `-j1` (sweep F).
* **Phases.** Per-module wall time, user and system time and peak RSS come from `wait4`. "Leaf
  phase end" is when the last leaf module finished; "branch phase" spans the branch modules; "root"
  is the root module; "bridge" is `<root>.Hdd`. "Peak conc. RSS" adds the peak RSS of modules whose
  run intervals overlap: an upper estimate of the memory the schedule needs.
* **Root-only.** After a full build the root module is rebuilt against the built children, as an
  incremental check would after a leaf-level change (`kind: root-only`).
* **Baseline.** The existing checked-file loader `blake3_pages_def` (#7012) on the same file in one
  module, with `maxHeartbeats 0` (it exceeds the default at this size); it reads the file at
  elaboration time and checks one `PageChunk.cvSwar` theorem per chunk and a root fold.
* **Trials.** Each configuration ran 3 times (2 for the `-j20` single module; `trial` in the
  JSON); tables show the median and the range.
* **Correctness of every row.** Each build ends with the root's `hash_eq` (and the bridge's) checked
  by the kernel; a failed module marks the row `ok: false`. All recorded rows are `ok`.

## Files

* `bench.py`: one sweep; JSON Lines on stdout (`kind`: `env`, `build`, `root-only`, `baseline`,
  `hdd-store`).
* `run.sh`: the recorded sweeps: A (HDD grouping, all layouts and modes, root-only rebuilds, HDD
  bridge, baseline), A' (1 KiB literals for 4 KiB pages), B (8 processes), C and F (grouping, fanout,
  threads, staged without the bridge, serial at the fastest grouping), E (small input).
* `summarize.py`: Markdown tables from the JSON Lines.
* `results-2026-12-03/*.jsonl`: the raw results of the recorded run (code at `01ba027bcc`; the
  later commits change documentation, defaults and this driver's options only), and
  `summary.md`, their tables.

## Confounders

* **Import cost of the BLAKE3 headers.** Every module that imports a BLAKE3 header loads Mathlib:
  `Silmaril.Crypto.Word` publicly imports `Mathlib.Tactic`. An import-only file takes about 1.3 s
  and 3.8 GiB RSS, against 0.2 s and 0.53 GiB for `Silmaril.Machine.HDD.Thms`. This fixed cost
  per process dominates small modules and favours fewer, larger modules. It is the same for every
  layout and for the baseline. Trimming that import is a separate change.
* **System time under concurrency.** The host is a gVisor sandbox (kernel `4.19.0-gvisor`,
  `nproc` 24). With 20 concurrent `lean` processes, each mapping the same 3.8 GiB of `.olean`
  files, per-module system time rises from about 0.3 s to 2–5 s. Sweep B repeats the staged mode
  with 8 processes.
* **Literal parsing.** Lean's elaboration of one 4096-byte hexadecimal literal took about 33 ms,
  against 3.6 ms for 1024 bytes and 2 ms for 512 (same total bytes: 5.3 s against 2.5–2.7 s), so
  4 KiB pages pay more to enter the same data. Sweep A' writes each 4 KiB page as four 1 KiB
  literals joined with `PackedLog.join`.
* **Direct evaluation does not scale linearly.** One kernel check of the whole 1180-chunk digest
  costs far more than 1180 separate `compress1024` checks (as the #7126 benchmark saw from 64
  chunks up); the staged modes avoid it.
* **Output roots.** Lean finds `Generated.*` modules in one output root, so the HDD store and the
  bridge are built into the same directory (the HDD store's `.olean` files are copied in first).
