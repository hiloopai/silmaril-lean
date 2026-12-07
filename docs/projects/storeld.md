# STORELD1 closure verification

`Silmaril.Elf.Link.Storeld.Thms` exposes the Phase 1 x86-64 model.
The wire format follows the pinned upstream header. Header offsets are relative
to the STORELD1 header, export offsets become image-relative when matching an
import, and RELR entries and import targets are already image-relative.
[STORELD1 header](https://github.com/fzakaria/storeld/blob/70cd3b59a46bb54981a105546c9d83a86f831e6e/include/storeld/image.h) ·
[Specification](https://github.com/fzakaria/storeld/blob/70cd3b59a46bb54981a105546c9d83a86f831e6e/docs/spec.md)

- `Format` parses the ELF and metadata through bounded little-endian reads.
  `checkStoreldWf_sound` establishes the metadata, mapping and relocation bounds
  in `StoreldWf`. The mapping profile follows upstream's file-backed RX and
  optional RW loads. It checks page-rounded load separation, requires the
  relocation stream to be file-backed and prevents relocation writes from
  modifying an unread part of that stream. The profile targets direct CLI
  loading with verification enabled, where the program header probe covers the
  entire file. [Loader](https://github.com/fzakaria/storeld/blob/70cd3b59a46bb54981a105546c9d83a86f831e6e/loader/main.c) ·
  [Linker script](https://github.com/fzakaria/storeld/blob/70cd3b59a46bb54981a105546c9d83a86f831e6e/tools/image.ld)
- `Loader` states the post-load relation on the mapped bytes, including BSS,
  repeated RELR targets, slot bases and RELRO permissions. `StoreldResident`
  retains permissions, immutable bytes and slot contents as writable data
  evolves. `StoreldLoaded.stub_run` proves two Open9 steps for zero offset
  and three for either signed-immediate ADD encoding. RIP and r11 receive the
  target address. Memory, RSP and the other registers are preserved. ADD
  sets CF, PF, AF, ZF, SF and OF via `Ext.addFlagsN`.
- `Compose` uses `LibModule` locality and the separating conjunction of the
  verified modules. A `Checked` certificate is the terminating part of the
  `Must` pattern, with a concrete local step and an abstract import
  continuation quantified over every contract result. It adds per-step
  ownership to the frame and carries a shared scratch footprint outside the
  image spans. This lets a transitive call change the writable state of the
  dependency it enters while preserving the importing library's frame.
  `Closure.link_root` discharges the continuations by induction on topological
  order. Each abstract import expands into a dispatch stub and a concrete run
  of the earlier node. The proof maintains all resident images and the
  separating conjunction. Contract inputs project away RIP, r11 and flags
  to account for dispatch.
- `Example` stores three ELF files as byte extents. The root and counter
  each use a STORELD1 slot. The counter has an eight-byte writable global
  and a two-word pointer table with one direct RELR entry and one bitmap.
  The pure leaf returns 7. Each component certificate imports its own file
  and the abstract interfaces. `Example.execution` starts from the loaded
  closure and its return stack and proves that Open9 returns 7 with the
  counter incremented from zero to one.

## Phase 2 loader trace

- `Silmaril.Process.LPS.LoaderMm.Native` installs the opt-in loader arms for
  `mmap`, `mprotect` and `openat` on the exact native x86-64 syscall table.
  The conservative-extension theorems preserve every modeled reference
  outcome. New private file maps copy through the rounded page end, with
  zero padding past EOF. Absolute-path opens use the flat filesystem and the
  reference descriptor allocation policy. Added protection changes preserve
  backing bytes, including during RELRO lockdown. Single-VMA read-write
  requests in the reference domain retain the reference's behavior, which
  assumes an RW or unbacked anonymous mapping.
- `SysLoader.Run` relates actual LPS outcomes and permission-checked user
  writes. The topological plan uses `fstat` and holds the probe through segment
  mapping. The upstream-order plan uses `openat(O_RDONLY)`,
  `lseek(SEEK_END)`, and drops each probe before reserving its image span.
  It takes the discovered BFS order as an input and maps all images before
  applying RELR, slot writes and RELRO. Both plans check preflight and digest
  against probe bytes. `SysLoader.Sha256` supplies the optional SHA-256
  instantiation in wire order. [Pinned loader](https://github.com/fzakaria/storeld/blob/70cd3b59a46bb54981a105546c9d83a86f831e6e/loader/main.c)
- `SysLoader.plan_effects` proves linearity and the caller's memory frame from
  the actual successful effects of both schedules. `SysLoader.plan_sound`
  establishes Phase 1's `StoreldLoaded` predicate directly. It uses
  `FilesPresent`, scratch ranges clear of the images and caller's frame, and
  a complete duplicate-free upstream order.
  The proof follows the opened descriptor through the size check and mappings,
  proves the file and BSS bytes pointwise, and accumulates each RELR
  occurrence before writing the slots and applying read-only RELRO.
  The filesystem image is preserved. The Phase 2a effect checker remains
  available for trace certificates.
- `SysLoader.Example.exists_run` constructs the upstream-order LPS trace from
  the three-file fixture filesystem and the entry stack. The probes authenticate
  the actual fixture bytes with `SysLoader.sha256`.
  `SysLoader.Example.execution_from_fs` then enters the verified root in
  Open9, returns 7, and leaves the counter at one. Its input registers set RIP
  to the root entry and RSP to the fixture stack.

## Phase 3a preflight

`Preflight.check` takes the flat filesystem image, the root path, an optional
pinned root digest, and a digest function. It visits up to 256 distinct paths
in upstream discovery order. Every incoming reference authenticates the target
digest, including references to paths already in the image table. The checker
retains the Phase 1 format validation, verifies the root entry, sorts the
dependency graph, and checks the slot, path, digest and export bindings. Missing
files return 127. Other preflight rejections return 126.

The certificate retains the discovered paths and slot indices while assigning
topological indices to the closure. `Preflight.check_sound` takes page-aligned,
disjoint, non-wrapping runtime spans. The accompanying theorems establish file
presence, upstream order, root entry bounds and authentication from the same
certificate. The checker runs before runtime addresses are assigned.

`Upstream` describes direct CLI mode (`AT_BASE = 0`) at the pinned revision.
The wrapper supplies `--verify --` before the root path and forwards the
application arguments. `Upstream.discover_eq_preflight` compares the image-table
walk on the admitted format profile with the certificate's paths and slots.
Upstream's root load has no expected hash. The optional root pin is enforced by
preflight. `Upstream.trace_eq_plan` identifies the projected Phase 2 LPS
operations in the mapping and relocation passes. `Wrapper.sound` gives the
entry address, loaded closure, caller frame and unchanged filesystem image for
a modeled entry. The exit outcome carries only the status code.

The LPS projection uses path-address witnesses and successful cleanup calls.
It omits diagnostics, timing, raw argv stack construction and failed cleanup
effects. In the pinned C source, `die` exits with 127 and `close` and `munmap`
results are ignored. The syscall result branches retain these upstream codes.
The correspondence uses the admitted STORELD1 profile. Refinement from
execution of the compiled native loader to this projection remains open.
[Pinned C loader](https://github.com/fzakaria/storeld/blob/70cd3b59a46bb54981a105546c9d83a86f831e6e/loader/main.c)

The fixture passes with the Phase 2b SHA-256 lemmas and yields BFS indices
`[2, 1, 0]`. The Open9 example reuses the Phase 2b LPS execution and returns
7 with the counter at one. The adversarial fixtures reject a missing leaf
(127), a changed leaf byte (126), a self-reference (126), and a root entry
outside the RX load (126). The self-reference uses a constant test digest so
the witness reaches the cycle check without requiring a SHA-256 fixed point.

## Phase 3b wrapper executable

`storeld-preflight` (`tools/storeld-preflight`) runs the checker on the files
on disk and then starts an unmodified upstream `storeld-run`.

```text
storeld-preflight [--check-only] [--stats] [--root-sha256 HEX] [--loader PATH]
                  [--fs-root DIR [--unsafe-fs-root-dispatch]] [--] ROOT [ARGS...]
storeld-preflight --dump-fixtures DIR
```

The tool reads ROOT and every transitively referenced path once, in upstream
discovery order and up to 256 files, into an `Fs.FileSystem` snapshot. It then
evaluates `Cli.dispatch SysLoader.sha256` on that snapshot.
`Cli.dispatch` returns the `Preflight.check` error or the certificate's
discovery table with `Upstream.wrapperArgs`. `Cli.dispatch_error` shows a
rejection is the `Wrapper.Run.rejected` outcome. `Cli.dispatch_ok` shows an
accepted run has a certificate and an argv that upstream parses as a verified
run of exactly ROOT and ARGS.

- A rejection prints a diagnostic and exits with the error code, 127 for a
  missing file and 126 otherwise. The loader is not started.
- `--check-only` prints the closure size and root SHA-256 and exits 0. With
  `--stats` it also lists each path and digest.
- Otherwise the tool spawns `--loader`, else `$STORELD_RUN`, else
  `storeld-run` on `PATH`, with the argv `--verify -- ROOT ARGS...`. It
  inherits stdio and exits with the loader's status (128 + signal for a
  signal). `--stats` sets `STORELD_STATS=1` for the loader, which
  `Upstream.parseCli` reads. A loader that cannot be found exits with 127.
- `--root-sha256` takes the conventional hex digest. Invalid hex, unknown
  flags and a missing ROOT exit with 2.
- The snapshot reader refuses symlinks, directories, other non-regular files,
  paths that are not UTF-8 and files over 1 MiB (126). Unreadable files exit
  with 127. A missing file is left out, so the checker reports 127. The bound
  reflects the reference list-based SHA-256: a 64 KiB image checks in about
  0.4 s and a 1 MiB image in about 30 s.
- `--fs-root DIR` reads each path P from `DIR/P`. Because the loader would open
  P itself, dispatch with `--fs-root` also requires
  `--unsafe-fs-root-dispatch`, which only the tests use with fake loaders.
- `--dump-fixtures DIR` writes the Phase 3a filesystems `ok`, `missing-dep`,
  `tampered-byte`, `cycle` and `malformed-entry`, with a manifest naming the
  root, its pin, the expected code and the theorem.

**Trust boundary.** The loader reopens every path after the check. With
`--verify` it hashes each dependency again and refuses a digest mismatch, so
a substituted dependency is rejected by upstream itself. Upstream has no digest
for the root, so the root bytes it maps are the checked bytes only while the
path is immutable between the check and the loader's `open`, as in a read-only
`/nix/store`. The checked-to-loaded connection also relies on the Phase 3a
correspondence between the LPS projection and the compiled loader, which is
unproved.

The cycle theorem uses the constant test digest `cycleDigest`. Under SHA-256 the
dumped cycle fixture is refused earlier, when the root's reference to the
patched counter fails authentication (126). A cycle whose digests all match
would need a SHA-256 fixed point.

### Differential run against the pinned upstream

`tools/storeld-preflight/tests/offline.sh` needs no network or loader and runs in
`make check`. `tools/storeld-preflight/tests/upstream.py` needs a Linux x86-64
host with the pinned upstream built by `nix build` from
`github:fzakaria/storeld/70cd3b59a46bb54981a105546c9d83a86f831e6e` (outputs
`storeld-run`, `farm-x86_64`, `sshd-x86_64` and `farm-stdenv`). These are the results from one run
(`storeld-run` SHA-256 `d9448406…2c8d`).

The upstream images pass `parse`, `checkStoreldWf` and `Preflight.check`
unchanged, so the format profile needed no change. The unmodified upstream
`farm-1.0` (3 store paths), `openssh-9.7p1` (5) and `farm-stdenv` (3) run
identically through the wrapper and directly with `storeld-run --verify --stats`.
Stdout, status 0 and upstream's closure size and root digest all match.
Their program headers add `PT_PHDR`, `PT_GNU_STACK` and, for executables,
`PT_INTERP`. The profile ignores those. Libraries without RELRO have a single RX
load. None uses RELR. The Phase 3a fixture covers RELR. Installed at its
`/nix/store` paths, the fixture makes the real loader report two slot writes
and two RELR relocations, and exits with 7 both directly and through the
wrapper.

The script rewrites a copy of `farm` and its first dependency into a scratch
closure. That closure also runs both ways. Each mutation of it then gives:

| Case | raw `storeld-run --verify` | `storeld-preflight` |
| --- | --- | --- |
| last byte of the dependency flipped | 126 REFUSED | 126, loader not started |
| dependency removed | 127 cannot open | 127, loader not started |
| root ↔ dependency cycle | 126 hash mismatch | 126, loader not started |
| `entry = 0x7fff0000` | 139 SIGSEGV | 126, loader not started |
| `relr_off = 0x7fff0000`, `relr_size = 8` | 139 SIGSEGV | 126, loader not started |
| one RELR word targeting offset 0 (R-X page) | 139 SIGSEGV | 126, loader not started |
| import slot 0xffff with one reference | 0 (imports unused at load) | 126, loader not started |
| wrong `--root-sha256` | 0 (no root digest upstream) | 126, loader not started |
| relative root named `--stats`, after `--` | 0 | 0, same run |

Upstream `validate_header` does not bound `entry`, `relr_off` or RELR targets.
In those three cases the raw loader dies with a signal. Without `--verify` the
raw loader accepts the cycle and crashes (139). `storeld-run --verify --stats`
with no `--` takes `--stats` as a flag and exits with 2.

## Phase 4b admission: Kairos and Chronos

`Silmaril.Elf.Link.Storeld.Admission.Thms` admits a closure when three independent checks pass
on the same digest: the digest of the root image that `Preflight.check` read from the snapshot
(`PreflightCert.rootDigest`). Both logs are Merkle Tree Certificates logs
([docs/projects/mtc.md](mtc.md)), and witnesses carry inclusion proofs into landmarks the trust
store pins, with no signatures.

- **Kairos** (`Admission.Kairos`) is the timeless proof plane. Entries bind the root digest to a
  claim, a proof and the epoch of the checker that accepted the proof. `Kairos.verify` takes no
  clock. A store retires checker epochs (`retire`) and coalesces landmarks into larger subtrees
  (`coalesce`): `coalesce_preserves_verify` moves an old witness to the coalesced landmark by
  appending the containment proof (`Mtc.verifyInclusion_compose`), without re-proving it.
- **Chronos** (`Admission.Chronos`) is the operational plane. Entries bind the root digest to a
  policy and a validity window `[notBefore, notAfter)`; landmarks carry their issue time and
  expire after `maxLandmarkAge`. Pruning (`minimumIndex`) and range revocation (`revoke`) are
  decided on the leaf index before the payload is read. `rotate` appends a tree head after a
  consistency proof, so revoked ranges keep naming the same entries
  (`rotate_consistency_prefix`).
- **Leaves** are fixed-width and domain separated: `"KAIROS1\0" || root || claim || proof ||
  uint64 epoch` (112 bytes) and `"CHRONOS1" || root || policy || uint64 notBefore || uint64
  notAfter` (88 bytes). `decode` inverts `encode`, which is injective on entries whose integers
  fit `uint64`, and `kairos_ne_chronos_bytes` shows no Kairos leaf is a Chronos leaf.
- **Composition.** `check_preflight_sound` and `check_loaded_of_entered` carry the Phase 3
  guarantees to admitted closures. `check_sound_logs` puts the snapshot's root digest in both
  logs, unless the hash has a collision. `chronos_churn_preserves_kairos` shows that the clock
  and every Chronos input change only the Chronos verdict.

`Admission.Example` admits the Phase 3a fixture with `SysLoader.sha256` and `Mtc.sha256Hash`.
The happy path, Kairos coalescing `[0, 2) → [0, 4)`, a retired epoch, expiry, revocation of
`[0, 2)` and pruning below index 1 each follow from one accepted check and the general
theorems. Kernel evaluation covers only the two small logs.

## Check the Lean development

```sh
lake build --wfail \
  +Silmaril.Elf.Link.Storeld.Thms +Silmaril.Elf.Link.Storeld.Example.Thms \
  +Silmaril.Elf.Link.Storeld.SysLoader.Example +Silmaril.Elf.Link.Storeld.SysLoader.Sha256 \
  +Silmaril.Elf.Link.Storeld.Preflight.Example +Silmaril.Elf.Link.Storeld.Upstream.Thms \
  +Silmaril.Process.LPS.LoaderMm.Native \
  +Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Lifecycle \
  +Silmaril.Elf.Link.Storeld.Cli.Thms +Silmaril.Elf.Link.Storeld.Admission.Example \
  storeld-preflight
scripts/check-layout.sh
tools/storeld-preflight/tests/offline.sh .lake/build/bin/storeld-preflight
python3 -I tools/storeld-preflight/tests/upstream.py --preflight .lake/build/bin/storeld-preflight \
  --loader "$(nix build --no-link --print-out-paths \
    github:fzakaria/storeld/70cd3b59a46bb54981a105546c9d83a86f831e6e#storeld-run)/bin/storeld-run" \
  --root /nix/store/...-farm-1.0-x86_64/bin/farm-1.0 --install-fixture
```

The fixture definitions provide the full bytes through `leafFile.bytes`,
`counterFile.bytes` and `rootFile.bytes`. For direct CLI testing, install the
two libraries at the absolute paths in the reference records. Upstream
`storeld-run --verify --stats root` then reports three store paths, two
slot writes and two RELR relocations, and exits with status 7.
