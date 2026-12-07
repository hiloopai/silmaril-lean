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

## Phase 4c admitted wrapper: Kairos and Chronos in `storeld-preflight`

With four admission files `storeld-preflight` admits a closure through all three planes before
it starts the loader. The existing flags and their behavior are unchanged; without admission
flags the tool runs `Cli.dispatch` exactly as in Phase 3b.

```text
storeld-preflight [--check-only] [--stats] [--root-sha256 HEX] [--loader PATH]
                  [--fs-root DIR [--unsafe-fs-root-dispatch]]
                  [--kairos-store FILE --kairos-cert FILE
                   --chronos-store FILE --chronos-cert FILE [--now UNIX_SEC]]
                  [--] ROOT [ARGS...]
```

The tool decodes the four files, reads the snapshot and evaluates
`Cli.dispatchAdmitted SysLoader.sha256 fs ROOT pin Mtc.sha256Hash input ARGS`, where `input`
(`Cli.AdmissionInput`) bundles both trust stores, both witnesses and the time.
`dispatchAdmitted` runs `Admission.check` (preflight, then Kairos, then Chronos, on the digest of
the root image read from the snapshot) and returns the same `Accepted` value as `Cli.dispatch`.

- **Flags.** Giving any admission flag requires all four files: a partial configuration (Kairos
  without Chronos, Chronos without Kairos, three of four, or `--now` alone) exits 2 before
  anything is read. `--now` takes decimal UNIX seconds below 2^64; without it the tool reads the
  system wall clock through `Std.Time.Timestamp.now` (no subprocess).
- **Admission material.** An admission file that is missing, unreadable, not a regular file,
  over 1 MiB, or not a canonical encoding of its kind exits 126 before the closure is read.
  This includes a file of another kind, such as a Kairos cert passed to `--chronos-cert`; the
  diagnostic names the kind found (`(it is a Kairos cert)`). Missing admission files are 126,
  not 127: 127 stays reserved for a missing closure file, as the loader reports it.
- **Diagnostics.** Every admitted-mode refusal prints `REFUSED (CODE): PLANE: REASON` with the
  plane `preflight:`, `kairos:` or `chronos:`, for example `kairos: retired epoch 3`,
  `chronos: revoked index 0`, `chronos: expired`, `chronos: pruned index 0 < 1` or
  `chronos: stale landmark`, and exits with `Admission.Error.exitCode` (127 for a missing
  closure file, 126 otherwise). No refusal starts the loader.
- **Acceptance.** `--check-only` reports the Phase 3b summary followed by
  `admitted: kairos epoch E, chronos [NB, NA) at NOW`. Dispatch is the Phase 3b dispatch:
  `--verify -- ROOT ARGS...`, the loader's status, `--stats` through `STORELD_STATS=1`.

### File formats

`Silmaril.Elf.Link.Storeld.Admission.Codec` defines one canonical binary encoding per kind:
big-endian `uint64` integers and counts (`Mtc.putU64`), 32-byte digests, a flag byte `0` or `1`
before an optional digest, and no trailing bytes.

```text
Kairos store   "KTRUST1\0" || uint64 n || n × (uint64 start || uint64 stop || root[32])
                           || uint64 m || m × uint64 retiredEpoch || 0x00 | 0x01 claimCid[32]
Kairos cert    leaf[112] ("KAIROS1\0" …) || uint64 landmarkIdx || uint64 leafIndex
                           || uint64 k || k × sibling[32]
Chronos store  "CTRUST1\0" || uint64 minimumIndex || uint64 maxLandmarkAge
                           || uint64 n || n × (uint64 start || uint64 stop || uint64 issuedAt || root[32])
                           || uint64 m || m × (uint64 start || uint64 stop) || 0x00 | 0x01 policyId[32]
Chronos cert   leaf[88] ("CHRONOS1" …) || uint64 landmarkIdx || uint64 leafIndex
                           || uint64 k || k × sibling[32]
```

A cert starts with the logged leaf itself, so its magic is the plane's leaf tag. Siblings are
deepest first, as RFC 9162 `PATH` and `Mtc.inclusionProof`. `Admission.Codec.Thms` proves
`decode (encode x) = some x` for values whose integers fit `uint64`
(`TrustStore.decode_encode`, `Witness.decode_encode`), and the converse: a decoded file is the
encoding of what it decodes to (`TrustStore.encode_decode`, `Witness.encode_decode`), so each
value has exactly one file and the decoders accept nothing else. The four magics differ, so no
file decodes as another kind (`kairos_cert_not_chronos_cert`, `kairos_store_not_chronos_store`,
`kairos_cert_not_store`, …).

### Theorems

`Silmaril.Elf.Link.Storeld.Cli.Thms` keeps every Phase 3b theorem and adds:

- `dispatchAdmitted_ok_dispatch`: admission only narrows `Cli.dispatch`; an admitted dispatch
  is the unadmitted one, with the same closure and argv.
- `dispatchAdmitted_ok_loaded`: an accepted dispatch has a certificate whose closure is valid in
  upstream plan order at every page-aligned disjoint layout, the argv
  `Upstream.wrapperArgs ROOT ARGS`, and every upstream run of that argv that enters the closure
  has loaded it (`StoreldLoaded`). Against landmarks pinning subtrees of the two logs, both logs
  contain entries for the digest of the root image read from the snapshot (a live epoch and the
  required claim in Kairos; unpruned, unrevoked, in its window and under a fresh landmark in
  Chronos), unless `Mtc.HashCollision H`.
- `dispatchAdmitted_exitCode`: every refusal exits 126, except a missing closure file (127).
- `dispatchAdmitted_coalesce_preserves`: coalescing the Kairos landmark keeps the same dispatch.
- `dispatchAdmitted_retired_kairos_rejects` and `dispatchAdmitted_retire_rejects`: a witness
  checked in a retired epoch is refused with `.kairos (.retiredEpoch e)` (126).
- `dispatchAdmitted_expired_or_revoked_chronos_rejects`: revoking or pruning the Chronos index,
  or reaching `notAfter`, refuses with `.chronos _` (126).
- `dispatchAdmitted_clock`: the time alone decides an admitted input at another time:
  `notYetValid`, `expired`, `futureLandmark`, `staleLandmark`, or the same dispatch.

`Cli.Example` states the verdict of every fixture combination the offline suite runs, and
`Cli.Example.files_decode` shows the dumped files decode to the `Admission.ExampleDefs` values.

### Trust boundary

No asymmetric signature is verified and no Wasm runs on the hot path. A witness is a Merkle
inclusion proof into a landmark the local trust store pins, checked with SHA-256
(`Mtc.sha256Hash`, the reference implementation); the dumped fixtures check in under 0.1 s. The
authenticity of the landmark tables, the trust stores, is therefore the sole anchor: they must
reach the host out of band over an authenticated channel, like any trust root. The theorems
assume nothing else about them: a forged store admits only what its landmarks pin, and
`dispatchAdmitted_ok_loaded` relates the admission to the real logs exactly when the landmarks
match them (`Landmark.Matches`). Chronos also trusts the clock: `--now` or the wall clock.
The Phase 3b boundary is unchanged: the loader reopens the files after the check, so the root
must stay immutable until it does.

### Fixtures and tests

`--dump-fixtures DIR` also writes `DIR/admission`: `kairos.store`, `kairos.cert`,
`kairos-coalesced.store`, `kairos-coalesced.cert`, `kairos-retired.store`, `chronos.store`,
`chronos.cert`, `chronos-revoked.store` and `chronos-pruned.store`, encoded from
`Admission.ExampleDefs`, and a manifest with the fixture times and one line per case: files,
`--now`, exit code, theorem and reason.

`tests/offline.sh` (in `make check`, no network) keeps its 37 Phase 3b checks and adds 60,
each with a sentinel loader that fails the suite if it starts on a refusal:

| Case | Exit | Diagnostic |
| --- | --- | --- |
| initial Kairos and Chronos at `--now 1500` | 0, loader gets `--verify -- ROOT ARGS...` | |
| coalesced Kairos landmark `[0, 2) → [0, 4)` | 0, same dispatch | |
| `--now 1100` (`issuedAt`) and `--now 1700` (`issuedAt + maxLandmarkAge`) | 0 | |
| retired epoch (`kairos-retired.store`) | 126 | `kairos: retired epoch 3` |
| `--now 2000` (`notAfter`) | 126 | `chronos: expired` |
| `--now 999` (before `notBefore`) | 126 | `chronos: not yet valid` |
| `--now 1050` (before `issuedAt`) | 126 | `chronos: future landmark` |
| `--now 1701` (`issuedAt + 601`) | 126 | `chronos: stale landmark` |
| no `--now`: the wall clock, after 2000 | 126 | `chronos: expired` |
| revoked `[0, 2)` (`chronos-revoked.store`) | 126 | `chronos: revoked index 0` |
| pruned below 1 (`chronos-pruned.store`) | 126 | `chronos: pruned index 0 < 1` |
| flipped sibling in the Kairos or Chronos cert, flipped leaf root, flipped landmark root | 126 | `kairos:` or `chronos: inclusion proof does not reach the landmark` |
| certs or stores swapped across planes, cert and store swapped | 126 | `(it is a Chronos cert)`, … |
| trailing byte, truncated file, empty file, unreadable file | 126 | `is not a canonical …`, `cannot read` |
| missing dependency, tampered dependency, wrong pin, in admitted mode | 127, 126, 126 | `preflight: …` |
| partial flags, `--now` alone, malformed `--now` | 2 | |

Each accepted and refused case runs both with `--check-only` and with dispatch.

`tests/upstream.py --admission-selftest` needs no loader: it regenerates the nine admission
files in Python from the labels of `Admission.ExampleDefs`, the dumped images and
`scripts/mtc/reference.py`, and requires them byte for byte. With `--loader` and `--root`, the
script also builds SHA-256 Kairos and Chronos logs for each root's digest, at the current time,
and runs the admitted, coalesced and wall-clock cases through the real loader (same stdout and
status as raw `storeld-run --verify --stats`) and the retired, expired, not-yet-valid,
future-landmark, stale-landmark, revoked, pruned, mutated-sibling and swapped-cert cases (126,
loader not started). With `--install-fixture` it also runs the proved admission files at
`--now 1500` (status 7) and `--now 2000` (126) against the installed fixture.

Observed for this phase: `upstream.py --install-fixture` against `storeld-run` compiled from the
pinned upstream source (`loader/` at `70cd3b59…`) with the `nix/loader.nix` and
`nix/toolchain.nix` flags, but Debian clang 19.1.7 and lld instead of the Nix toolchain
(SHA-256 `ed1ab90f…7c0b`, not the Nix-built `d9448406…2c8d`). Nix could not build in that
sandbox, so `farm-1.0` and the other packed closures were not run; they need the `nix build`
command below.

| Case on the installed three-image fixture | `storeld-preflight` with the real loader |
| --- | --- |
| no admission flags | 7, same stdout as raw `storeld-run --verify --stats` (7) |
| Python-built Kairos and Chronos stores at the current time, `--now` and the wall clock | 7, same run |
| coalesced Kairos landmark `[0, 2) → [0, 4)` | 7, same run |
| retired epoch, expired, not yet valid, future landmark, stale landmark, revoked, pruned | 126, loader not started, plane and reason as above |
| flipped Kairos or Chronos sibling, certs swapped across planes | 126, loader not started |
| the proved `--dump-fixtures` admission files at `--now 1500` | 7, same run |
| the same files at `--now 2000` | 126 `chronos: expired`, loader not started |

## Check the Lean development

```sh
lake build --wfail \
  +Silmaril.Elf.Link.Storeld.Thms +Silmaril.Elf.Link.Storeld.Example.Thms \
  +Silmaril.Elf.Link.Storeld.SysLoader.Example +Silmaril.Elf.Link.Storeld.SysLoader.Sha256 \
  +Silmaril.Elf.Link.Storeld.Preflight.Example +Silmaril.Elf.Link.Storeld.Upstream.Thms \
  +Silmaril.Process.LPS.LoaderMm.Native \
  +Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Lifecycle \
  +Silmaril.Elf.Link.Storeld.Cli.Thms +Silmaril.Elf.Link.Storeld.Admission.Example \
  +Silmaril.Elf.Link.Storeld.Admission.Thms +Silmaril.Elf.Link.Storeld.Cli.Example \
  storeld-preflight
scripts/check-layout.sh
tools/storeld-preflight/tests/offline.sh .lake/build/bin/storeld-preflight
python3 -I tools/storeld-preflight/tests/upstream.py --preflight .lake/build/bin/storeld-preflight \
  --admission-selftest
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
