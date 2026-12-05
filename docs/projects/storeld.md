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

Phase 3b will supply the CLI executable and connect preflight to the native
invocation. That connection needs the loader to reopen the same immutable file
contents the checker read, including the root.

## Check the Lean development

```sh
lake build --wfail \
  +Silmaril.Elf.Link.Storeld.Thms +Silmaril.Elf.Link.Storeld.Example.Thms \
  +Silmaril.Elf.Link.Storeld.SysLoader.Example +Silmaril.Elf.Link.Storeld.SysLoader.Sha256 \
  +Silmaril.Elf.Link.Storeld.Preflight.Example +Silmaril.Elf.Link.Storeld.Upstream.Thms \
  +Silmaril.Process.LPS.LoaderMm.Native \
  +Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Lifecycle
scripts/check-layout.sh
```

The fixture definitions provide the full bytes through `leafFile.bytes`,
`counterFile.bytes` and `rootFile.bytes`. For direct CLI testing, install the
two libraries at the absolute paths in the reference records. Upstream
`storeld-run --verify --stats root` then reports three store paths, two
slot writes and two RELR relocations, and exits with status 7.
