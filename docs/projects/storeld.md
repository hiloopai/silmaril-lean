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
- `SysLoader.checkImageEffects` checks the load extents and slot bytes by
  symbolic replay. `SysLoader.loaded_of_run` uses the certified linear effects to establish the Phase 1 `StoreldLoaded` predicate and preserve
  backing bytes and permissions in the caller's frame. The frame excludes
  scratch writes and temporary mappings. `SysLoader.run_filesystem` proves
  directly from the syscall specs that every run preserves the file-system
  image.
- `SysLoader.Example.files_present` binds the leaf, counter and root fixture
  bytes to their store paths. `SysLoader.Example.execution_of_run` composes a
  certified run on that filesystem and its return stack with Phase 1's Open9
  theorem. It returns 7 with the counter incremented to one.

The current theorem takes a successful trace and its image-effect certificate.
Deriving the certificate from the loader plan for arbitrary valid closures
and constructing the concrete three-file witness remain open. Phase 3 also
covers the fail-closed preflight wrapper around the unmodified upstream
executable and correspondence with its native loader control flow, including
path discovery and failure handling.

## Check the Lean development

```sh
lake build --wfail \
  +Silmaril.Elf.Link.Storeld.Thms +Silmaril.Elf.Link.Storeld.Example.Thms \
  +Silmaril.Elf.Link.Storeld.SysLoader.Example +Silmaril.Elf.Link.Storeld.SysLoader.Sha256 \
  +Silmaril.Process.LPS.LoaderMm.Native \
  +Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Lifecycle
scripts/check-layout.sh
```

The fixture definitions provide the full bytes through `leafFile.bytes`,
`counterFile.bytes` and `rootFile.bytes`. For direct CLI testing, install the
two libraries at the absolute paths in the reference records. Upstream
`storeld-run --verify --stats root` then reports three store paths, two
slot writes and two RELR relocations, and exits with status 7.
