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

`StoreldLoaded` is an input to the proof. It is independent of how the process
was invoked. A later integration must establish it from the loader and its
preflight checks, including binding the node digests and paths to the files
authenticated by `storeld-run --verify`. The runtime closure pairs the
reference-record path and digest with the selected node. Phase 1 does not
change LPS or install a loader wrapper.

## Check the Lean development

```sh
lake build --wfail +Silmaril.Elf.Link.Storeld.Thms +Silmaril.Elf.Link.Storeld.Example.Thms
scripts/check-layout.sh
```

The fixture definitions provide the full bytes through `leafFile.bytes`,
`counterFile.bytes` and `rootFile.bytes`. For direct CLI testing, install the
two libraries at the absolute paths in the reference records. Upstream
`storeld-run --verify --stats root` then reports three store paths, two
slot writes and two RELR relocations, and exits with status 7.
