# Wax full lowering, T7: bridge to the certified Core module

Track T7 of [the Wax full lowering](wasm-wax-full-lowering.md) connects the Wax 0.3.0
target syntax (`Silmaril.Wasm.Wax.Full.Target`) to the repository's Core 3.0 + SIMD
module, `Silmaril.Wasm.Module`. That module is the one the certified tools work on:

- the encoder `Binaryen.Exe.encodeModule?`, sound by `encodeModule?_sound`;
- the decoder `Binary.Core.decode?`, sound by `decode?_sound`;
- the validator `Validation.validate?`, sound by `validate_sound`;
- the printer `Tools.Print.printModule`, whose text is checked by read-back.

The bridge is a pair of executable conversions. They are **exact inverses on the shared
representable domain**: the target payloads satisfying the independent predicate
`inCoreModule`, paired with Core modules and layouts. This is not an equivalence of the
whole target syntax with Core syntax. Proposal features are outside the domain, as are
`hinted` nodes in a payload, and the projection names them. The bridge does not replace
either side with a private representation. It adds no codec or validator: it calls the
ones above.

Reference: [ocsigen/wax](https://github.com/ocsigen/wax) at
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release `v0.3.0`), announced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/)
(Tarides).

## Modules

All modules are under `Silmaril/Wasm/Wax/Full/Compile/Bridge/`. Proofs are under
`Silmaril/Proofs/Wasm/Wax/Full/Compile/Bridge/`.

| Module | Contents |
| --- | --- |
| `Instr.Defs` | `toTarget…` (Core → target) and `toCore…` (target → Core) for types, immediates, operator tables and instructions; `NonRep`, the reason a construct does not cross |
| `Instr.Thms` | `toCoreInstr t = .ok i ↔ toTargetInstr i = .ok t`, and the same law for sequences, value, heap and recursive types, limits, `memarg` and `v128` immediates |
| `Opcode.Thms` | The projection is defined exactly where the Wax encoder has an opcode, and returns the instruction the Core opcode tables (`Binary.Core.Opcodes`, transcribed from SpecTec) assign to that opcode |
| `Module.Defs` | `Layout` (table initializer form); `toTargetModule : Wasm.Module → Layout → Res Target.Module`; `toCoreModule : Target.Module → Res (Wasm.Module × Layout)`; `toTarget m` (the plain layout) |
| `Module.Thms` | `toCoreModule t = .ok (m, l) ↔ toTargetModule m l = .ok t`, and its corollaries (both round trips, injectivity) |
| `Domain.Defs` / `Domain.Thms` | The representable domain, stated without the projection: `inCore`, `inCoreList`, `inCoreModule`. Opcode-only instructions are read off the Wax encoder's opcode tables; alignments are checked by enumeration. Proved: `(∃ m l, toCoreModule t = .ok (m, l)) ↔ inCoreModule t = true`, and the same for instructions. `exactInverse_target` and `exactInverse_core` state the exact inverse on this domain |
| `Proposals.Thms` | `inCoreModule_proposals`: the representable domain lies inside T2's proposal guard (`Target.Module.proposals = []`, #7704). The converse fails for reasons that are not proposals: out-of-range values, syntax with no opcode, annotations, declarative data, mismatched sections, `hinted` nodes. `Bridge.Tests` checks one payload of each |
| `Codec.Thms` | The byte entry points characterized in the specification's binary grammar, using the exact decoder of #7716/#7722 (`decode?_eq_some_iff'`): `encodeChecked_eq_ok`, `decodeTarget_eq_ok`, `decodeTarget_of_encodes`, and the round trip up to layout `decodeTarget_encodeChecked` |
| `Encodes.Thms` | Unconditional byte-level soundness for the opcode-only families: whatever the Wax instruction encoder writes is in `Binary.Core.Instr` at the Core projection, for every set of encoding forms. The Wax writer's `uleb` is `Binaryen.Exe.encU` |
| `Validate.Thms` | `validateCore?`: the certified validator on a target module's Core projection. Sound (`validateCore?_sound`); on an embedded module it equals `validate?` |
| `Codec.Defs` | Byte-level entry points: `encodeCore`, `decodeTarget` (for the decompiler), `encodeChecked` (a `Target.Output` written by the Wax writer, read back by the decoder of its framing); `moduleEq`; `framing`; `CodecError` |
| `Tests` | Run against `Binaryen.Exe`, the Core decoders, the validator and `Tools.Print` (below) |

## The correspondence

The bridge works on the target payload (`Target.Module`). A `Target.Output` has two
other parts, neither of which crosses the bridge. They stay beside the payload unchanged:

- `Target.Metadata` holds the `name` section, `target_features`, and per-function hints and
  compilation priorities;
- `Target.Encoding` holds compact-import grouping and label names.

Within the payload, the one thing Core syntax does not record is whether a table's
initializer is written. `Layout.tableInit` carries it. When none is written, the Core table
has the implicit `ref.null` of its element type, as the binary format and the decoder read it.

`Layout.plain m` writes a table initializer only when it is not the default, as
`Binaryen.Exe` does.

Other representation differences, each handled exactly:

- **Functions.** A Core function holds its type and body together. The target splits
  them into the function and code sections. Sections of different lengths are rejected.
- **Indices and bounded values.** Core uses `Fin (2^32)`, `Fin (2^64)` and lane bytes; the
  target uses `Nat`. A target value out of range is rejected.
- **Alignment.** Core stores the exponent, the target the byte count `2^a`. Both sides
  require `a < 64`: bit 6 of the `memarg` alignment field flags a memory index.
- **`v128` immediates** are the 16 little-endian bytes the Core grammar reads.
- **Signedness, shapes and widths** follow the opcode (`Opcode.Thms`). For example,
  `i16x8.extend_high_i8x16_s` is Core `vecConvert (int i8x16) (int i16x8) (extend high
  signed)`, and `f64x2.convert_low_i32x4_u` is `vecConvert (int i32x4) (float f64x2)
  (convert (some low) unsigned)`.
- **Constants** keep their bit patterns. Target `memory.init`/`table.init` keep text
  order, as Core does.

### What does not cross

Each class fails with a `NonRep` naming the construct.

| Class | Cases |
| --- | --- |
| `feature` | Stack switching (`cont.*`, `resume*`, `suspend`, `switch`, `cont`/`nocont` heap types, `cont` composite types); wide arithmetic; threads (atomics, `atomic.fence`, shared limits); custom descriptors (exact heap types, `descriptor`/`describes`, the `*_desc` instructions, exact function imports); custom page sizes; legacy `try`/`catch` |
| `hint` | A `hinted` node inside a payload body. Payload bodies are hint-free by the target's convention; hints are `Target.Metadata` |
| `noOpcode` | Syntax either side can spell that names no instruction: `i32.extend32_s`, a 64-bit pack size, `i32.load32_*`, `i8x16.mul`, `i64x2.lt_u`, `i64x2.min_*`, `f32x4.all_true`, a mismatched `extract_lane` sign, wrong `extmul`/`narrow`/`convert` shapes, … Rejected on both sides, so the bridge is a bijection between real instructions |
| `range`, `alignment` | Out-of-range target values; alignments that are not `2^a` with `a < 64` (on either side) |
| `annotation` | A filled parameter, field or type name in the target type syntax. The binary instance leaves these empty; names belong to `Target.Metadata` |
| `supertypes` | A Core subtype with more than one supertype (the binary format has at most one) |
| `layout` | A declarative data segment; function and code sections of different lengths; a layout that does not match the module |

## Four obstacle classes, kept apart

The bridge separates four things that could all be called "not Core":

| Class | What it is | Where it goes |
| --- | --- | --- |
| Proposal features | Stack switching, wide arithmetic, threads, custom descriptors, custom page sizes, legacy exceptions (`Target.Proposal`) | Outside the domain. `NonRep.feature`; `CodecError.nonRep` |
| Hints | Branch, frequency and call-target hints, and compilation priorities | `Target.Metadata`, keyed by instruction ordinal. Written as `metadata.code.*` custom sections, so `Encodes` erases them. A `hinted` node inside a payload body is outside the domain (`NonRep.hint`) |
| Custom sections | `name` and `target_features` (and the `metadata.code.*` sections above) | `Target.Metadata`, beside the bridge. Both binary grammars admit custom sections anywhere, so `Encodes` erases them |
| Framing | The compact import section (`Target.Encoding.importGroups`) | Beside the bridge. Not in the Core grammar: `framing o.encoding = .compactImports` selects the compact-import extension grammar and its sound decoder |

LEB128 widths are also erased by `Encodes`. The Wax writer's signed index writer gives a
two-byte `u32` for indices in `[64, 128)`. Omitted empty sections are erased too.

## Two kinds of `Encodes` law

The bridge proves two different kinds of byte-level law, and they should not be confused.

| Law | Kind | What it covers |
| --- | --- | --- |
| `encodeChecked_eq_ok`, `encodeChecked_core`, `decodeTarget_encodeChecked` (`Codec.Thms`) | **Runtime-checked.** The theorem characterizes when the check passes, and what passing means: the bytes are in `Encodes` and the certified decoder reads the projection back. Whether a given output passes is decided by running the writer and the decoder | Any output with a representable payload, under core framing |
| `unOp_encodes`, `binOp_encodes`, `vecBinOp_encodes`, … (`Encodes.Thms`) | **Unconditional writer soundness.** Every byte string the Wax instruction encoder writes is in the Core grammar. Nothing is run | Opcode-only instruction families only |

Decoder exactness (#7716, #7722) makes a passed check equivalent to the `Encodes`
property for that output. It does not show that the check always passes. That gap is the
unconditional writer theorem, built in stages:

1. opcode-only instructions (done);
2. instructions with immediates (indices, `memarg`, lanes, constants, heap types);
3. structured instructions and expressions (`block`, `loop`, `if`, `try_table`);
4. the writer: `Full.Binary.outputBytes o = .ok b → framing o.encoding = .core →
   toCoreModule o.payload = .ok (m, l) → Binary.Core.Encodes b.data.toList m`.
   Stated in this form, it composes directly with `Binary.Core.decode?_of_encodes`
   (decoding returns `m` exactly within the locals limit, and fails otherwise) and
   `Binary.Core.canonical?_of_encodes`; no further decoder work is needed.

Boundaries with neighbouring tracks:

- The Wax Core Fragment's codec laws (`Wax.CoreFragment.Codec`, fragment only) are about binaries
  written by `Binaryen.Exe`. There, writer soundness is `encodeModule?_sound`. Their
  `toWasm_conforms_iff` is the counterpart of `decodeTarget_encodeChecked` here.
- The whole-module decoder into the `Output` shape (#7762) reads the full target grammar.
  Its link to Core goes through `toCoreModule` on the decoded payload. It does not restate
  the bridge.

## Interface for encode and decode consumers

For the decompiler (#7753), the input stage keeps its own certified decoding and
validation (`Decompile.Input.ofBytes`, which yields `Encodes b m`). The bridge takes over
from a decoded module:

- `toTarget m` gives the target payload. `decodeTarget_of_encodes` says that for bytes `b`
  with `Encodes b m` (within the locals limit) and `toTarget m = .ok t`,
  `decodeTarget b = .ok t`:

  ```lean
  theorem decodeTarget_of_encodes {b : ByteArray} {m : Wasm.Module} {t : Target.Module}
      (he : Binary.Core.Encodes b.data.toList m) (hw : Binary.Core.WithinLocalsLimit m)
      (ht : toTarget m = .ok t) : decodeTarget b = .ok t
  ```
- `toCoreModule_toTarget` gets back exactly `(m, Layout.plain m)`.

For an encoder, `encodeChecked` is the checked writer of a `Target.Output`:

- `encodeChecked_eq_ok` characterizes when it succeeds;
- `encodeChecked_core` says that with core framing its bytes are in `Encodes` and the
  certified decoder reads the projection back;
- `encodeChecked_compact` gives the compact-import counterpart.

## Evidence

Built with:

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Bridge.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Bridge.Opcode.Thms
```

The test module builds every other bridge module. Its `#guard`s check:

1. **Byte agreement with the certified encoder.** Two modules: a valid one in the
   Binaryen profile, and one exercising GC types, recursion groups with subtyping, typed
   references, `try_table`, tags, SIMD and relaxed SIMD, 64-bit memories and tables, and
   every element and data mode. For both, `encodeCore` (the Wax writer) produces exactly
   the bytes of `Binaryen.Exe.encodeModule?`, and the certified decoder reads them back as
   the original module.
2. **Decompiler round trip.** `decodeTarget`, then `encodeChecked`, reproduces the input
   bytes.
3. **Metadata and encoding.** A target output with names, compact import groups, a
   written default table initializer, a priority and `target_features`:
   - its payload's projection and layout rebuild an output with equal bytes;
   - the compact-import Core decoder reads those bytes as the projection.
4. **Validator.** `validateCore?` accepts the valid modules and rejects an ill-typed body.
5. **Text.** `Tools.Print.printModule` prints the Wax writer's bytes with a certified
   read-back.
6. **Instructions.** 71 target instructions, covering every operator family, cross to
   Core and back with the same Wax encoding.
7. **Rejections.** One check for each `NonRep` class, at instruction and module level.
   Each rejected construct is also outside `inCore`/`inCoreModule`, and every accepted one
   is inside. A proposal feature makes `encodeChecked` fail with `nonRep`.
8. **Framing.** The output with metadata is checked under compact-import framing, and,
   once written with single imports, under core framing.

The proofs use only `propext`, `Classical.choice` and `Quot.sound`. They contain no
`sorry`, no `native_decide` and no new axiom.

## Next increments

- Unconditional byte-level soundness beyond the opcode-only families: instructions with
  immediates, structured instructions, then the writer
  (`Full.Binary.outputBytes o = .ok b → Binary.Core.Encodes b.data.toList m` with core
  framing). Today `encodeChecked` establishes this per run. By decoder exactness, that
  check is equivalent to the property itself, not a weaker test.
