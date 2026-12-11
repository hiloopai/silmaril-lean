# Wasm binary read-back

The executable Core 3.0 decoder `Binary.Core.decode?` is proved **sound**
([`DecodeSound.lean`](../../../Silmaril/Wasm/Binary/Core/DecodeSound.lean)): what it returns is
encoded by its input in the specification's grammar `Binary.Core.Encodes`. This development
proves the converse, **completeness**, and the laws it gives the certified encoder
`Binaryen.Exe.encodeModule?`.

| Module | Contents |
| --- | --- |
| [`Readback/Defs`](../../../Silmaril/Wasm/Binary/Core/Readback/Defs.lean) | `ReadsBack p bs a` (the reader `p` consumes exactly `bs` and returns `a`, whatever follows) and `Complete G p` (it does so for every pair of the production `G`) |
| [`Readback/Thms`](../../../Silmaril/Wasm/Binary/Core/Readback/Thms.lean) | completeness of every reader (LEB128, vectors, names, all types, instructions, entries, sections) and of `decode?`; exactness and output agreement |
| [`Canonical/Defs`](../../../Silmaril/Wasm/Binary/Core/Canonical/Defs.lean), [`Canonical/Thms`](../../../Silmaril/Wasm/Binary/Core/Canonical/Thms.lean) | `canonical? = decode?` then `encodeModule?`; read-back of the encoder, injectivity, fixed points |
| [`Proofs/…/Readback`](../../../Silmaril/Proofs/Wasm/Binary/Core/Readback) | the proofs: combinators and LEB128 (`Basic`), types (`Types`), instructions by induction on fuel (`Instructions`), entries, the section loop and modules (`Module`) |

## Statements

For every set of encoding forms `F` and every module within the decoder's locals limit
(`WithinLocalsLimit m`: every function has at most `Decode.maxLocals = 50000` locals):

```lean
theorem decode?_complete (h : Module F b.data.toList m) (hmax : WithinLocalsLimit m) :
    decode? b = some m
theorem decode?_eq_some_iff (hmax : WithinLocalsLimit m) :
    decode? b = some m ↔ Encodes b.data.toList m
theorem decode?_eq_some_iff' :
    decode? b = some m ↔ Encodes b.data.toList m ∧ WithinLocalsLimit m
theorem decode?_eq_none_iff :
    decode? b = none ↔ ∀ m, Encodes b.data.toList m → ¬ WithinLocalsLimit m
theorem decode?_eq_iff (h₁ : Encodes b₁.data.toList m₁) (h₂ : Encodes b₂.data.toList m₂)
    (hm₁ : WithinLocalsLimit m₁) (hm₂ : WithinLocalsLimit m₂) :
    decode? b₁ = decode? b₂ ↔ m₁ = m₂
theorem decode?_encodeModule? (h : encodeModule? m = .ok bs) (hmax : WithinLocalsLimit m) :
    decode? ⟨bs.toArray⟩ = some m
theorem canonical?_of_encodes (h : Encodes b.data.toList m) (hmax : WithinLocalsLimit m)
    (he : encodeModule? m = .ok bs) : canonical? b = some bs
theorem canonical?_idem (h : canonical? b = some bs) : canonical? ⟨bs.toArray⟩ = some bs
theorem canonical?_eq_iff (h₁ : canonical? b₁ = some c₁) (h₂ : canonical? b₂ = some c₂) :
    c₁ = c₂ ↔ decode? b₁ = decode? b₂
```

All of them depend only on `propext`, `Classical.choice` and `Quot.sound`.

### Which laws are which

- **Laws for admitted outputs** (soundness): `decode?_sound`, `encodeModule?_sound`. They
  constrain what a successful run returns and say nothing about when runs succeed.
- **Completeness** (this development): `decode?_complete` says which inputs the decoder
  admits — every grammar encoding within the locals limit. It is proved by running the
  decoder's readers on grammar derivations, not by comparing outputs.
- **Characterization of output agreement**: `decode?_eq_iff` states agreement of decoder
  outputs through the grammar. Two binaries decode alike exactly when they encode the same
  module. The erased fields are therefore exactly those that `Encodes` leaves out of
  `Wasm.Module`: custom sections (including the `name` section) and their positions,
  LEB128 widths, omitted or present-but-empty sections, bare or explicit (`0x4F`) final sub
  types, singleton or `0x4E` recursion groups, implicit or explicit default table
  initializers, the element segment kinds that denote the same segment, and the presence of
  the data count section (subject to the module rule's side conditions).

### Target restriction

`decode?_withinLocalsLimit` proves that every module the decoder returns is within the
limit. `decode?_eq_some_iff'` and `decode?_eq_none_iff` therefore state the decoder's domain
without hypotheses. The decoder rejects a function with more than `maxLocals` locals, the limit of
`wasm-tools` and V8. The binary format allows up to `2 ^ 32 - 1`. Every theorem above that
concludes that a decoder run succeeds carries `WithinLocalsLimit`. No other restriction is
needed: the decoder's count checks, fuel and section ordering accept every grammar
derivation.

### Canonicalization

`encodeModule?` writes one representative of each class: minimal LEB128, no custom
sections, empty sections omitted, single-member groups and final sub types without
supertypes written bare, default table initializers implicit, function-index element
segments compacted, and a data count section exactly when there are data segments.
`canonical?` maps a binary to that representative. It is a fixed point on encoder outputs
(`canonical?_canonical?`) and depends only on the encoded module (`canonical?_of_encodes`).

## Use for compiler outputs

A compiler whose binary output is `encodeModule? (lower s)` (for example the Wax development's
`toWasm`) inherits, for every source `s` whose lowered module is within the locals limit:

1. **Read-back.** `decode? (toWasm s) = some (lower s)`. Any consumer that decodes first,
   such as the `wasm-tools print` port, gets the lowered module back.
2. **Canonicity.** `toWasm s` is a fixed point of `canonical?`.
3. **Conformance by decoding.** For a reference binary `r` (for example the upstream compiler's
   output with its `name` section), `decode? r = some (lower s)` holds exactly when `r` encodes
   the lowered module (`decode?_eq_some_iff`). This check is exact. It does not depend on
   custom sections, LEB128 widths, section omission or the optional encoding forms, which a
   byte comparison of stripped binaries would.

For the **Wax Core Fragment only** (entry point `Silmaril.Wasm.Wax.toWasm`, validated lowering
`Wax.lowerValid`; not the full Wax development under `Silmaril.Wasm.Wax.Full`) these corollaries
are in [`Wax/CoreFragment/Codec/Thms`](../../../Silmaril/Wasm/Wax/CoreFragment/Codec/Thms.lean),
namespace `Silmaril.Wasm.Wax.CoreFragment.Codec`: `toWasm_profile` (the output encodes a valid
lowered module), `toWasm_decode?` (decoding returns it exactly within the locals limit, and fails
otherwise), `toWasm_canonical?` and `toWasm_conforms_iff`.

## Round trips (Wasm → Wax → Wasm)

[`RoundTrip/Thms`](../../../Silmaril/Wasm/Binary/Core/RoundTrip/Thms.lean) lifts any module-level
round trip `P : Wasm.Module → Except ε Wasm.Module` (for example
`Wax.Full.Decompile.RoundTrip.pipeline`) to binaries. Schematically,
`liftBytes P b = decode? b >>= P >>= encodeModule?`; this mixes `Option` (`decode?`) and
`Except` (`P`, `encodeModule?`), and the definition converts the `Except` steps with `toOption`.
The module-level facts are the pipeline's obligations; the byte-level consequences are proved
once here.

| Module-level fact (owned by the pipeline) | Byte-level law |
| --- | --- |
| exact: `P w = .ok w` for `decode? b = some w` | `liftBytes_exact`: `liftBytes P b = canonical? b`; `liftBytes_eq_input_iff`: the input comes back byte for byte exactly when it was canonical |
| normalizing: `P w = .ok w'`, with `w'` an explicit function of `w` | `liftBytes_decode?`: the output decodes to `w'` (within the locals limit) |
| exact on its own output: `P w' = .ok w'` | `liftBytes_fixed`: a second byte round trip is the identity |

**Byte variants.** Inputs need not be canonical. Every binary that encodes `w` (custom sections
anywhere, non-minimal LEB128, explicit sub types or recursion groups, explicit default table
initializers, any element or data kind, data count present or absent) decodes to `w`
(`decode?_eq_some_iff'`). So when input and output bytes differ, the difference can come from
erased encoding choices (LEB128 widths, section omission, the optional encoding forms) or from
custom-section choices (which custom sections appear, their contents and positions), without any
difference in the module.

All binaries of `w` have one common canonical output only under two conditions: `P` is exact on
the decoded module (`P w = .ok w`), or its normalized result `w'` is named and that common output
is the encoding of `w'`; and the encoding succeeds (`encodeModule? w = .ok bs`, respectively for
`w'`). `liftBytes` returns `none` when `decode?`, `P` or the encoder fails. Compare round-trip
outputs with inputs through `decode?` or `canonical?`, never byte for byte.

**Names and custom sections.** `Wasm.Module` has no custom sections; the `name` section is a
custom section, so the decoder erases it and these laws neither need nor give anything about
names. A names-preserving round trip reads names from the bytes separately (the decompiler's
name-section reader) and writes them into a `name` section of its output. Such an output is not
canonical, but it still decodes to the same module, so `decode?`-based laws hold for it
unchanged; name preservation is a separate law about the custom section.

**Validity.** `decode?` does not validate. Validity of the decoded `w` comes from the input
stage (the decompiler's `ofBytes`), and validity of `w'` from `P` or a validation gate. The
encoder needs no validity, and the laws above hold for invalid modules too.

**Limit.** Every law concluding that a decoder run succeeds on the output needs
`WithinLocalsLimit w'` (at most 50 000 locals per function). Inputs satisfy it automatically
(`decode?_withinLocalsLimit`); a normalizing `P` must not exceed it.

## Contract for subset embeddings

This section records the obligations that an embedding of a source fragment into a larger
language must meet before it is formalized. It introduces no categorical structure. Let a
fragment `S'` embed into `S` through `ι : S' → S`, with lowerings
`lower' : S' → Except ε Wasm.Module` and `lower : S → Except ε Wasm.Module`.

| Obligation | Statement | Kind |
| --- | --- | --- |
| Lowering agreement | `lower (ι s) = lower' s` | equation on modules |
| Output soundness | `toWasm s = .ok b → ∃ m, lower s = .ok m ∧ Encodes b.data.toList m` | law for admitted outputs |
| Read-back | `lower s = .ok m → WithinLocalsLimit m → toWasm s = .ok b → decode? b = some m` | follows from `decode?_encodeModule?` |
| Injectivity modulo lowering | `b₁ = b₂ ↔ lower s₁ = lower s₂` for successful `toWasm`s | follows from `encodeModule?_injective` |
| Admission | a predicate `Admitted s` on sources with `Admitted s ↔ ∃ b, toWasm s = .ok b` | completeness, stated on `S`, never through outputs |

Equivalence of targets is `Encodes`-equivalence (encoding the same module), not byte
equality and not equality of some tool's output. Where a fragment's lowering is not exactly
the larger language's lowering, state the normalization explicitly (`lower (ι s) = norm (lower' s)`,
with `norm` a function on `Wasm.Module`) rather than weakening the agreement to output
equality.

## Remaining

- **Printer completeness.** `Tools.Print.printModule` certifies its text at run time
  (`r.certified`). A theorem that the certification passes for every decoded module would remove
  that check. It needs completeness of the text parser on the printer's image. That is not
  proved here.
