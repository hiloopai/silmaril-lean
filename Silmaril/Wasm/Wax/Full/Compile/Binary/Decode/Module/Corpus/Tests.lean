module

import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Corpus.Data
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Corpus.Data

/-! # The module decoder on the independent corpus

`Corpus.Data` holds 118 modules that the Wax compiler never wrote:

- the byte-by-byte binaries of the decompilation conformance corpus;
- its `.wat` cases, compiled by wasm-tools 1.262.0.

For each module the test checks one of three outcomes:

- **Malformed** binaries fail with the exact error and offset. These are a wrong
  version, mismatched function and code counts, a non-UTF-8 name, an over-long
  LEB128, a section overrun and an unknown section id.
- **Outside the target syntax:** legacy `delegate` and `rethrow` fail with their own
  errors, as upstream rejects them.
- **Decodable** modules decode, including the invalid but well-formed
  `type_mismatch` and `local_out_of_range`, since decoding is not validation. For
  these:
  - the writer's bytes decode back to themselves, so re-encoding is a fixpoint;
  - the writer gives back the input's exact bytes, except for the modules listed in
    `boundaries`. That list is pinned with its flags.

The boundaries are the known preservation limits:

- unknown, producers and `sourceMappingURL` custom sections are kept aside, reported
  in `outside`, and not written back;
- placement, empty sections, local runs, element flags and the data count are
  normalizations, reported in `normalized`;
- non-minimal LEB128 is normalized without a flag (`padded_*`); `Decode.Defs` lists
  that normalization.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.ModuleCorpus

meta section

open Target

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : ByteArray :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (hexDigit a * 16 + hexDigit b).toUInt8 :: go rest
    | _ => []
  ⟨(go s.toList).toArray⟩

def bytesOf (n : String) : ByteArray :=
  unhex (((Data.entries.find? (·.1 == n)).map (·.2)).getD "")

/-- The expected errors. -/
def errors : List (String × Error) :=
  [("exceptions/legacy_delegate.wat", ⟨61, .delegate⟩),
   ("exceptions/legacy_rethrow.wat", ⟨67, .outsideTarget "rethrow"⟩),
   ("rejects/bad_version.wasm", ⟨4, .badVersion⟩),
   ("rejects/count_mismatch.wasm", ⟨21, .functionCodeMismatch 2 1⟩),
   ("rejects/export_name_not_utf8.wasm", ⟨24, .badUtf8⟩),
   ("rejects/leb_too_long.wasm", ⟨35, .lebTooLong 32⟩),
   ("rejects/section_overrun.wasm", ⟨31, .sectionOverrun 10 9 8⟩),
   ("rejects/unknown_section.wasm", ⟨40, .unknownSection 32⟩)]

/-- The decodable modules the writer does not give back byte for byte, with their
flags (`outside`, `normalized`). -/
def boundaries : List (String × List Outside × List Normalized) :=
  [("metadata/custom_interleaved.wasm",
     [.customSection "acme.first" 8, .customSection "acme.between" 32,
      .customSection "acme.last" 76], []),
   ("metadata/name_section_first.wasm", [], [.placement "name" 8]),
   ("metadata/producers_target_features.wasm", [.customSection "producers" 40], []),
   ("metadata/source_mapping_url.wasm", [.customSection "sourceMappingURL" 40], []),
   ("mvp/factorial.wat", [], [.dataCount]),
   ("mvp/unnamed.wat", [], [.dataCount]),
   ("names/core_kinds.wat", [], [.dataCount]),
   ("names/generated_clash.wat", [], [.dataCount]),
   ("noncanonical/empty_sections.wasm", [],
     [.emptySection 2 16, .emptySection 4 23, .emptySection 6 26, .emptySection 9 38]),
   ("noncanonical/padded_immediates.wasm", [], []),
   ("noncanonical/padded_memarg.wasm", [], []),
   ("noncanonical/padded_signed.wasm", [], []),
   ("noncanonical/padded_sizes.wasm", [], []),
   ("noncanonical/split_local_runs.wasm", [], [.localRuns 0]),
   ("refs-calls/table_import_export.wat", [], [.elemFlags 113 6 4]),
   ("simd/simd_globals_data.wat", [], [.dataCount])]

/-- The outcome of one module, checked against the expectations. -/
def check (n : String) (b : ByteArray) : Bool :=
  match decodeModule b, errors.find? (·.1 == n) with
  | .error e, some (_, e') => e == e'
  | .error _, none => false
  | .ok _, some _ => false
  | .ok d, none =>
    match outputBytes d.output with
    | .error _ => false
    | .ok w =>
      let fixpoint := match decodeModule w with
        | .ok d' => (outputBytes d'.output).toOption.map (·.data) == some w.data
        | .error _ => false
      let flags := (repr d.outside).pretty == (repr ((boundaries.find? (·.1 == n)).map
          (·.2.1) |>.getD [])).pretty && d.normalized == ((boundaries.find? (·.1 == n)).map
          (·.2.2) |>.getD [])
      fixpoint && flags && (w.data == b.data) == (boundaries.find? (·.1 == n)).isNone

#guard Data.entries.length == 118
#guard Data.entries.all fun (n, s) => check n (unhex s)

-- Well formed but invalid modules decode: decoding is not validation.
#guard (decodeModule (bytesOf "rejects/type_mismatch.wasm")).toOption.isSome
#guard (decodeModule (bytesOf "rejects/local_out_of_range.wasm")).toOption.isSome

-- Kept-aside custom sections come back verbatim, at their positions.
#guard (decodeModule (bytesOf "metadata/custom_interleaved.wasm")).toOption.map (fun d =>
  d.extras.map fun e => (e.name, e.offset, e.after)) ==
  some [("acme.first", 8, 0), ("acme.between", 32, 2), ("acme.last", 76, 6)]

-- Counts: 110 decode, 94 of them byte for byte by the writer alone (no extras).
#guard (Data.entries.filter fun (_, s) => (decodeModule (unhex s)).toOption.isSome).length == 110
#guard (Data.entries.filter fun (_, s) => match decodeModule (unhex s) with
  | .ok d => (outputBytes d.output).toOption.map (·.data) == some (unhex s).data
  | .error _ => false).length == 94

/-! ## Byte identity, writer fixpoint and validity are three properties

Restoring the kept-aside custom sections (`restoreExtras`) makes the three custom-section
boundaries byte-identical too: 97 of the 110 decodable modules re-encode to their exact
input. All 110 reach a writer fixpoint. The 13 that are fixpoints without being
byte-identical are exactly the normalized inputs. The two invalid modules are
byte-identical: byte identity says nothing about validity. -/

#guard (Data.entries.filter fun (_, s) => byteIdentical (unhex s)).length == 97
#guard (Data.entries.filter fun (_, s) => writerFixpoint (unhex s)).length == 110
#guard (Data.entries.filter fun (_, s) => writerFixpoint (unhex s) && !byteIdentical (unhex s)).map
  (·.1) ==
  ["metadata/name_section_first.wasm", "mvp/factorial.wat", "mvp/unnamed.wat",
   "names/core_kinds.wat", "names/generated_clash.wat", "noncanonical/empty_sections.wasm",
   "noncanonical/padded_immediates.wasm", "noncanonical/padded_memarg.wasm",
   "noncanonical/padded_signed.wasm", "noncanonical/padded_sizes.wasm",
   "noncanonical/split_local_runs.wasm", "refs-calls/table_import_export.wat",
   "simd/simd_globals_data.wat"]
#guard byteIdentical (bytesOf "metadata/custom_interleaved.wasm")
#guard byteIdentical (bytesOf "metadata/producers_target_features.wasm")
#guard byteIdentical (bytesOf "rejects/type_mismatch.wasm")
#guard byteIdentical (bytesOf "rejects/local_out_of_range.wasm")

end

end Silmaril.Wasm.Wax.Full.Binary.Decode.ModuleCorpus
