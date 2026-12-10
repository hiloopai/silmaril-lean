module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Defs
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections

@[expose] public section

/-! # The domain and exact output of the production decompiler

These equivalences cover arbitrary Core modules and byte arrays. The output relation
uses individual field equations. Erasing those witnesses gives a structural section
test with a local conversion obligation per recovered tree. See
[the failure inventory](../../../../../../docs/projects/wasm/wasm-wax-decompile-sections.md).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections

/-- Exact AST, including field order and generated attributes. -/
theorem decompile_iff {m : Wasm.Module} {d : Module Loc} :
    Convert.decompile m = .ok d ↔ Fields m d :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.decompile_iff

/-- Invalid Core fails before any conversion guard. -/
theorem decompile_invalid {m : Wasm.Module} (h : ¬ Validation.ModuleValid m) :
    Convert.decompile m = .error (.input .invalid) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.decompile_invalid h

/-- On decode success even the exact error agrees with the Core entry point. -/
theorem decompileBytes_eq (b : ByteArray) :
    Convert.decompileBytes b = match Binary.Core.Decode.decodeModule b with
      | .error e => .error (.input (.undecodable e))
      | .ok m => Convert.decompile m :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.decompileBytes_eq b

/-- Grammar entry includes the production decoder's locals limit. -/
theorem decompileBytes_iff {b : ByteArray} {d : Module Loc} :
    Convert.decompileBytes b = .ok d ↔ ∃ m, Binary.Core.Encodes b.data.toList m ∧
      Binary.Core.WithinLocalsLimit m ∧ Fields m d :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.decompileBytes_iff

/-- Validation supplies expression recovery and rules out truncation of the body zip. -/
theorem admissible_iff {m : Wasm.Module} :
    (∃ d, Convert.decompile m = .ok d) ↔ Admissible m :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.admissible_iff

/-- Byte acceptance independently of the output AST and of canonical encoding. -/
theorem bytes_admissible_iff {b : ByteArray} :
    (∃ d, Convert.decompileBytes b = .ok d) ↔ ∃ m, Binary.Core.Encodes b.data.toList m ∧
      Binary.Core.WithinLocalsLimit m ∧ Admissible m :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.bytes_admissible_iff

end Silmaril.Wasm.Wax.Full.Decompile.Sections
