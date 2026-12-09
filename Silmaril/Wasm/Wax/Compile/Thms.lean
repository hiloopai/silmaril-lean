module

public import Silmaril.Wasm.Wax.Compile.Defs
public import Silmaril.Wasm.Text.Core.Modules
public import Silmaril.Wasm.Binary.Core.Modules
import Silmaril.Proofs.Wasm.Wax.Compile

/-! # Wax: parser agreement and output soundness

**Byte and string parsers.** `parseBytes` is `parseString` after strict UTF-8 decoding: it
agrees with `parseString` on every UTF-8 image `s.toUTF8`, and accepts nothing else.

**Binary output.** Every binary `toWasm` produces is of a lowered module that passes the
repository's sound validator (`ModuleValid`), and encodes the lowered module in the
specification's binary grammar (`Binary.Core.Encodes`, transcribed from SpecTec). Two
binaries are equal exactly when the lowered modules are: the binary map is injective on
lowered modules (functionality of the binary grammar).

**Text output.** Every text `toWat` produces (annotations removed) encodes the lowered
module in the Core 3.0 text grammar (`Text.Core.Encodes`), and no other module; it encodes
the same module as `toWasm`'s binary (the two outputs commute through the abstract module);
and re-assembling it with the repository's `wasm-tools parse` yields a binary of that
module again.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax

open Silmaril.Wasm

/-! ## Byte and string parsers -/

theorem decodeUtf8_toUTF8 (s : String) : decodeUtf8 s.toUTF8 = .ok s :=
  Proofs.decodeUtf8_toUTF8 s

/-- Strict UTF-8: decoding succeeds exactly on UTF-8 images. -/
theorem decodeUtf8_ok_iff {b : ByteArray} {s : String} :
    decodeUtf8 b = .ok s ↔ s.toUTF8 = b :=
  Proofs.decodeUtf8_ok_iff

theorem parseBytes_toUTF8 (s : String) : parseBytes s.toUTF8 = parseString s :=
  Proofs.parseBytes_toUTF8 s

theorem parseBytes_ok_iff {b : ByteArray} {m : Module} :
    parseBytes b = .ok m ↔ ∃ s : String, s.toUTF8 = b ∧ parseString s = .ok m :=
  Proofs.parseBytes_ok_iff

/-- Input that is not UTF-8 is rejected. -/
theorem parseBytes_invalid {b : ByteArray} (h : ∀ s : String, s.toUTF8 ≠ b) :
    ∃ e, parseBytes b = .error e :=
  Proofs.parseBytes_invalid h

theorem compileBytes_toUTF8 (s : String) : compileBytes s.toUTF8 = compileString s :=
  Proofs.compileBytes_toUTF8 s

theorem watOfBytes_toUTF8 (s : String) (fold : Bool) :
    watOfBytes s.toUTF8 fold = watOfString s fold :=
  Proofs.watOfBytes_toUTF8 s fold

/-! ## Binary output -/

/-- The binary is of a *valid* lowered module (`Validation.ModuleValid`). -/
theorem toWasm_valid {m : Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w, lower m = .ok w ∧ Validation.ModuleValid w ∧ Binary.Core.Encodes b.data.toList w :=
  Proofs.toWasm_valid h

theorem toWasm_sound {m : Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w, lower m = .ok w ∧ Binary.Core.Encodes b.data.toList w :=
  Proofs.toWasm_sound h

/-- Equal binaries exactly for equal lowered modules. -/
theorem toWasm_eq_iff {m₁ m₂ : Module} {b₁ b₂ : ByteArray} (h₁ : toWasm m₁ = .ok b₁)
    (h₂ : toWasm m₂ = .ok b₂) : b₁ = b₂ ↔ lower m₁ = lower m₂ :=
  Proofs.toWasm_eq_iff h₁ h₂

/-! ## Text output -/

theorem toWat_sound {m : Module} {fold : Bool} {t : String} (h : toWat m fold = .ok t) :
    ∃ w, lower m = .ok w ∧ Text.Core.Encodes (Tools.Annot.stripTrivia t) w :=
  Proofs.toWat_sound h

/-- The text denotes no module other than the lowered one. -/
theorem toWat_unique {m : Module} {fold : Bool} {t : String} {w : Wasm.Module}
    (h : toWat m fold = .ok t) (hw : Text.Core.Encodes (Tools.Annot.stripTrivia t) w) :
    lower m = .ok w :=
  Proofs.toWat_unique h hw

/-- Commutation: the text and the binary outputs encode the same (lowered) module. -/
theorem toWat_toWasm {m : Module} {fold : Bool} {t : String} (h : toWat m fold = .ok t) :
    ∃ b w, toWasm m = .ok b ∧ lower m = .ok w ∧ Binary.Core.Encodes b.data.toList w ∧
      Text.Core.Encodes (Tools.Annot.stripTrivia t) w :=
  Proofs.toWat_toWasm h

/-- Re-assembling the text output gives a binary of the lowered module. -/
theorem toWat_reparse {m : Module} {fold : Bool} {t : String} {b : ByteArray}
    (h : toWat m fold = .ok t)
    (hp : Tools.Parse.parseModule (Tools.Annot.stripTrivia t) = .ok b) :
    ∃ w, lower m = .ok w ∧ Binary.Core.Encodes b.data.toList w :=
  Proofs.toWat_reparse h hp

end Silmaril.Wasm.Wax
