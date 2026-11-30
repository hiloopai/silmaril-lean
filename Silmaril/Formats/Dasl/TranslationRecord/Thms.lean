module

public import Silmaril.Formats.Dasl.TranslationRecord.Codec
public import Silmaril.Formats.Dasl.Wire.Canonical.Thms
import Silmaril.Proofs.Formats.Dasl.TranslationRecord.Replay

@[expose] public section

namespace Silmaril.Formats.Dasl.TranslationRecord

variable {c : BodyChecker} {m : Manifest} {r : Record} {s : Semantics c} {bytes : ByteArray}

theorem check_iff : check c m r = true ↔ Syntactic c m r := decide_eq_true_iff

theorem wire_roundtrip (encoded : wireEncode? r = some bytes) : wireDecode? bytes = some r := by
  rw [wireDecode?, Wire.parse_renderBounded encoded]
  exact Shape.record.recovers r

def wireCodec : Encode.PartialCodec Record ByteArray :=
  ⟨wireEncode?, wireDecode?, fun _ _ => wire_roundtrip⟩

theorem coverage_of_manifest (syntaxOk : Syntactic c m r)
    (required : ∀ decl, s.Required decl → decl ∈ m.required) : s.Coverage r :=
  fun decl h => syntaxOk.covers (required decl h)

theorem within (syntaxOk : Syntactic c m r) (soundRows : s.Sound) (model : s.Model)
    (binding : s.Binding r) (memory : s.MemoryReady) :
    Relation.Included (s.Offers r) (s.Ceiling r.provenance) :=
  Silmaril.Proofs.Formats.Dasl.TranslationRecord.within syntaxOk soundRows model binding memory

theorem sound (syntaxOk : Syntactic c m r) (soundRows : s.Sound) (model : s.Model)
    (binding : s.Binding r) (coverage : s.Coverage r) (memory : s.MemoryReady) : s.Valid r :=
  Silmaril.Proofs.Formats.Dasl.TranslationRecord.sound syntaxOk soundRows model binding coverage memory

theorem checkWire_iff :
    checkWire c m bytes = some r ↔ wireDecode? bytes = some r ∧ Syntactic c m r := by
  simp [checkWire, Option.filter_eq_some_iff, check_iff]

theorem wire_sound (m : Manifest) (soundRows : s.Sound) (accepted : checkWire c m bytes = some r)
    (model : s.Model) (binding : s.Binding r) (coverage : s.Coverage r)
    (memory : s.MemoryReady) : s.Valid r :=
  sound (checkWire_iff.mp accepted).2 soundRows model binding coverage memory

end Silmaril.Formats.Dasl.TranslationRecord
