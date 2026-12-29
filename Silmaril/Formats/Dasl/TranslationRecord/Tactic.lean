module

public import Silmaril.Formats.Dasl.TranslationRecord.Thms
public import Silmaril.Data.IncludeBytes
public meta import Lean.Elab.Tactic

public section

namespace Silmaril.Formats.Dasl

/-- Give both sides of a canonical wire comparison the same `List.toByteArray`
head. The kernel can compare the lists directly instead of reducing a growing
chain of `ByteArray.push` calls. -/
@[expose] def wireBytes (b : ByteArray) : ByteArray := b.data.toList.toByteArray

theorem wireBytes_eq (b : ByteArray) : wireBytes b = b := by
  apply ByteArray.ext
  simp [wireBytes]

-- Only specialize small wire literals in the DASL scope. Keep the ordinary
-- relative file read and chunk literals; never derive bytes from the model.
open Lean Elab Term in
@[scoped term_elab Silmaril.IncludeBytes.includeBytes]
meta def elabWireBytes : TermElab := fun stx _ => do
  let `(include_bytes $path:str) := stx | throwUnsupportedSyntax
  unless path.getString.endsWith ".dasl" do throwUnsupportedSyntax
  let b ← IncludeBytes.readRelative path.getString
  let bytes := IncludeBytes.includeExpr b IncludeBytes.chunkSize
  if b.size > IncludeBytes.chunkSize then return bytes
  return mkApp (mkConst ``wireBytes) bytes

end Silmaril.Formats.Dasl

namespace Silmaril.Formats.Dasl.TranslationRecord

/-- Replay the selected wire, record and manifest using the supplied adapter
soundness theorem. The model, binding, coverage and memory remain goals. -/
macro "dasl_replay " wire:term " as " record:term " against " manifest:term " using " sound:term : tactic =>
  `(tactic|
    refine wire_sound $manifest $sound (bytes := $wire) (r := $record)
      (by decide +kernel) ?model ?binding ?coverage ?memory)

/-- Reuse a kernel-checked wire equality when reducing the parser directly
would duplicate an existing decode proof. -/
macro "dasl_replay " wire:term " as " record:term " against " manifest:term " using " sound:term
    " decoded_by " decoded:term : tactic =>
  `(tactic|
    refine wire_sound $manifest $sound (bytes := $wire) (r := $record)
      (Option.filter_eq_some_iff.mpr ⟨$decoded, by decide +kernel⟩) ?model ?binding ?coverage ?memory)

end Silmaril.Formats.Dasl.TranslationRecord
