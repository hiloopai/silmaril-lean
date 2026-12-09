module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.MetadataJoin

public section

/-! # Accepted metadata against the decoder's hint join

This composes T5's metadata check with the decoder's readback interface (#7927,
`Binary.Decode.Readback`). It is kept in its own module, so the validator does not import
the decoder.

If `checkMetadata` accepts an output, consider any entry whose hints are sorted by ordinal,
which is the order `Target.detachHints` produces and the order `Norm.code` (the decoder's
normal form of writer metadata) has. For such an entry, attaching and then detaching gives
back exactly the body and the hint list. The proof uses `checkMetadata_lossless` (T5) and
`detach_attach`/`detachHints_hintFree` (decoder), without duplicating either.

The byte-offset ↔ ordinal composition with `decodeModule` is `Task.metadataReadback`,
proved below as `metadataReadback` from the decoder's `decodeModule_outputBytes_code`.
`checkMetadata` supplies that theorem's code-metadata premises: distinct functions,
distinct ordinals, one-byte frequencies, and percentages of at most 100. Empty hint records
need no premise: the writer's bytes do not depend on them (`outputBytes_dropEmptyHints`).
What remains is real encoding bounds:
* `Fits.module` on the payload;
* `MetadataFits`, the `u32` fields that neither the writer nor `checkMetadata` bounds;
* the import-group bounds.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target Binary.Decode

theorem checkMetadata_exact {o : Output} (h : checkMetadata o = .ok ()) :
    ∀ e ∈ o.metadata.code, HintsSorted e.2.hints → ∃ c, o.payload.code[e.1]? = some c ∧
      ∃ b, attachHints e.2.hints c.body = .ok b ∧ detachHints b = (c.body, e.2.hints) := by
  intro e he hs
  obtain ⟨c, hc, b, hb, hd, -⟩ := checkMetadata_lossless h e he
  have hfree : HintFree.list c.body = true := hd ▸ detachHints_hintFree b
  exact ⟨c, hc, b, hb, detach_attach hs hfree hb⟩

/-- **Per-function byte round trip of accepted metadata** (writer's hint table). Take an
accepted entry whose hints are sorted and whose body fits the writer. Its hints attach.
Whenever the writer encodes the attached body, reading those bytes back with the writer's
hint table and detaching gives exactly the body and the hint list. This composes
`checkMetadata_exact` with the decoder's `detach_exprOf_attachHints` (#7945).

What this does not cover: a table read back from the `metadata.code.*` sections equals the
writer's only up to permutation (the decoder's `HintTable.add` reorders offsets that
several sections hint). That module-level step is `metadataReadback` below. -/
theorem checkMetadata_bytes {o : Output} (h : checkMetadata o = .ok ()) :
    ∀ e ∈ o.metadata.code, HintsSorted e.2.hints → ∃ c, o.payload.code[e.1]? = some c ∧
      (Fits.instrs c.body → ∃ b', attachHints e.2.hints c.body = .ok b' ∧
        ∀ out, (Binary.expr b').run {} = .ok ((), out) →
          ∃ d, exprOf ⟨out.bytes⟩ out.hints = .ok d ∧ detachHints d = (c.body, e.2.hints)) := by
  intro e he hs
  obtain ⟨c, hc, b, hb, -⟩ := checkMetadata_exact h e he hs
  exact ⟨c, hc, fun hf => ⟨b, hb, fun out ho => detach_exprOf_attachHints hs hf hb ho⟩⟩

/-- The encoding bounds of code metadata that neither the writer nor `checkMetadata` enforces.
The decoder reads each of these fields as a `u32`.

* Call-target function indices. `checkMetadata` bounds them by the number of functions,
  but imported and defined functions together may exceed `2 ^ 32`.
* The byte size of a call-target payload. Percentages add up to at most 100, but a list
  may hold any number of zero entries.
* Compilation and optimization priorities. -/
def MetadataFits (o : Output) : Prop :=
  ∀ e ∈ o.metadata.code,
    (∀ x ∈ e.2.hints, ∀ l, x.2.targets = some l → (∀ p ∈ l, p.1 < 2 ^ 32) ∧
      (l.flatMap fun (f, p) => Binary.uleb f ++ Binary.uleb p).length < 2 ^ 32) ∧
    ∀ p, e.2.priority = some p → p.compilation < 2 ^ 32 ∧ ∀ q, p.optimization = some q → q < 2 ^ 32

/-- **Metadata readback.** Take an output whose metadata `checkMetadata` accepts, whose
payload and metadata fit the binary encoding (`Fits.module`, `MetadataFits`), and whose
import groups are nonempty and do not run past the imports. Its writer bytes decode back to
the decoder's normal form of that metadata. The normal form sorts hints by ordinal, drops
empty records, and reduces frequencies to a byte; `Norm.code` is the decoder's. Proved
below as `metadataReadback`. -/
def Task.metadataReadback : Prop :=
  ∀ (o : Output) (b : ByteArray), checkMetadata o = .ok () → Fits.module o.payload →
    MetadataFits o → (∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0) →
    (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length →
    Binary.outputBytes o = .ok b →
    ∃ d, decodeModule b = .ok d ∧ d.output.metadata.code = Norm.code o.metadata.code

theorem metadataReadback : Task.metadataReadback := by
  intro o b hm hf hfits hpos hcov hb
  obtain ⟨hmd, hord, hhint⟩ :=
    Proofs.Wasm.Wax.Full.Compile.Validate.MetadataJoin.checkMetadata_premises hm
  obtain ⟨d, hd, -, hmeta, -⟩ := decodeModule_outputBytes_code o hf hmd hord
    (fun e he x hx => ⟨(hhint e he x hx).1, fun l hl =>
      ⟨fun p hp => ⟨((hfits e he).1 x hx l hl).1 p hp,
        by have := (hhint e he x hx).2 l hl p hp; omega⟩, ((hfits e he).1 x hx l hl).2⟩⟩)
    (fun e he p hp => (hfits e he).2 p hp) hpos hcov hb
  exact ⟨d, hd, by rw [hmeta]; rfl⟩

end Silmaril.Wasm.Wax.Full.Validate
