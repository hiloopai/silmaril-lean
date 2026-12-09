module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Framing.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked

open Silmaril.Formats
open Silmaril.Formats.Arrow (FileBlock)
open Silmaril.Formats.Arrow.Dictionary (BatchMessage readLz4BatchMessage readMixedValueLz4Schema)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Internal (bodyLimits workBeforeExpansion)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases)
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi (Expanded)

/-- An accepted linked body keeps the checked IPC body slice and the exact
result of the counted linked/independent dispatcher together. -/
theorem expand_sound (limits : Limits) :
    Arrow.Dictionary.File.Mixed.Values.Compressed.ExpandSound (profile limits) (BodyWire limits) := by
  intro ipc input fields descriptor message allowance logical source read
  unfold profile expandBlock at read
  dsimp only at read
  cases expanded : Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Internal.expandBody
      (streamLimits limits) ipc input fields (allowance.state descriptor) 0
      (descriptor.metadataLength - 8) message with
  | error failure => simp [expanded] at read
  | ok buffers =>
    simp only [expanded, Except.ok.injEq] at read
    subst logical
    obtain ⟨body, length, wf, bytes, fit, decoded, physical, work⟩ :=
      Arrow.Dictionary.Stream.Mixed.Values.Compressed.expand_body_using_wire source expanded
    have decoded' := decoded
    cases bodyRead : Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.readBodyLinked
        (bodyLimits (streamLimits limits) (allowance.state descriptor)
          (workBeforeExpansion 0 (descriptor.metadataLength - 8) message))
        message.bodyLength body message.metadata.buffers with
    | error cause =>
      simp [bodyRead, Except.mapError] at decoded'
    | ok actual =>
      have same : actual = buffers := by simpa [bodyRead, Except.mapError] using decoded'
      cases same
      exact ⟨body, length, wf, bytes, fit, bodyRead⟩

theorem node_count (limits : Limits) :
    Arrow.Dictionary.File.Mixed.Values.Compressed.NodeCountSound (BodyWire limits) := by
  intro input fields descriptor message allowance logical wire
  obtain ⟨_, _, _, _, fit, _⟩ := wire
  exact fit.1

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked
