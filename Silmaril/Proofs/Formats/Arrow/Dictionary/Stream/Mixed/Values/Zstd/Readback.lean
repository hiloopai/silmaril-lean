module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd

open Silmaril.Formats.Arrow hiding Limits
open Silmaril.Formats.Arrow.Dictionary (BatchMessage)
open Silmaril.Formats.Arrow.BodyCompression (ExpandedBuffer)
open Silmaril.Formats.Arrow.BodyCompression.Stream (Budget)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal (workBeforeExpansion)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem expand_wire {limits : Limits} {fields : List Field} {state : State} {fixed : Nat}
    {message : BatchMessage} {body : KBytes} {logical : List ExpandedBuffer} {charge : Budget}
    (source : body.wf = true) (fit : message.metadata.Fits fields body.len)
    (accepted : expand limits fields state fixed message body = .ok (logical, charge)) :
    ∃ prepared,
      BodyCompression.Internal.prepareBuffers (bodyLimits limits state fixed) body message.metadata.buffers =
        .ok prepared ∧
      BodyCompression.BuffersWire (bodyLimits limits state fixed) body message.metadata.buffers logical ∧
      charge = Budget.charge fields ⟨message.metadata, message.bodyLength⟩ prepared ∧
      charge.Within (available state fixed) ∧ charge.expanded = (logical.map (·.bytes.len)).sum := by
  unfold expand at accepted
  obtain ⟨⟨prepared, reserved⟩, checked, accepted⟩ := bind_ok accepted
  obtain ⟨buffers, decoded, accepted⟩ := bind_ok accepted
  cases accepted
  unfold prepare at checked
  obtain ⟨_, _, checked⟩ := bind_ok checked
  obtain ⟨_, _, checked⟩ := bind_ok checked
  obtain ⟨plan, planned, checked⟩ := bind_ok checked
  dsimp only at checked
  split at checked
  · rename_i admitted
    cases checked
    obtain ⟨wire, length⟩ :=
      BodyCompression.Internal.expandPrepared_sound source fit.2.2.2 (mapError_ok planned) (mapError_ok decoded)
    exact ⟨prepared, mapError_ok planned, wire, rfl, admitted, length.symm⟩
  · contradiction

theorem expand_sound (limits : Limits) :
    Dictionary.Stream.Mixed.Values.Compressed.ExpandSound (profile limits) (spec limits) := by
  intro ipc input fields state structural size message logical next wf accepted
  change expandStep limits ipc input fields state structural size message = .ok (logical, next) at accepted
  unfold expandStep at accepted
  obtain ⟨⟨logical', charge⟩, decoded, accepted⟩ := bind_ok accepted
  cases accepted
  obtain ⟨body, length, source, bytes, fit, expanded, physical, fixed⟩ :=
    Dictionary.Stream.Mixed.Values.Compressed.expand_body_using_wire wf decoded
  obtain ⟨prepared, planned, wire, charged, within, exactLength⟩ := expand_wire source fit expanded
  have expandedBound := within.2.2.1
  change charge.expanded ≤ min state.budget.expanded
    (state.cursor.work - workBeforeExpansion structural size message) at expandedBound
  have checked : BodyWire limits input fields state structural size message logical charge :=
    ⟨⟨body, prepared, length, bytes, fit, planned, wire, charged⟩, physical, within, exactLength, by omega⟩
  exact ⟨⟨charge, checked⟩, ⟨charge, checked, rfl⟩⟩

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Dictionary.Stream.Mixed.Values.Zstd.read limits input = .ok trace) : TraceWire limits input trace :=
  Dictionary.Stream.Mixed.Values.Compressed.read_wire (expand_sound limits) success

theorem buffer_at {limits : Limits} {input : KBytes} {fields : List Field} {state : State}
    {structural size : Nat} {message : BatchMessage} {logical : List ExpandedBuffer} {charge : Budget}
    (wire : BodyWire limits input fields state structural size message logical charge)
    {ordinal : Nat} {descriptor : Buffer} (selected : message.metadata.buffers[ordinal]? = some descriptor) :
    ∃ body buffer, logical[ordinal]? = some buffer ∧ buffer.plan.wire = descriptor ∧
      BodyCompression.BufferWire (bodyLimits limits state (workBeforeExpansion structural size message)) body buffer ∧
      (body.slice descriptor.offset descriptor.length).toList =
        (input.toList.drop (state.cursor.offset + 8 + size + descriptor.offset)).take descriptor.length := by
  obtain ⟨body, _, length, bytes, _, _, decoded, _⟩ := wire.original
  obtain ⟨buffer, atBuffer, desc, exact, span⟩ := decoded.buffer_at selected
  have extent := (BuffersFit.mem_fits decoded.layout (List.mem_of_getElem? selected)).2.2
  have remains : descriptor.length ≤ message.bodyLength - descriptor.offset := by omega
  refine ⟨body, buffer, atBuffer, desc, exact, span.trans ?_⟩
  rw [bytes, List.drop_take, List.take_take, Nat.min_eq_left remains, List.drop_drop]

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd
