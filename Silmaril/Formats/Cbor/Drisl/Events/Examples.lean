module

import Silmaril.Formats.Cbor.Drisl.Events.Thms

namespace Silmaril.Formats.Cbor.Drisl.Events

-- Equal keys are retained in syntax. Inline bytes and links of identical
-- representation, integer zero and positive floating zero remain distinct.
private def sample : Ordered (List UInt8) :=
  .map (.objCons "k" (.scalar (.link [1])) (.objCons "k" (.list (.ofList [
    .scalar (.data (.bytes [1])), .scalar (.data (.number (.integer (.uint 0)))),
    .scalar (.data (.number (.float ⟨0, by decide⟩)))])) .objNil))

example : emit sample = [
    .beginMap 2, .key "k", .scalar (.link [1]), .key "k", .beginArray 3,
    .scalar (.data (.bytes [1])), .scalar (.data (.number (.integer (.uint 0)))),
    .scalar (.data (.number (.float ⟨0, by decide⟩))), .endArray, .endMap] := rfl

example : read? (emit sample) = some sample := read_emit _

private def read := read? (N := Int64) (L := Cid .dasl)

example : read [] = none := rfl
example : read [.beginArray 1, .endArray] = none := rfl
example : read [.beginArray 0, .endMap] = none := rfl
example : read [.beginMap 1, .key "k", .endMap] = none := rfl
example : read [.beginMap 1, .scalar (.data .null), .endMap] = none := rfl
example : read [.scalar (.data .null), .beginMap 0, .endMap] = none := rfl

end Silmaril.Formats.Cbor.Drisl.Events
