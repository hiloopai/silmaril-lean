module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Thms
public import Silmaril.Languages.Starlark.Functions.Builtins.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElemsScan
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElemsCall

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.BytesElems

open Lists

theorem select_exact (payload : Array UInt8) (state : State) :
    Attribute.select .elems [.bytes payload] state = .ok (.builtin (.bytesElems payload)) state := rfl

theorem invokes_iff (state : State) (payload : Array UInt8) (actual : Actual) (out : Outcome Lists.Value) :
    Invokes state (.bytesElems payload) actual out ↔ Calls payload state actual out :=
  (invokes_iff_invoke state (.bytesElems payload) actual out).trans
    (Proofs.Languages.Starlark.Functions.Builtins.BytesElems.calls_iff state payload actual out).symm

/-- Rebuilding through the reached cursor gives the exact original octets or
hits the existing live-element cutoff, without any state change. -/
theorem rebuild_exact (payload : Array UInt8) (state : State) :
    bytesAt (.bytesElems payload) state =
      if payload.size ≤ bytesSequenceLimit then .ok (.bytes payload) state
      else .error (.bytesWorkLimit bytesSequenceLimit) state :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesElems.rebuild_exact payload state

theorem list_invokes (payload : Array UInt8) (state : State) {out : Except Error (List Lists.Value)}
    (rows : Collects payload out) :
    Invokes state .list ⟨[.bytesElems payload], []⟩ (Outcome.resume (fromExcept out state) allocate) :=
  .list (.bytesElems rfl rows)

theorem render_invokes (payload : Array UInt8) (kind : StringRender) (state : State)
    {out : Except Error Lists.Value} (shown : Displays payload out) :
    Invokes state (.stringRender kind) ⟨[.bytesElems payload], []⟩ (fromExcept out state) :=
  .stringRender (.bytesElems shown)

theorem type_exact (payload : Array UInt8) (state : State) :
    invoke .type ⟨[.bytesElems payload], []⟩ state = .ok (.string "bytes.elems") state := rfl

theorem equal_exact (left right : Array UInt8) (heap : Heap) (depth : Nat) :
    Comparison.equalAt heap (depth + 1) (.bytesElems left) (.bytesElems right) = .ok (decide (left = right)) := rfl

end Silmaril.Languages.Starlark.Functions.Builtins.BytesElems
