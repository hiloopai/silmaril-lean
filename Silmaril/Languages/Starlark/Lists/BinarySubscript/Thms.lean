module

public import Silmaril.Languages.Starlark.Lists.BinarySubscript.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.BinarySubscript

public section

namespace Silmaril.Languages.Starlark.Lists.BinarySubscript

/-- Relate the denotation to the exact binary index result or error and the
entire reached state, including frame, heap and all iterator ownership. -/
theorem indexes_iff (state : State) (source : Array UInt8) (index : Value) (out : Outcome Value) :
    Indexes state source index out ↔ readIndex (.bytes source) index state = out :=
  Proofs.Languages.Starlark.Lists.BinarySubscript.indexes_iff state source index out

/-- A binary bounds fault retains the supplied signed index, the reached byte
count, and the entire state. Conversion faults and valid offsets are disjoint. -/
theorem index_range_iff (state final : State) (source : Array UInt8) (index : Value)
    (i : Int) (length : Nat) :
    readIndex (.bytes source) index state = .error (.bytesIndexRange i length) final ↔
      index = .scalar (.int i) ∧ length = source.size ∧ final = state ∧ StringIndex.Signed i ∧
        (i < -(source.size : Int) ∨ (source.size : Int) ≤ i) :=
  Proofs.Languages.Starlark.Lists.BinarySubscript.index_range_iff state final source index i length

/-- Exact success or first fault of the binary slice, with identical reached state. -/
theorem slices_iff (state : State) (source : Array UInt8) (start stop stride : Value) (out : Outcome Value) :
    Slices state source start stop stride out ↔ readSlice (.bytes source) start stop stride state = out :=
  Proofs.Languages.Starlark.Lists.BinarySubscript.slices_iff state source start stop stride out

/-- A slice cannot amplify its input payload, even with a negative stride. -/
theorem slice_size_le {state source start stop stride payload final}
    (ran : Slices state source start stop stride (.ok (.bytes payload) final)) : payload.size ≤ source.size :=
  Proofs.Languages.Starlark.Lists.BinarySubscript.slice_size_le ran

end Silmaril.Languages.Starlark.Lists.BinarySubscript
