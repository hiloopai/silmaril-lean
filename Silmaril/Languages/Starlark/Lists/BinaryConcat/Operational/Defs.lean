module

public import Silmaril.Languages.Starlark.Lists.BinaryConcat.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.BinaryConcat

/-- A reached binary join either gives the two octet streams in order or
rejects the total length. Neither rule changes the reached state. -/
inductive Joins (state : State) (left right : Array UInt8) : Outcome Value → Prop where
  | joined {payload : Array UInt8} : left.size + right.size ≤ sequenceSizeLimit →
      payload.toList = left.toList ++ right.toList → Joins state left right (.ok (.bytes payload) state)
  | limit : sequenceSizeLimit < left.size + right.size →
      Joins state left right (.error (.sequenceSizeLimit (left.size + right.size)) state)

end Silmaril.Languages.Starlark.Lists.BinaryConcat
