module

public import Silmaril.Prelude.CEnum.Thms
public import Silmaril.Prelude.CUnion.Thms
public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.CEnum.Derive
import Silmaril.Prelude.CUnion.Derive
import Silmaril.Prelude.ByteStruct.Derive

@[expose] public section
namespace ValueFixture

@[c_struct]
structure Reading (α : Type) where
  value : α

@[c_struct tags = Key c_tag = "positive_count"]
structure Positive where
  value : UInt32
  nonzero : value ≠ 0

@[c_enum Int8 (ready = 17, pending = -4)]
inductive State where
  | ready
  | pending

@[c_enum UInt16 (begin = 31, finish = 7), c_union tagged UInt16 [31, 7] c_anonymous c_typedef = "mark_t"]
inductive Mark where
  | begin (tick : UInt32)
  | finish (tick : UInt32)

end ValueFixture
