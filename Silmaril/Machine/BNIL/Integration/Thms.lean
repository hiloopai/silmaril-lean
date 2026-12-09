module

public import Silmaril.Machine.BNIL.Integration.Defs
public import Silmaril.Machine.BNIL.Agreement.Thms
public import Silmaril.Machine.BNIL.Ninja.Thms
import Silmaril.Proofs.Machine.BNIL.Integration.Compose

public section

namespace Silmaril.Machine.BNIL.Integration

open Ninja

variable {src ll ml hl : Lift} {l : MemoryLayout}

/-- Every word has a unique result both before and after emission. -/
theorem length_pair (safe : src.safe = true) (valid : l.valid = true)
    (hp : src.functions[3]? = some lengthLL ∨ src.functions[3]? = some lengthML ∨
      src.functions[3]? = some lengthHL) (tag x sp : UInt64) (s : State) :
    let c := Invocation.mk tag 3 [x, sp]
    ExactPair (Exec src l c s) (Agreement.Exec src.emit l c s) (.ok (Agreement.measured x, s)) :=
  Proofs.length_pair safe valid hp tag x sp s

/-- Both finite outcome relations include access faults and ordered writes. -/
theorem put_pair (safe : src.safe = true) (valid : l.valid = true)
    (hp : src.functions[0]? = some putLL ∨ src.functions[0]? = some putML ∨
      src.functions[0]? = some putHL) (tag addr x sp : UInt64) (s : State) (hx : x ≤ 16383) :
    let c := Invocation.mk tag 0 [addr, x, sp]
    ExactPair (Exec src l c s) (Agreement.Exec src.emit l c s) (Agreement.putShort l tag addr x s) :=
  Proofs.put_pair safe valid hp tag addr x sp s hx

/-- Exact decoded slots imply all six program certificate equations. -/
theorem linked_emit (len : LengthLinked ll ml hl) (put : PutLinked ll ml hl) :
    Agreement.Linked ll.emit ml.emit hl.emit :=
  Proofs.linked_emit len put

/-- The finite source and program relations coincide on any covered list. -/
theorem execs_iff (safe : src.safe = true) (valid : l.valid = true)
    (len : src.functions[3]? = some lengthLL ∨ src.functions[3]? = some lengthML ∨
      src.functions[3]? = some lengthHL)
    (put : src.functions[0]? = some putLL ∨ src.functions[0]? = some putML ∨
      src.functions[0]? = some putHL)
    (cs : List Invocation) (hc : ∀ c ∈ cs, Agreement.Covered c) (s : State)
    (r : Except String RunResult) : Execs src l cs s r ↔ Agreement.Execs src.emit l cs s r :=
  Proofs.execs_iff safe valid len put cs hc s r

end Silmaril.Machine.BNIL.Integration
