module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Union

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

public theorem SetData.mem_sUnion {s : SetData.{u}} {x : Value.{u}} :
    s.sUnion.mem x ↔ ∃ t : SetData.{u}, s.mem (.set t) ∧ t.mem x :=
  UnionProofs.mem_sUnion

end Silmaril.Logic.Temporal.TLA.Data.Tagged
