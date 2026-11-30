module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Defs

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

/-- Union of the payloads of the set-valued members of `s`. The collection
adapter requires every member to have the set tag before using this operation. -/
@[expose] public noncomputable def SetData.sUnion (s : SetData.{u}) : SetData.{u} :=
  ⟨(ZFSet.range fun member : s.codes => ((Value.mk member.val).asSet.getD empty).codes).sUnion⟩

end Silmaril.Logic.Temporal.TLA.Data.Tagged
